import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4566)) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa1d42a815) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xea19431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1568fc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43d875) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x16f6d729e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e478881)) (.fork (leaf 0x15629451883) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1656c3584)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1ae17c2b853) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a6ed2a4)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xf61742d84b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233448851)) (.fork (leaf 0x1021c43786d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x161ebc296)) (leaf 0x17a2b45582d)) (.fork (leaf 0xbe1642b847) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2b3)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6384f)) (.fork (leaf 0xf61ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x151872)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1b21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb594)) (leaf 0x1762d459893)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21dc39857) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xde1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10e1ed)) (.fork (leaf 0x10d197) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2781f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1816fb2a8)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1151dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346288d)) (.fork (leaf 0xf21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb656a)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61ec39833) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1b434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a25449815) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1578fe)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43a85d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61bc3584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2844f897) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1508f0)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1686c929a)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae15c29817) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d432855) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121892))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f22e45a839)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1101f7)) (.fork (leaf 0x1822844f89d) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17def42a6)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3446684d)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe619431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x11018f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c434851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c868)) (leaf 0x15a2944682d)) (.fork (leaf 0xee1642b817) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e324638c3)) (.fork (leaf 0xea1b432845) (leaf 0x120810))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x10e195) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d639c728e3)) (.fork (leaf 0x2022043f879) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1b21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a839) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c6584b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x10e18d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 56 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16c6d129c)) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c23827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0x129822))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844e821) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0xe21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5568)) (leaf 0x1d62b45588b)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61ec39863) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xca18c22825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d855) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43d85d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1706d929e)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x85)) (.fork (leaf 0x15629c51883) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x165ec4586)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xee15c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x153876)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744d88d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1626bd296)) (leaf 0x1da2c45682d)) (.fork (leaf 0xb215c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x10f1c5)) (.fork (leaf 0xd219422825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2b7)) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee62a2)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc21642a819) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d636c658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c71867)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x79072)) (.fork (leaf 0x16a29451825) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 56 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e8ec)) (leaf 0x1762d459833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21dc33857) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b234464889)) (.fork (leaf 0xee1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227448821) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15587a)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf616c2984b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c61cc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439833) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1616bb296)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18c7112ae)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf21642b849) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842e821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5702e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x168eca592)) (leaf 0x16e2d459833)) (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x19231c62889)) (.fork (leaf 0xee1bc34867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x154878)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xbe16c2581b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619c31843) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1322240c809)) (.fork (leaf 0x10d1a7) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x164ec2298)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1ae1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2bf)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x152874)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434839) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c234466891)) (.fork (leaf 0x10716f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14f86e)) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1dc39837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e3346588b)) (.fork (leaf 0xee1bc33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da39471865)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10e1a1) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61d439833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5294)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d86d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16fed829e)) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c668cb)) (.fork (leaf 0xee19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x5)) (.fork (leaf 0x1c629451883) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x165ec4298)) (leaf 0x1622b454831)) (.fork (leaf 0xae14c23817) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0x128820))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17aeee2a4)) (leaf 0x1722dc53897)) (.fork (leaf 0x1b61742d84b) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc576)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xee17c2c857) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca1d434865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2744a815) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b5)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ec35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1518f2)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc21642a849) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021e43b839) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce19c23827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2744680d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e86c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1161ed)) (.fork (leaf 0x110197) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61d439853) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea35462855)) (.fork (leaf 0xe618c29833) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x172ede2a0)) (leaf 0x1722d452895)) (.fork (leaf 0xc21642b849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee19c2b837) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x168eca29a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe15c23817) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432855) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e6f52a6)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1161bf)) (.fork (leaf 0xe61ac33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c434831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12222408809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14c8e8)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b432825) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2bd)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043c871) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1776e75cc)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da374668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xce19431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x10f18d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a233464851)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 56 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16ced229c)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1dc39857) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1a433827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722644a889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d2394718c5)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1857032aa)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb6294)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca19431825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021f43d83d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f897) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x150870)) (leaf 0x1e62ec59893)) (.fork (leaf 0xb215c2a819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce19c31847) (leaf 0x123896))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1662ac51883) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14d86a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32855) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e31c61847)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121812))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d857) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c6788f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1538f6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3446688d)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe619431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd578)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1ae1642b847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1151c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2b9)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x176ee65ca)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21642a849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d636c6588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x124898))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xd619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16bed029c)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc2b837) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x122894))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e821) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1558fa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a433829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c631461883)) (.fork (leaf 0xe61ac31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb574)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1a432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18ff1862e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x173ee02a0)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b21642b849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842c851) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1696cb29a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xee15c23817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0xde1a433847) (leaf 0xce595242))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d639c718a3)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f821) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1548f8)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da374668c5)) (.fork (leaf 0xe21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x2023045f8a1)) (.fork (leaf 0xd619c31823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b635469893)) (.fork (leaf 0xee1d439833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea15429815) (leaf 0x15222414809)) (.fork (leaf 0x1101a7) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1656c3298)) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe15c29847) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x63e)) (leaf 0x1822e45a839)) (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1528f4)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b61742d853) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e42c839) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c619c32863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(finish h)⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f8ee)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x14e29451883) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10817b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x148429480ad0ace08fa1f8cbcd03221724153437d86be0df21f7cb9910ed0fb612c88370f9e1f221f5c1910aa90fa65ba8b5c87c705ec1e043d984b21f3c3ff87c887870b0c61b82bc8783111c221823e877f111431b84368767086c5e643ab96de2cb45da43a996d22e1c5b04391936632744db438b96ea2ddc2024387938626f4121438589b218721c1c77f17950e065398a7d17c10dfe3c18bca86fb0d6411d4377828a051c11f437593ca27a411e437387ca0f8c11d436187aa0f4411d434b9796127c1a4c08d020d0d1e1ec83d704750d16847909e856b0ad476e4343856a3b6a1a0c2b51db10cfe15a8ed6867b0ad476a427584ea37c219dc2751bdd0ce613a8dec864309d46f5430d84ea37a213ec27d1bc50c2613e8de0860f09f46ef430584fa3772181c27d1bb50a1e1438dc486030a1c6e142ff850e370217ec2871b7d0be61438dbc85ef002c6da42f58536357a179c29b1ab90bc614d8d5a85df0a6c6ac42ed84fe34f2147c28f1a590bae1478d2a85230a4468f429d8522347213dcd0f053a09ec68042e9853a33f2173cbc50e2d0b965e486e485c72f1436b42e19486329452342df814a0b76260813685b727e453d8a4085b31d7445e42d787be08ea15dc24f0e0e27bc37f42b59da2000476942a7842e2f32152c137008a04f2151c3c908860c9421d42939a6a34dc145c713179d0a1e6dc82591b7509f66eb8dd90327064c5e642799b8e30846e442779be637d40e38bcc84eb379412f8de6833f36946d18d79183635ea08cc1191b1d002e0058d9f1b1e09c400582990536367c0cf8d4f1abe35c4005829b04fe367c0cf8da11b0e36246bc8d7b1ada35741518d4c84e3358c60b8d64833f363c6a28c0b1a8d002e152819f0536358414c8d530526350c1478d3304ee09d413c827d050e09c4005909d2136330a005c00b19a109c61388cde850f0a1c674427d84fa33da13cc2791a0d09d613a8d1684ef0a2c692419f85360a6413f828f052235d46bb8d631aca357c6a78d511a8a34fc6968d1f054e09ec13b8cff1a0233ec677819f19d90a9e68781231a110a9614d829904fe362c6c68d791af60a846b88d5f1aa20a8e69e8d35180a34da150cd7b1af2358c6098d64853b0a74675824719d90a7613b8cee8537355412d8d56853309fc1498d4084ff0a6414d827f04f609dc6888d131a1633fc6808cfb19de0674676429b8522348214cc28f1a5d0a4e14982910516348a149c28f1a610a4668c80031a350a3e693824f1a510a2e13a827f1a2909d613c82751a0909e613e827919e909f6143827d19cd0a1e143828b21364264660428b8016333a143c27119b909fe13a827b1a0509d613c827519e509e613e827919c909f613e827f2132425c65f427f8016333213ec27119b509ee13a827719e109d613c827519c509e613c827b212e425465e427b8016332a13cc27119b109de13a8ce104ee09e48499091197109e60058cc684ef09c466a427584ea09dc84a9093197509de0058cc884eb335c138cbc719a5002e5e18cc480130024637800a84df0024636800a84db0024635800a84cb0024634800a84c7002462f800a800f002461e800a800b00145f8800684bf00145f7800684b700145f68006800700145f58006800300045f4800284b300045f38002849f00045f28002848f00045f1800284872f245e28bdc847f2f1c5e18bda847b2f145e48bd884772f0c5e38bd6846f002c5df800884672eec00542159766002a109cb450015083e54a800a841b2a4c005420b9262001a104c92d000d081e478800a840b1fe400342038fee001a0f9c7f5000d07b63f9800683d71efc00141e18e7a001a0edc73b000d076639c800683af1cdc00341d58e6a001a0e9c6f7000d07463798006839f1bbc00341b78dda001a0d3c6bf0005069635e800283471aec00141a18d72000a0cfc6b70005067635a80028337001c35880048333001c3578004832f001c3568004832b001c35580048303000c354800082ef000c353800082e3000c352800082df000c351800082db000c350800082d7000c34f800082d3002434e800a82cf002434d800a829f002434c800a826b1a4c00441338d1a0022098c689001104be3438008825b1a04004412b8cbe0022094c6570011049632980088243179c004411f89a6002208ec4d10011046e2668008822f132c004411586960012081c349000903fe1a3800481fb0d1400240f386860012069c33f000902ee19e800481730ce400240b78612000205ac301000102ce17f800081630be400440af834a0012056c1a1000902ae0ce80048153066c0024085832e0012041c195000902060b7800080ff05ac000407d82d2000203dc167000101e605d800480ef02e40024075816e0012039c0b5000901c6059800480df02c4002406d815e0012035c0ab000901a6054800480cf0204000406580f20002031c07100090186036800480bf01a4002405d80ce001202dc065000901360318004808b0184002404380be0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x8940bd81a8817b096c05e46dd90ae2f3a36cc855179d1b5e42d8bce800f001c47a46d5800223f2347c26f0d1d042e0858bca8d9f1dec5e546c58ef22f2a360c77d17950c2e000830a8d7f029c5e4872e8d7b09640b944d584c6135235dc24f010d04160828bca821f043c5e54107820e2f2a084c109179504360868bca8d73091c017421d843a2f321a6c00506991a8612f81a8843308645e6469784b21f2217dc00705f515c61378bb48adb00245de42ff90a62f3a178c24f0dfd0a46004869684e315b42b88bde818f0bfc0638dad1b4a368c13880c71b5a067c6d18da51b5e1eb46c78d931afe0a446b180df1ac909c60a68bca818f1a841788d8f04e21ae435080c7052236046b382ef04360a4c175829d0cc20ba467c8bf719f51ae63508bcb1af635fc063829084e335e46bf82710521031e6b180c71ac914c67c985311f291ade52c875105c11ad61b2836b04751ace325819105311ac606d80d704751abe5208ca1148d1ab65e68185044a0882355c051026d103e1e383c1081d1aa6272823a8d4f002433886968d4b2c2c6518b048cc3198468642f185e2365a23dc47b20c51a8e23d90608d430bc46cc4293852634e210dc21b1a911a7e5e7888910ad0ebe7a183af1e891a7673d888d1cf91a6e26287a102711a664c186d300822f2a34ac2a5047d1a4e002823e8d233a2473d8e7d18711a367a189c51e891a2e5e58107181e041203ec1910ab901ee03e807b054d1a261e08687878e122c2064685891e129420082e08c2b0e1c30a82428d07037433c82c4843f087c5e6468196de2da45f0467f8e121c0c5e5848f020d19f65bb831f0a410fbe39583ee8bbf173c0d8859e85ef1b2c4be42f38ffe201411e42ed975e1b62150c25704aa08ea14dc807101208f214cc5d50bbd0a1e12386c084ff24ec58c898484fb2f3c42d8c8910ad09e63f3888710f509d64f789eb0479046609d8c090281044e222844117bd03965228ca91481002e13c867d04ea09f41478dd5050e0bcc176800b04fe0a6414d8db51b4636dc6b182a1022635946b18da51b4634d469b80e50ec62f2a089cd3d1aa204646b18da30226351208ccd5f1a9a35746b98d870232366a176c2ed1ada0bdc0cf8d8285e70bdc0cf82f31b0e36740058db68cfb09dc6ff42799c22383c33e82791c0119f61478dd106120cec180c2771bf90a3e180867d05e2367414782f31b1119f66d982f11b2e363c6d88da5183a368a178c28f1b0a360c150829184f635a2147c27b05da35ba13dc2f10cfa19fc14782910cc209ea33fc2931a7519f610d8d4a8cc3342402c8d0a8cbf3b0c0038ec48cbb3bf40028efe8cb73c2c4ac8f0c8cb33f3c2628fcc8caf40cc59190348cab41fc137908085eb421c004908885e70bb46b982f504360a646a742ed85e6195414982ec8cab086c6a642939a6a34dc14980911795194e77883371ddd193e200823d12922902321cbcf16e61f6c429463d979a172431983c10c77061c112821e8c672f34114804b076510b6216863188022d6a10dcd45014e351a10bcda31b4a1ed43d88242810b2f3410b8085043518863688a5f08e5186e121825b047d18665b9882b16c1185e1978365061518564858984841325fc4c286cf0412090a309c889110e0e1a18ac00106ae0c52308c9d117c1182e4d789b90dc217b412189c917c1180638187070e122f2c313848f062e10122f6c9c70bd917e658f8b06862b0c5418545f59616329c58345f390b22f3a2f6c9cd048517ae3a186c70d8117a64288bce8bcf0a241418bde8bcb027411f42d787b60b5a2f1cb9516b5178621980bb0871177e19a85548bbb1e9c12145db8f022f2a2dfc94b12a208f202cc059179916ee2d384e30a4116de2b38569047d13e606480cd047513de27c84f7047516c64ed89e1048516b631384e10c3916763168323159e148a2cbc17b0831164e2b4817b0a4916462b4817b0a4d16260d683c28b0b0cb42b385838abe30942ac457d94ea2a045f0457b8f6e1ee45f04401940610022bcc93f047915de500893f148515d63a38a4c8ab71d2c5018a428a9f0e1c12188ff1305143e2e3850e8a6328a451382428a37225c5f04467967a119a28cc94112f9145e7168e428a272a0c526450f866a0e92286c72110f910be5c5842e83c32f2c0f081db0ef1132652f84c889f72f341108c25076513d6210897e84cb411c13290488997297c26544df92722922269cf9308923e52268d01920362bbc5788242899f3d9c7bd44cd9fb6098c7ee44bda0d212f2265c939084d13263a88939148909b61369072897b09b483844b9971e2e1c5f04205972e1f9c43c820515c512ae5c788e5177912a63a086fe89431d445234491979a088461283b289131024621840a890f2f342e783b2890340642b5901a88f74174316905e88e725f464f897a84db41b4136906e88db297c21344698cf6297c49c842688cf2c8449d8b0c88c3211c422823c88bf250c522442993fe10a2217cb9317c110b642188410479106e20d8bca8857093415c442993fa08f2110c2211799109e3a3842395062912210c9bf13822f8220dc77b19021de220cc5251886149a20bc9b1193e26ba20acbcb11920fea209c55b18921572208c9f914f6292a200ca0104790ffe49d8b0887fb09b433043fb9796297c3a8877a86ab0d541a7823a87ef) (ReplayFast.packedGroup 6 0x9fe1c38243121a09fa42dc5630b82157242cc70305e10afe15c8c2b057d074e488897d03a6261242bc6cd0f4e176a42ac5a70bbd1c9e39382f08d67037409b41db85fe076c2f9426b87221aca067c26b054d032e06580cf0475214e460881d1179214659b8b111619212e31f864d16b5211e3f3887e908b09343fd4841966e20f65898b0c8fe7189c3f9483583f2307c0ff4831863a110c2064421870e224c21048238d920a1a40fc4b7018a120a40ec8010ffa08f2365c6cb050d206e26e84db047520660c686bc8d67064432586b3136e26cc19b85d70aa9205e1218387124226e23fbc7d90db10b9e3fb82e6902b241c36a48139182204640188bc8e431c84444880f9102322c43e480d920a1c1a405c62d0c4e2d7a3fdc0d10f8908d6322865116b508be1178235078105ce12481728ff32dcc5ae45fb8bf61fca3fbc0910feb0a2c5e547f38c5a2d723f8c80316362c3a354c4e30d511fbe3ef87d5011e12223f6c31306151fae01980cf035e1ae23f2c17b03f9094e129825104751f8618b830a8fbf089411483c08317062c35e47dd89e613c411d41f583ea30a40fb47d5844a08a411f47d181ba12dc24147c990062c842fa47c78c4e18723e2c2cb035a0b123e1c03d045207ea3e0c03503921ae23dfc36d06de08ea210c421111e0e1a3dec95714811eee2698fa08757159431a855e84df297413788d307551ee65e5810f180604223dbc08f02151cfe7fd900e86733fbc7e183388e6b3e647d642fd85fa3e22399cf6f1f111cbe7b78f828e5b3d247af42e985d23cca38fcf1f1e65197e78f8f388cb7197c32d471b9d023a5238cce811d351c5e30d8e6a8e2b395473547139caa39c2186c30d1c8509de13b8e1e8e1f381470f465d84ee3862329ce051c310cf617e87351f090bf617e87331ee10bf617e872f1ec10bf617e872d1e950bf6174865d1e690ba632982e905fa0cf477346538ca63c82174c6e905d21c7c75646e98dd21c6c74b46e98cae1c5c74146578c361c54736461b8c361c4c72b461b861a1c3c72243c5800224944dc896311f90c36181830d1c5d0c0e13b83031c3509de17c82771c0d00be007800d048e014c1aa802e810f093c064808d0496021a1dec3c5139627541de861a895327fc381824f10721c9c254465597621ba223dcbaf0e3109ee13d873e852709ec6c982930cae36aa17cc27b05f219546ca426584ca11ea39bc73708f51cee132873a8f5f1cdc39d47a3a02a40923cfd01720451e6680a90228f2f3fdc80447939fee401a3c7cfb906811e1e7c88fa68f073e3c7d347819f223e923bfcf8f1f491df67b38f7c8ef73cfc7aa47799e823d523bbcf411ead1dd61908f2a856b3a8415a47739d460ad23b7ce791d191db673b8e8c8ec739e474747499c963982005c00b1c751d060058e388e7f364c17c427b8e7e09ec6b5473f9ace360217ad07705e90cee83a82f4861341dc83d4301a0ea41ea063c0c71c450a760638e208017031c0058e24851f0a7470440c78e7e0c0419d8309018e0a3c6e9473f853a383239ec29d1c150bd683c82f484db41ac136447ba0b611ea39dd05908f51a8e82b86a28e7341543514265a062099239bd02f04c9198681686608cb340ac3304343a0520d0a1a0cfcb06810cfe7e4833e899b3f1c26686591fa913362668fe28e6b3db4399cf5d0e5f3d1c396cf310cbb194c78e43219dda0c82183ceeb060d0c1677483048cb73b9417e4653867a196c32e8ee30ca63bca32ec65d1e01196e32d8f0e856b3acc15a42ef9d620bba175ceaf05d5197e75582e8867b1c7c19e865f1d523ad475c465f8cbe3b1a38fce930e3739fc38bce690e2b394c389ce410e1f38ac186ce17060709dc70142f99b520a4a13bc65704ee0c341818dcb1b4e0be213bc2771bed195e6c886559ace35f210dccfb04350d1667c821a85eb0d1417a865521090bd617a908c868b0d1432b86552105195e17a908a84cb0994822865720750996132904e8cc31984821865720711986132904c86870d0c8208657206d0d0e132904a86830d0432c8fd8868313347f3433f867e19647eb433f899a3f9219cc3390cb23f4a19cc4cd1fc10c8619083390ca63bea19cc65d1e110c8632d8f16860f0c1c19086531df10c8632e8f06860f196c78a4305860a0c1c3298ef6860f197478243058cb63c4a17ec2fd060a194c77a43058cba3c0a17ec65b1e210ad615a82fd1d6a3b0217ec65f1d9d0bbe1a182ef1d6a3afa177c65f1d990bae1a082eb1d6a3af2175c65f1d950ba619f82e91d6a3aea174c65f1d910a7614e8339018e373c183429d84ee37ea149c29306420c1417e8dcc852709dc6fc421b85de086c14982eb053a0ba4330470980822f2a308c7d3106e1a5a305c0b504b202cc05b85210aaa1f540c987c88bdb2214444888b110e182c49082430dc226cc2f6861082e709640e0818b02e51c1e0008949124a23f2382cb7316ee0c7c29446178002185a37fc25909ba05e40b9460187ce180233ecb730cf917ae12385ea8dfb093c05180868b2f15a42cb46fb849e02341e680868df309640df818d02e500260048bbc8def00245de46f5849e12a2255c00909551bce5b98b5c8de310e4624843a85771d7c41882ba8ddf01ac03b84368ddb10f460484368dd7290c6428a4a8dcb2f3c42d8c7b10b106a612f8569030e))) (q (q (ReplayFast.packedGroup 6 0x2c062e782a695ff131421e4afd987e102257dc5c90aa915762e4855c95f31d843af823c95ef0c745724af5826e303c09c481983822062577ca6114aa1022576c83f15d72e645b24ae9866e1bb2493c9490daa248c49386ec95cf10e4622843695cb1034601840695c30c7411f4add863e127c2064ad991c221da56bca6114851fd60528438812302443fa4ad5907e2e5c5b24ad396ea0bfa567c9290da92b3616d8a7b0c9f253c3274acb8ea22b2652f8a42927f24fc40a4ac796422c3a562c0430231017e02f804304392b0e5308a55080910565e586d10829231e5e588c700720422560c17d03f52afe46088c703f12af60bd85690a552aee09d806b026d2ae63b08400956f2acc15285e1047d1d5e7a6868c8e4f1d5c3934ab5972e2d6a559c145013604f2558c10700de0422557c3c701a212cc4e64aad89822aae05284328bbb1e942ee4aa9863e0e2a553c1f7015607e2552c9391547297c5224aa18292052c5ef47ed87920ccc3f64a9f822a08fa54ec94d15211bee05186fa93df402c3cc87af04da404480f86590e7212f44f74a9b837207da54ccb9716b52a5e24784a5149624e254ac9cf05f12a4e37186ca8807100c629840495232a0c3ae8a40919f2984262845d149522a65e68187044a0872438c323123a1b52147c8711c2a2f347008915051e38747184345868a233a437c34510dd1cde1a287368f1f22a43c743399fd622a419c4343868a0d0a266c8a909991cf6438873c8cb722dc32d4305916e0c12183c8b7060d1dd645b8774853b21c414e427790e20a3a10dc21b10e209da063c871018d0ba610d8871116e0ba238bc87104361c5a32bc8710436195a19ec21b116e21c419e465d843621c432e46e990e2086c374430d90e2086c186430390e2086c18142f990e2086c17c419f90e2086c0cf461b90e2086c30d8e708e93002c3a442fd90e222dc10d82fc8f5f0d143d74265868a099239dc3450e7519861a286608cb30d1432c47979fd61e5a3c9cfeb0f250cfe454833e868322a47dd8340951b3fac7f94a879fd63fd2535ca6b0ae129f63ab8a03148129ce11d82d7066610ca538c1bf038608ea537c2c118320b0a0e5c1cb039a08ea534cb11162e2f8213ec88904f9296e16581bb03ed295e0868bf30215292649288ec93eb27cc4fa823c948f17240c682a69463031409e4a29843230b41104a27878e0f0424443bd9e860ef47a24a2586ae0d7411d4a21907e2e645ad4a1d909620fa50dc48f091128666d287ad1b4514367b584d30a19285e10d88711c2a0c32508c2cb03760b0a507c94f141729ec5264a0994aa290a503cbcd0322087a1d7c3af1e6e3c6479149ff84da1ce425e89ee93fb0a6c582491d926e24f411e482d905a2f3a449cb2111251d0658c8b0c801721c43a0800b122a384a005c29d001521c66e3817d1b910d164388bcc8437086c48e8bcb0da60d12454cfbf1f7a22a44f8ca6d179527be83e82f48e4b1d5c39282f093d3030c46949e1972e2d822e3c1bb0b8e167a4efcbcb019a0b2c0198106809306e44d24031809200c435c45d78bae172458449dd8936128c5ef49db838a071c58347e5844a1f924ecca61091e1baa435c0c310d5275e48b8831047d27565cb8b6493a7175c2e48b0c93a30cb422186ec939f36940a68da2939b123c24149cb866a12cc21e49c98eae1d6c11e49c7847a1fa41ec49b180a626924d5c9f91341269601986b893432e645af428b85161c4420548579732193421e47a797961e9c3668857133f31e4360485790ae2f2a4c5c28b0e2212223fbc98b18f21fda4cec031008e1ae24c8c5c90b3d1bd639286f4931b2f2c46886d108351fde5e788870fed262e5e788870fb217ca4c3c31712d1082e4bf820b12f925ee36981b90d7125c646b81ad0579080e17f82030db925a6198830a92c300dc35c495f8b6e104a044c097011122561c38895048502be2aa855d065a02bc11f490d870e090c486898492bb2e5c45248a7914e26124adc6410c39254e04f80868def2e4437b494b8902407a49ad00d203924ce0c38569082524c6436862907f924be5e788cd110a1b92496c62b0d1d14367b982939f0e3e7213dc3870c2614320cfc27b033e0a4a48fc08f0fa924761a28041043524660d689128ddf042c08386ef00ba08fa48bc08f088e122248ace27045a38a2228cf9308a23e52489c23f0faa00e441a490f8ab2311c2ae49039ffe4032480c963136923f6052813691f70c0419d48f98c9a18fc5af48f79ca2396247ac03310690fbe17983ee91e7010441a46f7967e1bda478cb21160d23be199855491db241436a48eb8bae2f32474c6350aca1562472c36906c608ea471c249049608ea46cc0990179234e16581ad0579233e80584810f32404480f886e916f3b7c1918ee091533ef42528fbe90db159443647cb859e0b245ef43ef8f961a5a0f9cb990e560fbc0f9887c913f221444f48a798ea260a452c887108d228e19985829143174c148489f91162f8244ecf8b1f41022604486ba91373e847da4899838a0ae244bc0550fd52256486898091270bcc583488f832621da43ac92b167a26e222cc459047d21c681e85d7207d21be3d7865904da1ce418084bd067521b62b18bde90d70b2c2c448699246241c36a48679112090a431c36906c60a8242fce591cdd21764bf8c971301) (ReplayFast.packedGroup 6 0x16dc1a649b3898a26ca63fc0a5086931ee06e875298f30bac7428e9898eb0f2411d4c71879631aa637c9c9173910d621a843298a7165c635443598a610d25b1cb6316b531b62868ba898d70f044e88439013608fa634c17b0ad2147a5dfc69f177d319e0bc852098cb1014039840c831f063c37f42eb97f60baa32dcbfb0cb50bbe5fd82ee8ee72fec3b942b597f60ad2174cbfb05d1318e25b83c7014a1bc415283c098bf189c26c852896c732445b14b898e8e2e2262ec23f07820c642054c5b8e8e297c5264c59847605e462a4c578c96027421b4c55903616dc20c4c518792313e192830a989b2cf45864c4b866e26e2624c0db00a21ae248fc40d08120c6448f46258c4a1a3a623cbcb00721ee2575c9f915d515860c88560988b10f40368432988718fc3268b609883122c1e38482987f100412c8986987b2f2c53386d10d9d30ee1e383cf05c10fa64f683e89873015c09b4c3593f22d6a619c745118622f247bce890d221a7447b4c2d80ae0462615cb73179d309e7438e4f0e29308e52a893914953086299900a983b05f42904c1b82da05ac3b08acc815302a42af40ad815a14a260ccaf90d5d305e16a82fe9073064457d44df94f6137a320c8eb167a190241bc837107208f260ac0c31795301e603869698271fa434b4c1192862822607cb2312862c1a605c75f0535302641589d4980f064c3f48bcd0baa1552602c3cf16b53006316862716c12ff605284b708651ece5e587b30d9a1b125fdcea705aa3a92063c0c71c2a38725fccf5b079e3d622b5d0190ad6406a3a6c74d10452fde5e7883316ea1c440be88c305fd2b5e18e851e8be318b42f88b608177123c56b40b9817202ec20540fd822a03f42054bf594aa298457780f308090d265e5823b01960d225f8c3270615190632083ea936306f44d84759979a06c415347558eaa1d6411e4b7b8456089c5ef488b97c2222c5bd86dc97df2c346468b0497db19ec0e282c497d712dc15242998532175419a8c610aad2fa6700870f1c6238cc48a8e130ca52e7e06882cb05792cce13a8b328adb2e7c2b64be7972e20ac5b98b64977f080c1214b2d80020a84596481191c21d144084bbb853623845d6c74511792a1e1e784c518ae2d622f5c16f0bd508e680e8660846308c411c83c08edf27e453f8a408bd70bcc2f547638ede1d8c73d8e7d1ce630e473248b7879e0f1c357479794aa27b4526479392ae2c1a0ecc6c103b21b3a34acb5d192a2d8a16bc2d7096e178434a478f8f1e1e5a1a0c3410f2d0c161a0879285d70bac182429d853a38d2063c0c71c6d1e5e5438796899b2a1c8024321899a3e647d94307860e22dc1908f2c96970c1c7944a8d860e3c9a266c4cd15190cfe7db833e91af03845df42d5979e235c16a8bca963f060443848d9804223624c3c6b504761aa45a543d186c60f444c34add97762f3a544c62d15b9231e46188c6949318b458f49b1818226c249bc9371491291e0e08a468fef1fdc5e74971918625c24f5c8c311ae06e415e48ed928223b2434c94110d1211633c8844901b27ac4064a2990662f3a3e0c35f0f811f8626d83330fc101f6320807c938f06044e3481980a22eb21a7c4f1069d1fb61ac84ed0fd91c9e4fd87268c2f280449f44e389c60f2418b861689df13bc40c471d94522f32024c0cd00911c0641487010e3a0bc21efc24b01c20f7c37e46f795121bda18ac4db07b60ccc18a4be5905e1f3c3fe86968e1f1cf438747b78f6e2f2a5f1c09902792f764848a0c97b7255c4aa823c97b32e545b1420b9642082a5afcb7516bd2f5e5cc8b5e97ab13b4277823a97a720cc5ae4bd1861608ea5e4c7cf05fd2f1e7da833e978b070c5e1c0550d712f062d785630a51279e59086d112f926864f38b75105626825dcc9e717712efe071823a822303440884bbd8fa61a5a5c0cb810ae12eee3e688870dad256e126895a97732dd44158aea8bd32f3c2f482fe976f01440a04bb58976120a5d9c0e10d75271e0b8816d104e271a5d8c0d501b208ea5d7c78f0f252eb606081af13492eae7ce8ba9951a3ec42664ba780ae04ea5d2cbcb070631c42ed4ba19b4a054c6d14b9d929a2a0c520489b9f16226c19f4b9b929a2d6239acf4318a23d1219cc7350671170e5ef85c304560eca5c8c95505352e3e5658579928a15e2580cbcd038a2c025c6c80716092e265418a5914992e1e49d8b23161907fe0ff8bf903f91ec60a687b117952e165aa823d12aa29025bfc74b0e0620a41eb4b7d836a06e411d4a5794ae2f2a2f4cc8f0bd10596436816102ca16da5bcc0ff047d2dde732869d1cde3a1254acbcb1af62a5231dc63b17992b2603b86f08ea71d4c5644b6d85b6320c2084b67845208025acca4b190629025abc9550da923661bb88d896ab27dc4fd823c87af27ec39482f0869f0f5c189834f12d109c60a4814b04e20dda5a7c75d169d1a4674586911cca39ba2d6c3cb0c8a16b25a9c2c118220ae25a7c9f914fe1aba5a5c32f07921f825a4c0d90d7128264f68a08968f08ec27c86b88d8f1b1c1434b45898a2a0c1524b439796297c36886c0967327b4599ca5914852cc606a8b26965f0adc7484b2d90562a62594c2cb03f1193e3278a40848b2f2c18b8b250f710906120824517bd2c9e05086ba964b02fc060823a963f2dd456e4b11950e400a585c3350dd9)) (q (ReplayFast.packedGroup 6 0x12c08c4d699a161cb25f4c1fd17e607ea147c28f19cd28ae5f48ce69217342c5e78bd3179e342c4198d6307ba18fc5e78d0b1a7635945e58a6711861c4425b8b751216189c291490b8a5e14b43768003177e242c5158a0c9acf0ddc09e434596220d126a7c86d1a9d359626c8bd2836b0b2c0da8cbc9ac7342c475894d1a7222ec582412d8d3a3a12094c12d02522f7a685cd0b179e2dd45ae882a96f32de421e4a6b963a23545354d61859606b46afc5851225357611d8a2512c134ce3bf8f8b1a65356e196823e91f709b447d4d0b9a1619e431f88eb09b2037415f8bcd0b82174c0d68589184e0b342fe8d5b0a5e35642914d5b896e34d26a7c9ef0a45342e5e68bcf128629544758d5b0c46292c3888d0b15020b545ba882b1a9e1b726adcbcb0596030c2c48bcc82b336940ac8da29ab3250c3a04d2b898234aa6abc4a717bd293e0d68bcc8a4714a460f8522805f03640174623949e29d45254241848208fa24ac5b30c461254169868e831706ac0c54d55807e16d42498a250711354e48589bd1305341e6d1815b1a0d354633c8b5d16e909e663e82789117222c5e74b27811a2c9a6a7cb0d10822c7444f4251835609426a6c0a515e9352e032810699f3089c67c4d49899a4042172c05905c929e644f8a790bd930763f48697177a30726a3c0df0e961d3c2c34cf7904e33da6a2c3370869350e17c886b1af1347e7008bcd1c2a245468f4ceb859632ea3abcceb0ead35060198bca9a7f3cdc6944d3d96f620d269dc8eb12761d0269cca551286290a68bc4b71a2d34de1e381130de132ee01f8cba9a6b0f1c089843c82c7058c0b24d339f422ebc5e38b110d2114b6297852d0ad23422698ce9d05dd2de6622806380c62de2697ce3119cd34b60da818e9a570f9468b4d299e9a33aa693c03f1651349606f8c109a47244c1bb87c09a43295457c82e09a3f194c28b4d1d808200fc4be4d1b9ee63e1a68cc3a70699345e050843290bb299c42e4cfd927633f2350c12b0d41345628b8e5a9a271d045868b230a41344628b87149a1f0f1c2f2c3c10bc923ee47d86a3868612f635184bc9a1b01dc21d4d0b94b20b8406f85888bcb10f421c83290bc90bae74c82ea9a1310f46228a9e906f20dc1f44d0782ba2f7a682c0a50d550cbe197830a9a07025c21d46e996462c3232dc6e90cb5340606b80a1026d21761c3885c99ff1b344bf4cfd967a1d0267dcf751f0e134c7ce472d8eba2a0c3964cf985a207e267bc7e917791f0604d813c8183014406087c08eab1d5411e86e3050d1b6e401881084a309440c546558caa1b6a67acb75181133ce0528af48e5b29544a18a4c8e3f1c7c3964905920a2b3a5e9cb7517a533664a18b0e982f20b415c4ac787ba124c40f481192762b1a2f4c83f1021163e29485250c5a33622c6c0dd1131162e3ed85e88b0f2f3c11e8bcd104e1f4c60b85888aff2f342c585870afe16342c7899084731e64588823893ff19844ff4bf984ca1a8c5fc444f88a208fc7c9844f1f2933c658c893b161d08e68088fff203e403411c89fe90bb2174366861499df25345c44ba5974a176c36981f6924324841214ced93e62752174c2e90e59296e0bc8a5a996305f40fe4c778e9e1b243674829936a31dc4dc48238dc6208a37ac8290de9309e16382bc97f70b1c15e4bf984da12f447d47398e7212f24f7c61f0c462f7a348c69113dd285e6588c27142d0d16348834490df1a44437472d97f21cb23becbf90ef9133e5fc84ce8437309c10d42e9984e32c41744717984e32c438b4657984e32c432b433d97f232c46138bfb06791976613865c8dd3309c65886e8861b309c658830c833f309c0cf45179962145a30dccb1184e186a3a4ccb10e91002e658800b1c96398a17ecbf91962309c5fd82fc84db1a4413644bd8d2212f2675cbf91ec533a66588e4899cf32c47234ce597f23d92671c29b161d338653386d30d9d2486490881718ee26d2433c88710cd337e52c8751148500be01b802e99bb05e435e4cdb806e312266cc17d05fd335e3a888bc93ff1a4439d89fe99ab238c3fd4cd387963012668cb1b10062c1a41cc64b1071333e47585c916093336541894d1489332e6588c270cba245428b4cc98c6a331e3238b7a998b1c5438cc71905d532f601f8cbc99872c8c5834cc196e62f4a65fc059054d32f60bc8cbb8b6a07da65ccb19160d32de199843690272384412881280c3011403084fa996b12fc1484183830605d435e47358e6a3cba348d0650c9a419a118ce750d2108be117823102250dfe1c18c7306fd32ce0d98bcc831705e40c54cb19c7a20b471f4cab82b204e2654c061047d329e5889010994b25244a7823c99470f04203403b893e00ea38dc71b0cb5328618f8ca0810f028c1e680869943189c2944c9f8e9e297c4a28a44807700ec1c44c9d8e5e0ce264dc43b181a10f264bc31f0a3d325606e82be991f2f2c047849f14ad32360bd81fa8607309c6c789cf06052a5611e8b550da90be661382f91529309e6b180df1ac9286672d8e6f184d25065468f3a8e6325044a3823c88f711ec39842f985f2067c50c8d8e88c3118415c46f98fba1be2645c8070d2d2a6e0198a9a99132dd441588f8990f010401f8982990b08fc18e83f699032f2c0a38c469557192c5554ae195c20f04640823e9907111c04d86f09903) (ReplayFast.packedGroup 6 0x24e43cb492d894624b20b0c5a714b504165e5808f093605840824e3f9796127c5584e3d80e601a421c4e3b80ee01ac21c4e3984760d5471bca71178538d64a18aa3148a2f2c0478aee9bc72f340d68de295fb2bf4203407980f22bf47124e338e7a2f3470a8e1d19e523de72c8e7511ed2a8e4a18aa29c63007c00c809b078210e2686c09b1a1a04e2717ce2f027201dc03784069c5f01a403684068b172f3c468858a9c5b2f2c3888a59070538ae53d894d125626ba712c07900e2101a365c23d13921b2a3e5cbcb0f961ee2711c3c906661bb2710c4470136051405e4e1f8b4e1f9221fc64b087d386e5918b2103f9311625983351889386604d86f100ee04e2684cd090b0504b617c873d1c3a34bc72d861b025a2f3a70bc33309da20e2709c333155538464f68b5c96571b445958820976b123c5da4e0f96362c1a0f9c8e103e51c36533870c9c1b25ac3604e0b83ae203a50cca1905dd1c6632b87188f8305143e041db82fa076a04fc09f026d382611d87bf1891381e18e87d493e3363c4e7865c91232244210471f9e321c7a24bc49713e12bee2008b5c956b13ac57d40ab907e2ad2041c0830156087a702c83f16b5380e1e783c70dd532a641a8aa71951178e4fc85e28aeb297c4fc85749bff2dec0fd4dfd879e110c5724dfb87822b926fcc82d057137de21c84c5135d37d6114804f076532361e087df191937ce40d8582925b16cc4964df187a630126f7c93b1646169c6264ded979e2dcc36c41558b6e21b40258155027525261708a4b12922be22e3c5a70b8d358e49a86608abf1d746b1432b8b6e0cac2af4deb927235c2056c0ad0a4113d649d84f49ac723846b148138eba204a197c3db065d37a604d8138941b27b45064de7899e1dfa1d3c32b074e0e926f2c185047d378e5bd821e9bc306c43ea82229bbf26c411d4ddd8fd22f9265ac83307d12eb63248cb4919323245d64bd7907e2f5a5afc1c50cf6167a4a2c83316bd0bde4a282f69bb7120480e4bc994fe1d743574935a016120449a491b905e2f2236ac91b0da907060e481c09bb3064c1534cf3922a34ba649c05719e515760c3855c90f321e443d8c929adb02146b6490f830e15a44874cf3898233ca0e0c1c10475375e25984829bab015c25d89c50749338e49d8b1919c50cee7278e5906762f3a6e9c75d19992f8e0a28be29ba3031405284b7156d286668f8a189b9f3a141774ad997462b626c4ca8d1b1136de14d8db69b9b2c6449d8b0c823f047c5bd4dcb8d9a1b026e4c83f172e2d82181cbcb1af60c0a6e3c01b003200744894dc59ea21df26e1c93b0e81370638d869d179d36fe5e787170d3a1c6a15dc9ed1b7e0aec5e78bb891a703444694dbf8b922f321b1c91112f906860d0897c865f0d8c1974dbd84ae035415f471f9e5e1a3438f447394ce1b242394dbb85d62dde72c8b769b7324ec42e43e786c60f9a17ac0a10de109b613682f49b6f250c5844db5828e0fda6d9c8c319ad04fe04d813e9b630a846c64bed86da11fc1508bec9b37366c5e74d9987ba36626d7c0df05aa0dfa6d6c7e5122536ae0198b289a0f341c6d247198e321a726d4c2ef060d369e19b892b17f9366625b8d988a271d742894da19f3a0cfa6c6c0c31b192ed60628bb49b3f06ec5cf4d9d96963cea6cdc7111186080a511c2d30c4924fe49f823c941b2dc456a457b9b4a15ec6d1470d8e1a288c5064d998c8a1fd219dc71302590c06180833a9b2f2b0417f4d9596ee0baa6c9c35117693646017834f0541363616581ad0589362e0cf86529b133cec6c3cf5119d1361604f86ba9afb400480690210cb209941808d7d0675360e15086829b0320946194d7fa0024034810865904ca09b417a8d7d897a0d0c240901c9aef3c644114d758796044c21c4d5b9ab61bb26b9cf8d1f41339602585b697a320645e8496995f235c249ec0a50279247e35886aa9047197c3468d288ee72e645b243e787ce25a237cc49f123d004e12a80130df117a646485e88e8724f43a18822860f1dcc18342b5856a0c1a3bac7730ee90c2615a877484db09b4184430184da0c023becce50ef933be6728f7899d333947bb429d853a33a2063c0c719d10bbe74f82ee99cf38cc6734ba5974a2f2a230c82d08c131ee49c8c7a99c327b46774c179066305a36dcb3d0db531de63b8bca98a333845e545eb82d617aa58fc177163d236600f88d890e305dc0c0887089d3135c0d885a7132109462748250892b199424a46f58e061bd21bfc37f1795291e1878c5087a3136c1e848ed948e2f323f0c9f311d906e61e487e0805f06e40174d7194aa282a6b7caa114612b663f4872b8e562b626b6c3770275336e1ae8cda9ad706bc0d5823a99b706bc66d4d69929a2c126b1c8251179342e742871897f31fa4413887a973729ec43a474b8e961d3c11e4b8194f62e6a46aca67163a235228bc5170e25235646a8b80921729544a18a4a8aeb250c53f857491d319641a18bf885772f3c68582bb17a5187e49d829b0eaa25ac2eb429385260cfa296cc8107810aee6b1890b1a762f3c68583dd09b235a45e682bb07ba18fc33285f70a4633d4297852c8577125449d85d30b8212dc062863f19ea14b419b852f11da148c30f8aa1027a029c04d88e905760a6a474c5d71646164c6b0452d8ba630942e084b7018a23a42ac8aa10a5a)))) (q (q (q (ReplayFast.packedGroup 6 0x11dc59e8e2b0a8e10ca058c1910b6e206c12780b111d6155c19681ad1cc502c65828b0d100e202414d84011d8e24045ab40299d8a24f4052813700ae23c40c580591a0a01d40148b3d1b4e31345c68e2b135e26d4582896305ae28dc51c89bd13862024383825f048608f43808bce805302c403a818b00ae01640528ce3032216dc11f87d510b6228c2c1841304be0a240bd823b066e23ac2e982110d7626d44d78091070e28b451c8e7d0f6204745ef85b317d200a20b4c0a51cc1009e00b8bcd08fa11fc0b48959008a009c00b8bcd08fa2a0c59e8b05171a20242008c5b0ff62f2a0b4c1ad057104865428b3b095500b659a883c80530e0c16a8ba4804f2f340d680270052005c23f8959005a0004500818f04762a0c37d8168805b11fc00b847d057225640168a5513da144a016c47f179a005c23e82b9004e0164014802d12b211dc231846f08c204842008a8302d22f3423e80170ff505a662d8bca82432f340c88807199e071c10f40b7816a02dc2aa402d8322192c4ac816d02d605bc3a68bcb0532063c54186fb0476206c05a81210aa9009e23e801708fe0ae43ae8959005a009c0b48a830002280462d8bcb0df6063c11d416982d220243a186e30e120a1a0b4c47d002e2f3423f82b908ee118c237875d1506296c23081c709f504860b5826a805b11fc23b846f08c613ec5e687df0c9600b419687d5013a10e42ba8bcb05962ac2016c0a5087d005e0228bcd08de118c23e847708fe256400b8247005a009c1b480291a0a04844168bcd02d22cf45c6830b066e20a42008c4d12ca144a185cb3d171a20b4541824d0bc610047478c9b18b62e1c3ef8b29179505a615e842b0bc6309c166864b032213ec45082a70456153469a412189f62f34682812102d220b40e34017808a238c05a80b7016611bc231847d08ee11fc4ac801711c601145e680b5016e0e2c4ac8b04838f192c11482250fbe289c0e387d519c620c41968c9b13f217ea0e3c9171c7a15d45e54169979a34143ae8a830f2d04865e681910c960af427d82a711d6356409088a103ca07741f5853f0a5e10620b3c2750e5901ce7fc8344802f2f341c58cb3170e356432581910b26059c3258bcd07162e1c00b8001002a20b41b9880710120a6c0488af908020bc40538a73087e1c9c50f80731d8a16dc4168c011be214ac291807f04760c2c3df8dc282cf0af445082cd0c3e0fac0b381690b822f340e38b7b043d187e76280a5078210fa1f5c8d3184e0b345e585751a690e2e4758b3d0c960faa1b9cbcf179a000441680a5071617f43208373080a2c144fc880712d10e2e1c58b5d16c227e43288bfc84d71b8c30f826a9d9f1f545f44045979a11f423f836d06de01144718898808b01141b7836d11c53b2e59e8cf099c7192c2c24045979a0114272818a813f2cf4671404588de11dc23f89590f7e1bec05186bb01223b2c5e680a30d76024420a8bcb0ea204f404f8045179e230c1fd86d31d9e29ec0d885a7191a1bc2767cbcb14be06c452689f90b4e32343784ecd8c9218dc5bd4ecb849e2a0c37d8a2917962f3c52f8c5b1186280463b823d11c22f3c4038c329d930f0464d4ec7866e248c5554d7193c635c2762c0a517d510b65cb842c9d87097c29849ffa03a41444ff4d9f8cf6367a760c6771d7f138442a4ebd8d52215275dc48d090a2dea75cc31d0a4507664b5838712ca076222ccf9508a2116275bc83316e62d8275ac091011e16dc2c74eb3979e2dcc3fb469f8d3e2f3a54fc04f076514464338bce82cb14540bd851115ca319454f416382ca058c0af85b69d6312ec02b8aba9d5f05143db45c789ae19ec1b385c69d5b123c046840487df1f8c1f7427f870e24ec67f827e861f0c3c5f84eab98e62602595c1931656251e116821e8d3f1c2c34f474d928e0a6c3a64ea996c218643168c848b63090c2d88cfe9d4f2f340e285cf1bcb0ecc10f804f1bc9013610f804d054d3a961bb8289154103963ae8a8301c93a8e6ec8ea19852086274fc44708113a760468b309d373194031840c9d3327e45104e9785422ec444c4e95913e209440748f1900623c2749d01f20222c445e384d31f413a3e59e894d17dd0dce00b801106e619142194e8d898a12dc52240a98152155255acaf91d1a185c19b892515693a363b084011439210e5b98bce81732f2c08580b906ed1c9642187249d172f2c52f87a69d0f0cdc49584369d0b20ac5cb8b609d071274315831f08193a060a584af02790cae195823e863708fc18d83f69cff04b41754e7d898a29ec21c4ddb897a1cfc6ed83429cf7024417f455d847e16dc2ae4a91994a2a4273cc4c5152d39de04884049ceb0174021813895a72b4c5e74e7194ee2f82736c9ed063a37f2735cb250476014408c4e6992862b2a733cbcd036217244e886331cc72f343ea823f030e087a730c1910501395e3ea821e9cab01644d74e538ec21d7c7254e4d953a201c40484009c9708f420087068d6f27b435b407980e201e2724cbcb044a1f541bb8e47811e295a37cc7df0df1377e35a8dde9c3f06c470f4e45844a39125f3c40117cd39160c2821e9c87169c6334e4196e62d9209fc145027d34260468a568d7f169c1fb447b844a08a43ea832d1a110b9e173847b0d7d2c9e5928819164e08ea46cc8d9050a0a345ef4df5979a06c42e78df494b7) (ReplayFast.packedGroup 6 0x193444881db05cd257e2aa84d70152169c2cb829f01be1d443ae8c810cee22e45e58e050fe6193444b8585156639e43b8484d86ee08fc735884d07c619342f8494f8c9a202a49bc80b065a215a054c677179e02a4660492d86b62d7a308cb7b03f913b600287d4816f22e445788bb1572184455c89f90ea22f2c05b83cf117222bc5a88bcf0fa6399c27685f28c232f3c5b987d30c22186443285f2909b05142238e231cd513b644680c8816f18fc3268619179d02a62aa88b901be22ec14f82b10eba1d444fc8ab9079e2f2c74e80a91856310a054c259179617244e880a904b202dc0c98611179d02a659384ed0666388c054852c816f172405b823b1cd601440a28de09087130c353437d8b560df43654761917222bc45d8761179e2dcc7208bbd0fa620a23b0c7610802287455a818715f21d84200861710861d743a88bcb01be2bb41e589d115d20ddc1e0804b023120a643285f28b7b16f42e68bde83c307842a745df8d6a177a406c9c307211556414867701be06ec3ae875f0ec21d445e582cb1b1a2f3c12a82570aaa00440198e6b109a08f44068bcb0796169c31382010a5a24da2aac92d105219dc3a88bcb1b1a095c5e788bb1b6213dc00080b315f2169c3138554926f2bdc1bb492d905219dc3a88bcb1b1a095c5e788bb103236c427b800115f2169c31383170aa9213616588b91176304c6ee817d0b4e2a6a3e6c7cd070d20a65e785a711721d8441487511796363445a88bb196a2a645e582cb03760f3c2008b9716c2300473686970fd10806112817b04010f8e1e48317109a0f8c572486f9cd608ec0d78376909b0c5c2dd46978d2e0fb40be884d0fca2a6c48c887f11c6032418b8e249053169c45c87610ea21d74158829f01be22ec5e58a9913da32045e78401037621bc11288290fd121be1e0840104b20f3c74e886f1cda2b941bb83171cd521be3168e848df71bec11d48298d2e0fb465846ad8c5a17dc5b0436394aa0d8a0d7cbcd035e014435646c389ae257a143c6c30dbe0a1a3c3cf731f1a1e1c5d787991d2621ba3decb3d16091d560b7816b167a27f220ec82d083915262a482a6834f2e545ec8c9116b505b647589ae820f27e453d816d034e041c3aa8bcd1796030c508886b105a178a0d3c7bd167a069c35247d18df6261a3aaca5f0e9e137a0b6c10713f229ec0b68755129e29343a78bcb0cf627a45e64755929e2cf452681a7160905b64a7892b14f61d54083824702da0db45e68a5f1796034433d81c51bf22e544fc8b5305422d6a0b6ca7b0cf628cc530816c8eab313459e8965160a06944dd441d8c1a2d6a0b6c8b70fa1041e4fc8b95129e1d845078bcf1066306c5ad880914f605bc0b5816d020e297c5e5894f02de05ac4ba8967033a20a449b8390820f1d543b0894f1ae227e45078a5f10122f341238b95179e20cc5ad8bcb183624b46008df1020e0234530841d081a0c5c11d824703560b2c6c141078ec2283c52f8bcb018a29844a78d7102de05ac0b68a1b12d22f2c02082cb020d25a63aa841c926f19d41b38826883b12dc20e8af4925b253c3b0805913f2283c4958a7b050e259c59e89ba920b136444b490194822d6452580df14c21dc244bc23f0b6e3ae2448c193032221da073c0e701da10121bcc6d306f2260a41ec75115022a92414cb3d1b6d209e1e98bb481e703cc08a851e89572d0425547fb9506296a3b9c5a70b2d1dc65e583771c8e08fa3a6c70306fd12ae54784aa8e4f3aac4c24725846a1002122c4b5052104361e38ebb106103be0778bcf106503be07783cb079e1fcc1e683c91006169c5818bcd196604345f980330d5208ec0c68725063a09146334725878e0f3c56585a7079a0f2411d817917d21aa466e87190e9a0abc724424599822f3a086cbcd10062c0c2d38cb30e321c9407783cf07962d6c32684d7048a0f1c0868bcd01de0f3c1e58b5b0c9a135c2c280aa821b08fc1bb808f1596030c086424587960f3c4ec80bb119e037c3e0823f01561612077c803179a32cc2d387190e4a0f045798b031012201c1228803179a32cc2d387190e4a2c0c404880708020f043f989d715ee276407788cf0e4d091639689d715ee2b94530849f12260c8c4be8d1d03ea05f40bc8bcf06ee0324122888d11861dc436b474d93b202ec46780df1a451cb6316862715f51c9e3e0823e8e4b200c6598bcd0596371a38cc17b044a2fa2384c99d04751c1e4fa8bd28d9706c44c8467d803e00641e783c115cd1946262839f082d190625b8c40853b0a7471380c704ee38046188e2885c72f2c02082e28c3f10f43268e048aab209c60e45479bca2f32295c5790d9513c638c8bce87df0dbc5f6430d907e2eea0b8c17107dd04b6186812c88ef004471b41c183823822231c9ed1bf911861868e7e88b327e43b9443f82d61d32219c237112110ae7228bcc87d7278c6f543e78946288a1f2c8e11b010e2e4f2890486e72d846578b5c8193023c710408987ca095c064808886d30b4c496434594061c92185c369112d0b5e4f9893684d70dac4d841c796de29aa0b4c4f107cd004e0078012816311647c940459aae34d2014c96d1e31009e316867d18c2325a00bc64b12b22f340228017004e11fc762846f127a029409b805708fa325402c8d0508ee05a403a80290162009c5e6847f08de029409b805700b2)) (q (ReplayFast.packedGroup 6 0x2e46011801d1721307e0108023003a189c4824c178376037460b8bce983b067c17c8c1b9b1e132c6bd4c159272144a5ffc109156232a2463c8c71cf6295a5f6cbcf10562d02105c6d104152f665bd822297af39cc7444b7781be2ddc6568aa297a7250c4904bbb9e5e1a3469f45438c66398a29ec53d0a860a9a5dac4ad0882326a5d2c8db11791c0e1e38ec88b7f0a6c2df45dd8e221e121a2c8c3061a1c0c1a245bb8bba16ea2a4c5410a91048e091812708692e5659e894d16192e461e083191a312dfe58c8cd88ae722fc2b94b6b8c9a19145b04185830a08944ba4203800a008c00e8bcb078e122c18c8c5d0d122f3c048862d1186080c2ee837e96af129c26a480d8dc220325a9c03d045207e22ddc8c30b75232e4658bcc89bf297c26f4b4d9006335a58bcb7f053636ca531cbcd00ae2f340c688cb8baa0a9a2c0c581198522b645686a490cb0a6c4324571962e232c5318b6b0ae129ce02c88eb054d24865228cad148523264038cf683ff2dec0ff45bf8b7e1ef2432cb3d1ad121862598d0e8be319342f8402b8056036406a881a8e3b25343de45b190062322294ca6d1489045e2da811685672534159447f87822bf220ccbcd0782013402585cd045e1c72159ce4d0f79045e3f287df078200f441a402b96a611fc015409f924a21c2015cb5312b2027c0158a5f01862f2a04fc753182900ae06f8b5312b229142628117079e00ac1598861005637bc29483171762027c0bc84188a5316c40158def013e14a2430c5690a7614dc6358533009916ee385837e813f00ac5008a03013d16c601586270c5a372215bc04b19550a8e5908920822f2d4c4ac80c31796297c06f8b77195a2912059c4011595010e5e68229106a010c27d402b805620cc5e7402b96a611fc15b82af01862f2c5bb83cf0056189c1c2402b80562f3a041c627070900ae5a9847f01862f2c5bb80df154632b41e784c512b2320c52f85770ab6035401582b3055e230c5ab823b016a2f340598193184a061c1d585b1183e29cc31980830546274457088570246191c30c84fb112e21943158117131516c65e58aa3195a0f3c26280b5155625646418a5f14e618cc00282a308862b84053885706e2186443d8c551112221c59185b0816732b41e784c5053636cc1198c8312b229d4059829b1b662f340be8c1f02f621845a68ea9199e18ca059c29b1b662f3446d823b016625645c8862d0b75045e08b8b7a9723310c66788ee8b771a045b985bb1081218646185f310c22d825bbc9430ea515f62be8a5314892d4e15782b303722d4c5d84b678b4a26425abccdd031a2f325a9ccdd031a2f323a1c8090e852d06316862706e52c0e11785468f1b3fe458844a190662a8c52f878d094230ca54fcbcd04522a7a42cc31f0d0d0cbe18b832e8f130f1c41844a19012201c20084a10dd61e2442c8b90884724e4211491b92362f3a0fbcc51187a07da188c311189d2bce01e8b66956b18b447c457391ba0b622b7c94d01c909c6138856f0ae62a82469c8e111a52a3e6218c6a94e718cc7314a6b8c4e275a51bc08f1d3d28ce11f87d500722ca2516cc9912fd288e4a18cb88df31be40fc4083810618cc1e04a1f990608fa50ec62d063e100a3acc75904d21792508c2f9018235e2507c64b14e507265e681c900a20fc22bcc9c90af229124fec5970aaa27960108770937b031406f8a4092c3321c4c28b2303e90e1631f8384837b06f41af896093631364436852692db06342094921928625b213dc721114a09ec4904975979a087c5ff822092db200c583461d854218724b4ca0114061004179879292af27e40d3495592aa255c41b4967849a257e5e78e4f16ed1a3e167868e8a4b05e426e8524928b2f2c0a28c8e917306b469348b58a62000c05846dd979e2dd438886dc915f2a0c49c8c5a9123123c5134865863a159c2c7484d81522f32414cc6704751f8e732869d19891f3631f83cb13a11f1e1e58b5c8ec302845f546bb96e60dca34bcbcb0596123c01c83488c17123c3b840938116024c35d45558b2e225a296c62d0c4e2f5a05bcb37167e227a054c0a90ea22f2a054c55509ae172449980a909d2256445c80df016e14b43ae82e7109514b6010801901be1d743a887c1119e1dc205bcbcf0aaa02a430583cf0596135c2e4893309d225642d381bb1172037c45a88bb016e2ae42aa84d70c9a16140548caf169a172449984e912b222e4457852d079e22e445780df04b6111c3ae8a3506ee03245748b0b0232223402c85f30f9a26da296cd6117ca1f3c41440b78eba1d445178ab913f209646c68c81016e14b46008ae51cda32141918377109a096c04487b916c2321c34b87e3070d1b965f287cf10ca1b92173c4d70b9224cc173460b93da2f3c2aa80a909d225642d387c719be2f2c3ae8d8d09ae172449988b9117632245e9858504aa095c2fe876106ee39ac000860b1a411f1e05484e906de0db426b8bcf1172212c5e983dd05421f1a173c5850aba0ddc0edc04b023102a605489ed0cf61d445e5875d0aaa135c2e480df1266076c05489ed0cee155426b85850c9a25145e741db86ee0464025823f1566131461140a981521d445e5875d0ebe0ac414f855509ae169c2e488b9115e037c45a8c810b2e257c55c83cf13f2096474e884d004239b42b3831d0b0a1b0c31684190b1e) (ReplayFast.packedGroup 6 0x124c37a803f059606b444d88c3114a06d441a8cbb044a05f45fb836112a60c7c6aa8e9b0c5a0bfc048828b022201dc031480f928636cc3a88aa3093e2b2c60884c50f420f3c41a8dc717c624f4112880e914b385414e828f1cbe1bfc732876707ca286418346f590e22f340d9889b100e202470a829d051e397c37f8e4f11ee0c1c177833b1a3e067c6c780b305962f3466d88c3036a32ec5fb8361063e100437a830d00021fcc756823a8167250c059489b9c2a0a741478e5f0dfe3a4415a8d311c9e23da438c83f100621c440287ff080222ba43ec94314be100437548719d22385414e8d8f0d72067c15a8e331a62397c72788f6908f1d8c423484d9a620ad2423ca7d056920fe590882792862c1a407c0f518b917ae41582d8838725442f54035806a070c1ae8c488ffb067c39e43e5833e0be46c783e51af50f6e1ed881e8f6b397c72d82308bd71b8c2f5476b89d61b2a3b4c19105311d9e732869d17ad1d0e41287fd0f9e304a37fc00b1cbe1d8a37bc5b50401086e6c789cf04351ae600587631c9e3972349cbdb161d195e16a86dc8a9f2cf43a04511831a1bfa210cbcf0e222b4a203c6571b810f167978f370ead0d2601f834880e73fe43c08baf113601ca1c5ca5f0ea22482085cbcb094a042a1bccbcd03263a8a079c31d01e6101a10bc33903a9083e127892b047a10a41c588711d59081646d8e9483c305e40d58c671c0e2fa20ebcba102b21a4c10b41d59ff23ffc4a5865904ca376c1364009909a229c57c884d0c4e037c4a687bd167a2fbc6598bcd189a2c8c45383cb05ae075426c800883ab0acc3a88ab91ca62f2c04f896f0e32259c672894919861314025813a801312dc4b0884d19fa037c4a687bd167a2fbc6598bcd189a2c8c45888ab0eaa20fc5cb8c1f001202440eb87450ed21dac3b3820500063b141078ec503c207541c388a5179d083e0f0898303aa23fc1078242840b0b5c31383cb06f20c8c102437987962b3c31f8c5280131d74004420f914a2f3a102c0ad194507864928b3d040a078443e41d797961c641bb848f14ad0026676800112c2213406f894d0f7a32cc5e688b111560f2c5cb863f03ae182423e8973164e00220ebc84d167a037c4a68bef19fa3134591859719da307c25b86270f7a32cc5e688ab114e20fc0eb87c11226123c55c8a3917e6027c1e288270e85075e3a88bca801308ec25b8bcb14be33f4313894d189a2c7401687bd167a32cc5e68b230eaa0f2c41f80511a0a267435c86d30d8a002410781d70c4e0f2c4cb83791a2602b40be8bcf07821b5c44f86f71395075e0eb892516462cf42108963159e314a210c6d3130626d447f81cf0a21075e43f880f0fce029c0eb87b50a9d00263698925189a2c7459e883f001210844c18379137623fc68981cf02fa211c5e74ced909a037c4a68b3d17de31345918cfd183e12dc3de8cb3179a028409e8ce50ea22f2a672c71906ed1ed63da813c908f219c36b4421908e1084705497382f2063435e4961909a253462688a712e6394a413c3cb18ce2f3c4138b73081a100c3ef80911b2d229e59e894d171916762218af68833229c4b0407f8c5a01fc04085210b3a168c2b4841899bf26044bf83231585309e2478c2699bb012c0a04bb380ae0b7a04ac08b012a0f541258bb2908f0e1c210884699b329745224cd7979a17540c88caf00ae3a82662c75d0ff52b3e0c08429159d330e1e58dfa870b0f741c24ba59796032c684470d904a22fc5d245ad8cee16b21bac3750e192b1604d8e3b0279017602e8ac49963037c3a882b88ba3131c2e88290995f2f3402b85d5145900de11d80371c712b6e56d8adf137132b622b845316f532ae1ad86750b3d32a60158dd6993306c4011801f00361724731455986da06e20c4c1890ad215620c7c8e3031e08ea4cfc67b155d176e4cf85da992f12ec06e83d309052cd659a8b13161d04a625b813c823b1014205811d025132561e0823f065a10f2580cbcd00ae2c02648c8eb0b922c12647c8e31b09322666d823a990f29b42458ccc98e33a84153447784761ad4019847698c30c8c4be4c5b835a0b0a54ac3cf0886326a21dc3cf088e10ea43bc43b0dda029c326887694fb23dc6984a2b9c9e23da0c2cbcd035a06124e0c8c31a81146658c89070a31219632685ff16b5105e0b7816b10c90e8e02c83a3082d26fe2b3856906ee12dc08c8ab319c924a65418a7c8ab7297c2ad4631972e20ac4e3863091a713145418af486f30c8c1bc482796e233b23f1c29b160918964948a9481633b0c05845b9859a199c2dc86248ef313144678b5914ad1dde3bb87790e6a3cea3a1c8e5104d19b631f8c708ccb393c47b465385f2194a289c513179d146e19185208a2730dc332851b05f235e40cf8d8f0a26234c5e64513979a146c49d8d43105a067c6c782f91af61d0c6d98a5f100e144c20046658a360be46bd819f1b1e2f346a188c311c2067c6c7882d1c9a0b6228dca2b1a3e1f8a07dc0fb023110ce332866d17bd10864e089bf0866146c2104c559a0e16bc2aa4c518a1614545f4427186ee09c41968582989f051404d8142921b0e1c67f890c945b2f340c882a692cf008c00e8dfa8d3328b434c42eb9d22259c1754c3d9c3a34ba618c275184530ae4b382ee8fc72f3c727833b049a1f8a613c017103d02be02680af043d))) (q (q (ReplayFast.packedGroup 6 0x3dfc67d41739b8a028c3be40ff866a192c2608c7e81c3361c4af80a38e6a3cda04ac78d0d2100963ae876e801f0294152400d805600345d98bcc801b00342e78bcc801b00340128095056230bc33486710056003c07080a301fe062c5e640ff8fa22f2c4a18aca81472d3c35480a3079a28a411a8a1715cd03861e780e10d5203fc37e40e1879e03844c386fd01ff022c5e687d50a8d03860c58bcc801f2f34012800f004a00ac04a86710cd230bc158800d179e0ca45a7829f079e2ed407084e50d521f4405186fd17960efc04888c3082a0fec3698d3c81c3009419480950dfe131401582b1001a250c55f8bcb0fa205e40b9400f8eba2a0c357400d812a138c070800f001a00ac23b8bcc81c32f2c2344095805602541258249156600945e7882d049a32d44c380e30d6a07341558bcd0b9e01545e18085054e27042f183c104d2099c57383cf16ba2dbc07f80ef05b2237407040ff8eba2f2c2508bcb0da6297c2d840e380a60b7a04ac02b012a1d745d98bcc812b00ac04a8bb31799025604a808700560f3437e8091179e2f2c461802509420dfa04ac4e30056072c04a86b504762f342e780551786098416240e18242250c59a83a8812b13940c58bcc804b2f3c012880f17960d9c070867b078e32a407f85ad156606ec12285a71186255c0718485091a125c5e583c70966028c1ef809515a60fcc3698c9b08722a9c0fc83290c6e0902071c0e30b5a0d9c25980e100560f1c559867b01fe255c01281cd03762f342e780551c3e1d6416240e39d7a2f32012c36701c219ec1e38ca9096616b45598bcf12ae00941ef809507e6326c1948bcd0faa3a9a012c36701c219ec0dd80e3090600940f18486890700ac5e28bcc81c73af45e640e18cf6120c07088991799038633d836701c6038475e8bcc89070924125848301c6261a241c24b049219ec0dd8367057a261c5e685cf00aa2f0c130c1e30765091633d86490b96091207fcbcf101e2f2c2d683c709c619ec25983671566234456784e511ae120c24b848d0da22b4c35481cb039a2c0c3a3898d168602443d68bcd0b9e01545d6857501fe0a9c0428a170bca08fc606826101792b3e2d38acf17992c0e25980a500a61aca569c3df01221b3c51f8b9716c52b3e1b385cf16bd07360e68030957f1d1c52f8a449567192c3b48bcc8b5b09342d64a958ea2037c5598bca951b23ac5e68191009628e20efcdd910f1076e0a381da82071f540ef831d0206147a07fc329074a03fc64d42f985f2339c70a865294fb037415c431b8b220c6a51ccc71179928ce5e78c790d39289e55f8d96942f285c5e64a1d979a015c0424a19922a34ba50bc44708862c0a4c6c48f092e2632508c68109722d82505c9151a212186114822510c111361e389d688971f54225844d16f5272e31f83351a551a2e047868a9377194c688499f898a29ec33642dd80ae0b72117c22f043e0ecc0c3804b0781267653d89fb148124765e787111706162a40ac91d1029260e3688a5f12fd25ce26284b70d5d25be2e48de092c30f1c513883100de08fa423c9ed1215019e0338d4a833f067c6738e151b151d263a48846909b20ec45587630ece2132101c0210405231e4638bce90df21bc5e6495f9ea633a24a9cf5319dd1df67a9877c92a33d44677477796961dda4a4cb4b1e7922c65468776853b0a7472e400b853a002a063c0c71cb922ae0638e5e9077031c0054713942e1c4a38aca170e291c3e50b8e5a85f30be4387473d85f21cf20cfc19f0e1d1b9641d86e490ef326c43b48a7904a2c5a452c1ad1465005600a8ba4831f2df40c7489b801a323a439c679192d13c626b8b66825b04b427848718b4e303a21dc9f90875203e1b3899e8f6b27b467a46ff93f22a5237ac67b182d1ae61e38c268cfb2dd450e40838796020a328ceaf179517ae3a88aa282e306040b845db879a3a72288c9f90cf906ae0d58510874723ac1d145b999322f322d8c5db1795127624e85b8887f0ca45c843db82de10fa19dc8eb0ca10bbe53f8b5514990ad66c789cf0c350a2e55284c5127903e649c8a0a80c703e40318e911c2a0a7435c82b51c9e34c472e88f7183a38ca031cd9f00c503e6031828b067638cc70a829d1cbe1bfc2d883db00c60a2c19d8e3305de03e465a849f118220cc70a8bcd1026363c4e780c3199635ec5a68751154621cc2628b61127a03d450e45b18ece257c6d443a98eba20cc1d485b1024239c22d8cbe107cb294422f40f9979a071470a829d1c66397c37f867707ca09344098e15179a363c4e780c3058a332c6bd8751154603e4262893c87cb1d9c4af8da887b7018c068867b06b6190219dc833033e0be46c78d7b0e8a030c2d887a1154619ec1ad864085df385414e86ff0f6a0cec6d4428b80c6385414e8bcd051e1bfc44d828b1c2a0a741478e5f0dfe0bbc44d8809100e0a3c19d8d1f033e0be46c780771af50bbe6d48e4f11ed0a2e452828b1b520bbc054819f05f228446c78d7b118617ac3d08aa309260d6c33d83db19a90bbe68f833a85170a3c70a829d0f6a0f9468f4077880222ba031ce15053a018c6bd82f91c661bfc1458077100620fa145cd1f0f6a0c1c19d82ee80ef385414e80631af60be47198e5f0dfe3a4415a8d311c9e23da031c82b10e21bd45e681ad11362294165803f0186203c5e6887119b6) (ReplayFast.packedGroup 6 0x235628e8cba917f36345e546fb81961bea0e6c5c909d607323c9c1a50f25077e391888903bd1c065aa8700917b01fc464816b17cd001e45f88db110a001a0d1c1a5034622f2463c75f1339222e53d81a5100e2d544348c1886c320945b98aea83a307441b0482f918e08fa32ace6503221fd20e6c1b10399074e0e9897d05ca195417147f580b223ac51c40eb906603ac35880590ea21acc6d981a514be250c1e5863f080229343c6855315fd1f9e2008a4281d7209435880ea8aff13642bf47d1805604623d5c0fb0eaa1c1a17dc28505f51ea63d587a914211ec635980b2843b01640c9821c8e031c0411e479d8a2e28ca03fccfd1d9601fc14d469b92f21a6a04fc19b013d03ae3a886b31b660694075479782361c6a3c2c4c5150623f23b4c40116e62b52367c69d1b9d1ace41788071b650d9e1b386751d7d1ac603488328d3725dc245831f1cee1b3a30ac4811ff226b4797877b099e1dfc5d7869116222f1c7d08f8b1b0e36746858e4f1a21045608a85228b3f0a341fe459b927632e22bfc3d30c4e256a2a8c323063e1c9a27bc7510e690bbe52f894305dd13b658c8b0689cf250c1c544a198ca1552242ce4f1a210fc62cd83f08657243c195445d8a76317a22ccb7308b10ebe6ce83ae87d73c8c070432f8a96154415342759a2a145a098c62709f601841128904810b0f1c41884b70c660214098823e82af192c3b441558b6e055c0aa4233896e029435941cf89ce0cba0dbc1b303621ef20a9c4fb045219b20a8c9ed19e904e604d8153027103864a480e0826723b42ac86b0826325846f4411b9c9e344207acb37162a2c22078c4c5096e2d62075cb55074d01a64a1806901d60f2c1f440eb80d21d44075879d0f2d03ae0348cb500b2230c3a8806914b23a3438880f501e204c407581ad07d6046c3da413194b21d4474681ad149a278c13a802b1576046c59e8b8c823713ec31f84d908f503ee59e8b8c81e303ec078867500d229643a88e8d00b234040d684e10b4e046c47687be823715fc2cf40f180d223543a88a5901e21c4407a88c31a722914599823311b62b742768a7511162c4c30a8727140a1a7a07ac8c30d9203d207dc06914b21d4474681ad00b216ac07d8cdb1a0219d41ad84f7132103ee3a88d3913d903c60e781b7094103ae04d8af50d36054c716406980d20f3c1e38943159501a603487510e6901a603480f1091a121422e878b01d503c64a180eb00d229b43a880590aee156c4908a45098a1e743e8806914da03ac3ef875111860164522879d01e21e1407d84c51242089411481310236054409c87d5014e001443385c918d619340fc413180d229b4075875100b2291426289211852089411487e7026604c43d88c6b1906193429e86190aa91f9e262878a8fa30a6c511802b1576046408d87d5063a30a4112822918d61e2c2db853d0262148a07dc7510c9603ea3c5c2250452332463540fb9242291426287f481e303c407d465f9292197a3c2c1cf1b9513b64c48995148903ae02c81ad09f501a602c80eb036e1e14034878b0fbe18b4461862b0c52262c47089ab177e1f9c276478b835a13ea034ca5f0ea2230c034878b10621f523c5c1ad00b213ea3c2c75111861e1411287d08f0b06b402c84fa881333e4169811280d3111c034840886ff39f455240698122016451b806900de0dfc3c587848fa31f7c1148a5f00b212244c5862714d620c41bf87d50f16054c0348785827224e4746415181360544257813887f70c7c313840c81d71d4446180eb07f61f7c3e8840a87f701640d684fa81eb297c3a8805907f61e143c5814d01860462075ca5f0ea2016404883fb0f0a03ac07a878b02311f9e70c84c3095e2dea3e8ca5f063a1fbc4c586ce8f6319b44a68e8c8aa715342a98a388f1b2f340d687df09f51e1e05381368283256459e8b04813302640a281408efb29842478a4a8edf297c58c827e8eb3007400d8377018a33723a6ca5f0802305239ac9f9074d0ffe59183fe8dfb27cc5b88bdc8d8b27b45b246bd87a6122c6c943af9b0e0ebc4af462f8c7218bc5ef4389863e0e22354cf7f1f0d197e78c865f1046257c3c3464f8b4e1c6230ec5c90d85185e11d87dd0d7a084420945e5967a38aa2eec4c514f602942f045cb89b216122ddc75d091e2984666456d900e2c1a2b0c8c30e99151e3b38e5111ed14de0158ba68943230c2ee44978cf229f2241c585047d11de2d3871914d510865e587b10e161b1220ac62700022f3433b838509d20dbc150406580ca1efa1f9c4b71acd0f7e48b82cb12250efe3df84e882ef2f3c4198420813f16ec5e5407f82ee138403f8bcd0cee00041e986271402027c2d386cb0a460dbc29b82d887531f9c5788ae2874f297c07c4379811a1efa1b0c1b71301060647082b882ef249430b416f8e5e36fc38f407f972e05bc0c0840100fe18b45e7882b16c901fe5e685c909d605bc0bb81811c960c8c20089250cee000416b893f06c2002456a8a91171e0f2c17081c5159a193c5e58ac30f9a1314572808d010601fc592823b00a235b21b0c3230cee020c12a81c50b9213ac33b8e9700a20a9c29d852285bf127c33e42d98c4e1872162c3cd18e90aae2ea8a1c854b2cec2b642698c92210a130c5c90ac109162ea805709760e9a120c23b06c22fc20fcc37910f507362d58caa8397)) (q (ReplayFast.packedGroup 6 0x2140038cf5179625340d980590012181c3e680bb0fde13ea042c085129a23c2042c05901ce021409880dd096e06b423c86730cd619e455d84fb08961f54196861e826320cc03488c303461ec2073c1ad10662f2c09880e7078e04dc25b8c83029504ee38c8b230b02175c49940e7835a039a09bc31d13a22ad44b340e7929a3ea409884d31ed6363c3fe8e01033e22ac5e589cf1af61c3c118830310761d8c48a8059204e3dfc07384c5119e26f470a861b0d9e0c1c09b894d098a22ec520413790e2333c5828719145a26647328f450d3a04dc3e690511982185209bc14b00321dc2073c94d1f5204c42698f6b0902363c3fe8e01033e22ac5e589cf1af61c3c1188303010a20ec3b1891500b2409c7bf8d4d1cca1a747378dcf060e04ec59780df1b2a067405d8777129205cc070877f1f163e845e3878f01ce04da09dc0590262363c3fe8e01033e22ac5e589cf1af61c3c118883b0ec635347328e6f0d3a373c1838fa909a63dac2408915204e3dfc70a87171a161ddc267877f02761a342b387cd20a233047fc8baf0d222c445e38fa11f16361c1f58d9d1e3210fc797413b979604fc3ea84fa826f4144660809481cf182430385f703562c9418b87cd0fde039a098cbcb026212dc02c80c5027e074c4198b7511f235942c2814a826304c4262890a826306b45e58059026204fc692413190662dd447c8d650b0a052a042c007010a12dc09883c7190620cc0d6805901ba04ec27d8061044a1f5463581df0c8e18d475d4131906606b45ba8d6511f21614003808510662dd447c80dd096e0f1c56287d500b213ea042c8c3106601a40d187b0800f001c5e580c5096e04c405583dd139a25640428803028104c60d68bcb00b2001c06284b7027e20cc0988bcb000e04da098c3c7091e06940a5408580b205442478833172e30043c480c5026204640428ce511d61ba20efc3c70349074e062883316ea359447c81d31ad6228c4df41d3896e34020d2c443126e1e220a6c7d517960314249803f0b6a2b0438c8ce5105d052e3ea805909f504de02c80c5096e04fc4198b7511f235942c287d509f504c60d9871c81f313642e580f8800f06b454e8007100620fa003c0070e3a04dc5e5883300b2030c3e884fb03b60514112823f063a052c02c8065204e3ea46c78bcb139e04c48288e151af61cf410d8cf311563804387823110761d8c48a861b0d9e0c1c09b8f6b09f6089406181db0fa2051411f832d063a1e342db834d09022534805800710663fe41e483cd10e21fcc6678525020628b45a38e4f1cca0dc4096869d1e321ddc791865b099e197a0a5c967129e274209bc13110662dd47084007826202ac5e58369100e069402c894d018622ec3e88d8d03b613ec35789730fce02ec0a5814d028a074c116820d026e29742db832d000e077c3c584250b05077e20e8841085d04c60328bcb00b21f440a2813081cf100c07380e9106901960d6806483a3245c36141cd9b0e1a320e5c4d7122e357a032c1cb00ca3a6475b864d00b22f2c66085bb079e27440e98d8c839701940e58e99179601646608619079e193415789d109f6235c08c41cb9b1a2f2a0e0cb971d6d06763cb8f2480cf3444033416783962ea207ecf6b09a6327207cc93306ee1f42067c267147103061e5849f007e16d41fd8dc71919019603288bc817322ac3328c2a80cf1c6c38f406580ca1b8406088bf035a01643ca80670b9234ea033cbcb0b7620b447082cb12862c640678a390c66064c4408889110e219c44a800500821a2c7314065928603e403280a909d9019607c88bf052e250c64881671796016451c8187031a03f41e9848f01a232043b8819d036213ac27d806703d202e403286ca833b03e458c85f480cf2f2c247806703821efc18740fd81f222fc06089431922016451c8191105a064c5de8187163203f453d88c714822e140ce86df039a06c450a8a1303f2077c4438894839b2c642fa40fd97961f341bb80c3023103e6060894316320694401880701f21d7c605890703a20b9437382ed05c625f44c08a2f131e205207cc1b3100e06944a18167117e20b45e58059039a29ec4458b550efa0f4c06280f910d208f412783d7012203f41658bca81fb19fc01987dd01f9073645f87cd0366201c0d2824081732f2c52b814b029208ac11281e91c9202e41f381cc81fb0a840e9832717ea03f42f7858284832f2c02c81d30d09073631780fd0b05030606081cd0626030445f805903660902189c5f51631090666d8bcb093e095c12a82a103a61f7451283130481030645f8bcb129a127c01f80590182091c0d28c91052e28e4033818d0fba0df42fa8b188183030405488bf129a334406f882d0c7e0f2c45d85f5164611645e5849f13a2392445c40c1979622fc1b180c10b5613ac365835905410d8e45f894d105a0d8c5e583cb0c7e127c40381b30f2606cc1e5863f129a2f2c24f8059118e27440e947938f2629ec5c2479380b227440e94363960a269c3fa8a4103262ef420041d3855e392427d41678f262c6452a894312220d8c4c2819d03a6059c4cc880719e1074e4a18b19122229544c2899912862c641b1819d122229543f881d28f271e4c5e58ac70f262f2c66d83571b611e4e5e58793018216ac27586cb06b236c23c9cb19129a37343c9856d134e30c246bc22506ed) (ReplayFast.packedGroup 6 0x4ec5918d61156e2a6c050881a805300a440980e909a63dfc01480cb0d1a3dac7978f191af61cf470082f911561d9c34e8e65122a38543298d151cde373c4a08d871f163e8441d876d0eea1dec267877f17960b2c0d690270902371c0a0813120a205345e580e9005206b41658dc7028204c449d883316e62c642cd856d10122bea0a6cff9060a1a44588833f0a1a34a479b8f231a16393c688414b979606b41658dc7093e00fc71f85b50dee20d45ff8c851ac20cb4314862b0c8e2b841dc8b7a828324ec42088331c9a2a746e9819d0bea04ec10a814a81972f2c16581ad018620cc2da80cb02820f3c54e41319b8e123c1e38a6b09b21c64098893281972f2c01f83150b6a0f1c0fa8179019609040a040e98052331201ac3dd07c21a52014c7c9035a00d42698f7f1e5e1a747328d7b0e7a20ec3b68bcb0436363c50c88ab0ece00a478c87750d1a1dec7b584cf0efe273c700870f1cde373c4a08d871f163e8407484b7018a0f1c3e081db01ea3fe41828bcb018a12dc3e08d8f139e35ec39e821b143238043878e6f204e3dfc24089bf01ce41443488b11067e14346948f371e46342c727871481eb20cc5b98d3b188618ec64a40e9806a134c7bf8f2f0d3a39946bd873d10761db45e5821b1b1e2864455876700523c643ba868d0ef63dac267877f139e38043878e6f1b9e25046c38f8b1f423ea45e383412016409c24087990186076c0608ff91622404480f865904ca09b425e8343126a3ffc5d4850d1a523cdc7918d0b1c9e1c52060c83316e634ec2cd863b100e202445d8afb080225cc3364035835a1f245e58035018a12dc3e0893b0181039e16584b707ba18fc26c867908f6228c47a8db081830b2c5ba883314aa27b447c8d650b0a35843ea8719126620d459182bb0646347201acb75179624ec4198c11108e34944f684c511f223c43e08d65117604ec6b04029979600a406284b70f8203044df8035063e2f2c16585b50a4a077a070cf251e6e1d5a060cbcb018a20cc5b983c7188606b416589d101c1022618a8bcb01ce0074025814d0c5a03a2014c1ad1cca1a747d48bcb005202247fc8d7b0e7a086c50c88ab0ece393c72c8e6f1b9e03043e440739a161ddc6ce81cd099e01ca060cbcb09a63dac7bf8e01122a0b2c06090511c2a0192044cbcb018620cc5b98c430596251407089d10f9a0f3c6604029835a25344f6862310662dd447c8bcb018635942c28029100603d440188c110662dd44f688f91aca16145e580c303b61b141f485f9199e10bc07c89330e1a014411f80890dca24bc57c817d0002004c11d4203859600fc37b4029979633ac165803f0b6a05ec5ff88cf1a45001e0038029106601a461988c3100e068c3a641ff878e12dc63541d3863e16d41e38745118620cc101811716a61f944c58e8309121a1c11f862d0c5217c417f8e3d02fa12d425381fe8053074c7478bcb00520abc24783c703a6001c3718b3d170e24ec5c68917036f24ec0db871910661cb42ce88a4855f074c0a8422d807e1be2109c7ef1069074e0e98803164224ec58341df9796123c18a834883a700a40e98833045a2f2c01481d3091e0f1c02c8833100e06cc404893b0426077a116c1ad17960b2c116424197960c5401f834b1ad508b624783c7122e371c2db85f516461c6448989d711220cb42f8808d1be6160c019850103e9077e39681de84270b2c5e541df9b8e245c2ce89d70faa05ec0ef88a8834b16d438c8913197614042c240e9979616d438c831f062a123c1e384030b3a275c75681a50f8603a40bc8d5c83f30cb42b3855683bf386c4e941d3800e1d743fd41a5862a2f2c249803f0b6a32f40658bfe805300a40038812833b20cc2b9416594ee0f92014cbcb1066001c0148a0114060a6c165875d035a371c2af88c50e1a21c438c88ad104e084c0a5c9ed079e374c2dd8a5113ae10bc60041419796371c38c83c1007e127c65d8a4917fe275c0b28c43065a14042c14029953a001e01480071402280c14d871c826f0c54644413191d62e1a075c5f118d5039e66d85b518b21c64046889081c332047318d3a805300a441980071402280c14d808517960164062811913da0b2c640848f079e28f425b87e30fea061c4b0862d151d00a641980071402280c14d80850052001c4a68a011406224a042c0691b6500a634e802880cb363c3fe819f11560c0c68a823110761d8c1838e6f09022f2c4e78d7b204e1c5c6858777099e1dfc5d7869116222f1c7d08f8b01c23c94727865a80533ea400389ed129a2804501829b00ca414465c8d8f0ffa38040cf88ab122a0c0c68a82311796273c6bd8f6b0fc62c1c70a82b50d9e19546c787fd1c02067c45589151a2a08c441d8763060e38542408ff909a6409c7bf87171a161ddc267877f175e1a445888bc71f423e2c1f580291e8a1852032c0651796001c5008a030536253402c86050f9a2c1c5918085000e2804501829b129a32e2042c59706ee1f42032cbcb00ca41440618bcb00b202140a2811880cb1a7400389ed09a63dac4a68a0314023ea47bf80651b1e1ff4700819f115624541818d1504622f2c6bd883b0ec60a6c02c90270fc6333c4cc8e151e8a0ad436783070c2a39940d68a2c810b18fc2e581ad0295001e04280e701d6001c33c80aa81d702ac07540e7810a1c7409880850156))))) (q (q (q (ReplayFast.packedGroup 6 0x3c640608f2f09a63dfc7b58d8f0ffa20ec700819f11561d8c48a83031a2a08c43ba877b099e1dfc5e58d7b1c2a0ad436789411b0e3e2c7d08fa9178e0d040d98029012a030c0528bcb1d02192c0c88ce310b604a438c863b026206a204ac4d9012904c62d985d30bcd04a65e58377021a04f460187788113022401480071796030c2da831f129a2f2c24f864b032220cc0ed89450b6e04a426c85fb1982333c63481f9021904a64a68bcb0322338c04c8413021a084409d408981822f2c01480a50c9620cc0d98129078e1ae425b80c51ba228c45f186f11d0210ac0a48089088a17042198cc08253134c7bf80c11ed6363c700819f060624543fe88ab1a2a08c472785170d9e2f2c0318d7b139e38540968777099e1dfc7978d9d039a3e2c7d08fa9178e0d040d9849f0b6a1c64061810d0f9a0252086cbcb03b61dc2060c9ed005235944a680c081f71f541138b7b10da27bc2cf40c1835a00ac325819110b6338c0528bcb018204a44df83f319ca104c0d485b30ba63a92060c2cb035a00ac60888471176131409d8d228133076c67180a50c960264469823f031224cc19b816c805300a44a688f080cb13744b640298052019441983c7035a12cc2ea8057190603042a18a1d09f6054c32386350be20fa4086406580ca00a4003883301f6238461986b3101202ca07dc833035a0cd42ea805709822534454802b0c662aec3c6815307b61ec456588b3079e21c458588570a7a3aa2060c5d513a20302032c06502a22f2c0148833172e334c600859d0056250c16581ad00ae130462787d512260ecc0bd88eb1c362c32060c4c11906150a039cc01059606b46e38905123230142ce406580520cd42ea883300ae130403283c700e6238407d4073979600a401580570982313c03283c71a020c2c16585d5137e206c2098933031a246447283110475019601484c100ae0cd42ea883300ca238454e83cf01f5019670082771af60be445587670d3a39945e589cf1b1e1c3c7378dcf0052015c260802b027e01cc7b58fa9035a175448a8e150a861f348288bcb059600ac64084d31efe01940608ff881f728e43c6819310ed01ce039802881d70f3c3e340e9837208ea039c9ed129a34e4485875f134626a43f087e2805300a459e8073129a2fba039c02900e6032c055407380522e5c4198c011bde03a41e581ad129a01cc06580f109b2320c2c885550096054a074c02901d62f2c16581ad02a22e5c41980e881d7032c05540e9879600246f78c010e32371c4eb848f129a129407d87550fcd032e38e8417100e1002039c8c9082e1da2014c0290f9100d60258061023100a6014800710660f6c01a88e11866201c3a64035806a134c7bf8f6b1e5e01cc346869d1cca380413b883b0eda3c6414788ab0ece1dd43bd84cf0efe385448a8029204e363c6c58d151cde373c4a08d871f163e8406583c7096e03ac01480cb01d219e414b808281d741440d680eb1ff21204182869116220cfc2868d291e6e3c8c6858e4f1a2103ae6418d3b0c6603d2074c02901960f1c25b8c830f9a1f5431f81ad0a861a0c27d88eb1a7618340258b8718a503460b783388197001c1ed893b1082071c4198acb0f6217ac059883d035a0f3c46d84c514ea201c6418681085e288c6678b61183e150a039c035005220cc03988e118661d140d68c87100e202472680cb01a20b1c166829f078e20cc25b8c8308022bec425862d13a2228418f840d01ce150a068c833005201cc4708c33006a1d1464380d11c99039e2e0811281a30f1c41981ad0b6a074c48b822d0be20692065c02900e620cc4708c3301ce3932039c035106601cc1e384b719062534073814101ba12dc1e381ad0b6a0c7c0658297035604dc0508b310ec21bc41fc814c80e7380413b8d8f033e22ac3b3803509a63dac34e8e6510761db448a80291e5e409c7bf8fa91c2a362c68a8e6f1b9e0c1c0689051026203a414f8e4f1a2201ca074c0d120a2380413b8d8f033e22ac3b3869d1cca20ec3b689151c2a362c68a8e6f1b9e0c1c7d481ad006a134c7b580291e5e409c7bf84810b6a010c3f280eb129a1d444198b731982186462183cf1402280c5c58b9318d60a6c74685f50e1a03a2075cff91c9e344468580ea829b31a43444141835a20cc5b98cc11886280450189d1053632442a140e7878e12dc64180dd19b606b431f8679093a1f3407386411142150c3ea82c7052e0d5c61285c109f634dc69a804b014214bc0ff823b02ea185a098c94d0ea215c44288cc10c3228045018b8b17260a6c2fa870d0afa29a2075c7771b3a07342678d3281d3294c53440d1929a00a401a8751035a034414f82970105034631385b509b20c7c55e83cb022e2d4c206899f0a51032e18f85b5096e0f1c08b8b530fca03ac34340958902409c8288cc1012900d60148ce110662dd43628b9300521adc01a8c430e22230c25b80cb01a2071c49d8a67108203740d68ac51b361b7434f889f10ba1ecc5918bbf000a354c3ea86d3144d034635b84b710662dd401a8c4301ba2b140d68cdb10662dd46218bf70b6a0c543e180d1053e27b465a8d6505b1039e0d680dd19b612dc33c8d8306ae3102068c4b70fca07f411f847b065a345c40d40cb80521adc5ba8035000e034449d83db059606b425b87c110662dd46218bf7137e039c38388070ada) (q (ReplayFast.packedGroup 6 0xf2c0c48a6a84a72e5c10a8001129a071412082cb1b8e193c05480e5106600ac11c813100e509461288001038a090432780e50596371c054883304a62a0c0c488b70396275c3268c0084a7094400081c50b4e250c15881ab04820b2c6e3864f015220cc01585db04a6000412081c5042a250c1658dc70471094e09888a505ce155418e832d0c9a202c1e7859917a10946000821504a219dc12080a901ca250c0868121906603bc6e48121033a2cd45b78a1084a32e5c0008677038a090432782cb1b8e02a42d388330056094410a80011cd20f3c52f824101ca19dc0e282cb0c9e02a401589391d1a348c2ce862d1b91094649c8ea902631f0409886508483085400081c5179617244a686330473000405485a71066297c7348e8d079e320c62985550c9a3002119c5df0437028416e421583f60002108c36f18b107f6150808283f719ec274836f0ab217241e385a7038a12dc64186330c7a0bd462c40e581ca32d20bbc5a5125903960728177000219dc6c641f78f8239ac257886d00c903960bb8001129a27b401582970c0607dc1f780e51412308c00484c5152a0b9a0fbc0010cee13a20bbc0010cee25340e28bcb11861d443888b390c4e0e145e58751052e05dc0be85a703ed017611f87d500b9077e05282e71d0224f4223808f083e122425188d883b30f1c00b89cc83a70cb437f41cf967a03bc5bf41b78362193c24783c707bd069626b864b065a159c13041999066250c14d8165166a28420c4ca61091e108a099c13303fd060e16f869482eb3c64797868d1b1105465e3850d02a105be4f88a0a82db3c8c5dd4153938610620a8cba9047105362618290829316a41f34133809604cc01a413b8c9a3aa209bc3cf058a1fcc2728e4282632984746412b8f2e1c7a094c2cb0796189c2ce8918821b29dc5288a44813f2f2c3a28199013d03d67bf80f481f7141427e8ece81eb1eec0518f8a81b73dfc269877e81472544051895281af008400f801917960314305405d80ba20d2060cb870e3102ce0958289051a356a044c4f3030501f605284b7123d016e02885528053012c27d40159e5e36740e640078616073c12882530df50006014864b000e00541598001035a00a4430819112e90056000802900562eca003c00102ae00a2000c0151d1e06b44a6808900b6230c00a8b3d000e20cc6268b8d01820004255874510822c743d485610b7e24944da89651c1900060148833002a2cf45c68755000e016c4618089189a029405984b7078e0004392807d1c6217844b2896b047e097c0ec838701be108409e40019bde08a473a8beb056e07ec06f80d701b605e42b0823b000216fa060c0150f7a03047268029019719e42bf40c18052016c00a86450eaa2cf45c68c4d0112230c00380a500fa029400480b312ca25ac0ec84b71b321b0412f82b7078102264a68015189a2c8c3aa8b3d171a016c014800710661c640608089091e0f1c48b80cb0c5a1e2445240cb90660f1c591871916d61d346e840c18052016c00a87ab108a1ada04ace871bed016e49d80151066001c0148b3d1796016c04483c70eaa2e3424789171bde06da044cb3d0e3a253420b80cb172a201c39280a500fa258c4b28e53148501f61c889b5098a351202dcbcb00b624ec00a8029108a1eaa02dc015196a27b40048d38802b1f2449d8089002a11b4014864b00b6006400f81fe80b700a40d6864b0322025447586a50112005400383db100e1d3200ac089179603d41e3848f002a331448b401592762f2c00a82cb0052016c0d680c080b7192c0c881f911d61a9200acbcb01ea0f1c0148007100e20240d98015013a111c62b86f1066e12d4253833b011e111c010801f0032123c1e3864b032220cc48b89f50e0e1fcc6b2849500fa103c42d80fb18a1005601481910c9606cc07a893b000e02544758b870322192c04a85c10ba623ac5e58719002a0074196812915c100565e58719091e1f5411f891309f62fa401c8061008e0b4c168840902f2005402d810d047504a638189c51365043640d88a280b716dc0b1886d00b62d5a07acbcb12760224014856f1c9a2a742dd82cb079e245c07a864b032207e466740f5835a030609d89128133206c477409583f2395a044c7c901120f1c01480a5096e1bc43ef864b17fa064404a8233009624ec65c8099035a087a04cc8eb0a7e0ffc6294095878e029425b86f10fbe192c5fe8191036613ec10f804b0ba6170429f852f03fe05ec0d48283022618ac2d985271a7502260448029014a192c0d68095079e280450189d105361d444a6837f088e333c2a140958112253456540899796030c0448a0114060a6c014864b079e27445e58007012a136c26e808710dd02564a6864b13a22f2c0c8885b013204c45e581db014a08fc55b810d01920a1414684c313b902265e580290c9624ec07a8089078e37440d6813a8113022449d80f519723fe42698f7f01823dac7978d8f0ffa20ec700819f11561d8c48a83031a2a08c478c87750d1a1dec267877f1af62f2c01480071f522ebc0948d8f0ffa067c4558d1504623cbc04a8bc71c2a3e8415a8f8b0d9e3622094c0c3179602946718099025204c609d8211126503d65e58029014a192c0d98131078e12dc3ac80c517fa37445f186f10c7603d422285d30b8214fc2cb85b31add04c6044893b0d1a) (ReplayFast.packedGroup 6 0x1dec34642618f322f1c1048ca704a709b4122d01f048909463cc8ca70412407c18082458cb2080a120cf9d064108f6266879e84731334809423796221e7a119cb112025085641d876c8017002c3b6420d90761d8a104d0510f5d0816828873a8407414439c41fd9482083452141fb81220bc20f4c5c31799053e0a78930820707a408140e592ea03920fbc2370409052e3a382ee824b189411e40b3824a02ca03ec5c502950046008807c83bf06b410141d9905611620e8c2ab1799073e1a88244804f2dcc01340958cd202520a4c663029106f60de871283830ebc00a41bd85f21c3a0dbc2cb1231068e40d8b4107aa3ab20bbc4d70b9205da0cec15f05f5066649d8b3d1609062e0a3804b0231062680f86591ffe099449a88fa82e3175419540fb863a03ea08ac11515ed05b60628145011e04f40368a1a80ff2a2c4068825174601fa0a0c5b5071104de78c816c82670e4453989b88263064c4a341298c721742086c00106c103be52f890c81cb087c11088eb1ca9034e02582208193092426e818a810b09540d5400f91860f6c35881a2800b2e840ac89048003000426b8004801b01440de4005819200044a685c9126600145b98825001a00ac0e280a90596310c075858501a600ac0008085001e33142f481b681a7150c0348130819300340028001141a073a03fc8e104f5003603f800516e620940068bcb18861614075802b010b1d4400085c9038a297c2f58577098a0d14562854280ff00145b98ad5140601fc0e0400d800219ec274800516e600041b6836f0cf607f41e38959179611bc00640178c6607fa007c1c502650036412802b198228046218345158a0502002c00501520002002c00d001e01a400b80010b9200140c8864b038a02ba034ca8314b6062445b8916802f1b6c0078001000a00345418a5b031222dc48b85ad010a253425588330056071432785a7114a20c431487f31406280403487c50b4e02540e281d9002e12d4253831116f636ac471406999b201a2042c0850002172400281910c9619ec007800d1506071452d86af08460f3c5308917015d021600780010cee0034255867b150624e43578cd912522804034ccb501de06740cc405d93da2e22007c001000a003c5e5800d1506132400b84e8801f2f2c0008469001b000400280c9014a00ac0078e8103b60174034800f00ba0034002894d010a1b6a034c09500d103262e68268812b168c31584a30d1d021600085ad106632d40e28087014a00ac74081db0c9e169c3e282cb06d20f0412481311232021473683cf0c520254766822716f616f44214095965200cc11d83250c9610da006c005001e017435c802b03b6000435b800d1072338c2e4864b03221574134885b028a077a02ec05d001e0004002802b03b6029474086710cd21b6c034405d801e0004002802b03b6029474086710cd201a402e85ad106632d4158829f010e071432785a7031624e40988919063a02141e784630c522dec5948033047616641884085863a1fcc4b9859d1a0a04da034cce30c9606442ae885b011e111c46c405d800219ec02e808500d21d0a02ec001000a230c158829f0cf6003c419802b038a193c2d3818b1cd20f3c145805d19ca291c593408585c2297a007cbcb000a0004007800d1795003e70b85c91266169c0158c63001e1314264400f8c9634140078c53079a063a006c001000a06940c8864b10660294006802b0b4e165c631894d167a39a41e78a0314020a6c0428095088e0f0405ac04b12dd01a65018ca500d101764ac818b014a297c5528e8d168a34141e08c9b016a08ec44d80930122017418e80d30b1d001600081290b920434072883300560714002875d0ea22f2c0ed8171000a1d743a88bcb10660434000802b01ca04a40ed81d1079e2ae4064819317c903262e484130c3a142c2848e2501910746015894d0b46172449981db07821fcc425884305ce09c43e0808f01362edc467848908060b14285806482e307dc1e78ab9147628d451787cf02e2322c0c98b0103a20a9c30e849f00b2096c1c38b21041226da0fbc02b0b9224cc5e581db078207ec3f9884b052e0b241678c85108609c471185db03ed07ee5e5894d0fe632143e088cf0ca100d60ed85c909c6130416e8121029602841194005821a204c08688c1106604a400085c91266039401581c5006a07ec10a8239129a09041e7800514c23a343e08c6b190a17c2120c6af12e6267c3e08c850c5a2d7211cc5a7000100165008a03103a0f3c1e089170912275c11f80910c5a001448d8bbf050e1002119c5a10b46172436182e7031a18d45508e6a842b172433d83c7091e26fc448881f00ca0de20fdc001038a00ac01a894d03f62f2c11c4151815a275a0a5c6470d4d01a63a8883314062804200885300d2200436341298db60436000824101ca071408682cb1b8e193c05488330252062454188b70396275c3268c008253094400081c5021a12042e4900b042a253412082cb1b8e193c7d48e650d3a380413b883b0eda02a42d3891501ca134c7b5802b1ff23dfc6c789cf0472067c6bd814b060604c44558a2b0e1e3c6409486c30eea39bc828818d1c9e373c1198d1102ea22c46858f8b099e3c8c3c18fa117762ebc0a841218982015c627410d842a00044a681c504820b2c6e3864f01520394129810d0242))) (q (q (ReplayFast.packedGroup 6 0x992057c1251056256413285990276393c7fc8fa900c63dac813900b000e06b448a8e9103322fbc7bf8e1511d6134c14e87671a6209a4267877f175e1e64104826d0406196480f8ca7178e227400a8d951cb230f439e87fd1af6363c46887470c662e741e780ae821338040da883519f209dc727822b018e1d9c6988269099e042424f867308ea2894046811d022104267d482611ff204247bf84d30efe2ebc3cc820904da080c32c901f194e2f1c44e80151b2a0a3c72c416d9c0209dc06387671a623dac81381991efe0a3c269877f1cb22ebc0b6410985b62db45cc89f901be2ac4084880b1b6902be24f8253015d099600389e884c316d416581ad16e62354075822c84a3402c7fc848104a1094e0478447081509165ba882b172e1b120b1c71f0f321cbc104824104da352412241519c9e031a09dce0f100a2dcc70787ff15f5032e179881080bf2874083403b824a0f3c24f831f1d1e0d4c2d2805f075a00ea02fc82b172e18646008150806b0bcc590894d1056175419a83ab112620442718095135a266c4c180350a5609643e783d909f2301c0c9864708261b0c0b1856300be1f2c25684410936032a01ac125105617544998107018600742c280350275041e0618377185902be75a8c5c80db030c092894d1402280c44982f3199e24cc41580af0b4a20ac3268c431d5201b408340af8b0a02bc11f424f9ffe407c49a82050cc2080c13640af9402280c179894d199e076c057807f03260f64200420f8cf6354458388050ffe27d20fec82b0d3a399478c8e591b2a3c8c1f587811a221c6c6bb8f731ae62f1c1a08799041209b41018659203e329c6a48ff917561aec35441fb8f3a04da0fbcdbb026d05ae31889c7167a05ac402869283332e640cc41e18ffe25a20dbc32d15c106ce7b98f8717563ffc11c894b0cb2080c13241b191d602ba0d3c3c7122d05b66ca8799002a05b20ccc9f916c5060e0468182831727e40d3400f8efe003a0bfcda1060a09420b6c209113a09b45e382868297080c13641498a0e13fc0fa414783be3582092c00710d504663d18d7c821b1fdc077410b812211fa06bc8e7150a0a92065c3b709a903168138658817f1d1c55140bb91be239c5f040ab8d6a2152053ccad106901fe3ad8a9280db14d4026404b9b8a1a32012c0251a3100b626188a0804b114c22b8bde8047260c34f8386801f2ebc13040078002001c5dc40098b6a0c6a003c0230002003c26c802300960004012802d0eba001c0d88943001e0d9c1e580091242006453084768013001c02581b1004a04343278627079601fc6fa823e800f00b4000800700462f244fd89f705360662003c0010046003c0128007001100b60048c930049003e41985e28013043441280090046000456c800f17da1d744a185e3079601fc165806d011e051406b802c80db00240d68023000220940128ba30e56064c3ea8974805b2484015810a801f0004007814a801300b40258025021a169c4a1826b0046209400089f90fe602ac00483671d8205240bf812501760e2c1b28019028e02fc592806d02f2183c277402d80460434412800113f21fcc012894301562754004802d16de2da426080a707a6031403f816d0fa903160118025035a00044fc80ab0012130441289d516d22dbc4a1802d00ae2e8c06280cb14be1e1c5268119110a0e02053c001148207f41c081f7014e00ac61c417f8c4e008403f81e1068d01b604785a70362015c6328489062e01b422d84551bbe05e45f48b7b098e2bd2092c1b10c9e0b2c489411990f2064c4ba41158baa22a2065c10d07a6009425d816d0096189c03f87d5022a012c4a1871916462c1c000880710122d5408680251286189c01180cb024a0c8c2b48522822b0b2c48940cb80961c642d7817b07a61254062830b091e189c02b8001104a093c1eb872903f618041d98a1b14ae101411d85d91542142c0bf86a080ff0c7408a4025804600044a68119106600942f180cb004600044a68b3d00fd04660118001129a29ec2f28059021a27e44198def137a178c2cb8c1f06ee0462011c001004613644fc8a2082e332b457b4147803e2792011c04b021a05c401185a70ee606cc00c801d1149008e0008023028e13da011c18b000204344198a7b13f22a5c4a689bd004623ac5a0810d000227e453d894d137a2a5c4fe8b86836700044fc8a7b021a06cc54b88330316169c4fe862d16b906ce4a689bc828f051c4fc8a7b129a26f41658c468317000427b402393f229ec4a6818b004627e40d987f310e227f2011c52d0045062e00f802101ae2402011c8970046398a0b8c04b021a307c0b88019003606da0b8c00113f229ec4a689bd021a189c54b817109ee27f459189d282e327e453d894d137a307c54b89330ee213da025c8130db6012c01581210056076c15180010096015c26b828d02e1041e2d28704809700044198b99009630d2054c20904a5012e15180a9054619dc00089f90a5a29ec49c89bd152e071416d83d3082a012c49581070e86062c107870114d6207c3df825f02fe0e1c099404b8546000449c82db07a627e453d8a970b92012a132c26504d90a36260843115e90a2e698817481f3245461e404b89b224cc31f8a6b009603e2144c23303a90a1e653824484c32274130426584ca0a16240823684673ffc11942699e5e) (ReplayFast.packedGroup 6 0x18e09f806b099627643db40418016123c0d383d10616175416581ad00c6002c2e38041155e0f44185848f0baa20ac0d6883f100a1ffc39684010f12219402f8299115e06340c386970899018e6e385b700ca08ec04688910c750106003847d13d1002e02087b500160104031893b0d1a3c640928b971e5e20ac34e8e65000e0b2c0d689151d223dac5b0861916c630143168ff91bde062c7368f7f09a602547008dc70e3209dc11f89d70782085412d8a61091e2b941848fa9021e1dec45584cf0ece1dfc6988baf02ea22745e38101024a01040d682cb172e02546e3882b180a2d843168def0e32275c2478e011c2a0a1a080cd151b2a04dc7b98f8717563ffc11c894b02020c8c80c84d10a2a054a080c0af0e7e0ce4095872e815f08dc4ff4095964205aa031c7b5007e04945cb882b093e2d84602862d15122aa41fa8def03be050474d88b9164205aa020c125105601041f44029845200a200bc1ad0c76005a020c1251ed61a7473280411c0209dc10a900b1e5e001c74884810d1a134c0578f1906121dec26780631f52051c0318fa91ed6002c3468f2f0d3a39940208e0104ee08540038e91015e3c64184877b099e06e426981ad059612044a68125201620ac48a8b7303b22c6462180eb1efe274c3bf8e15051e0a3445590270ece193c0e58d31036605d46ca889d026e2f1c7b983411f0e1e645d58d49203e081413682030cc224d480083390e5e1c7c38d8095020235ec3298484812b058427c8094828f3fe40a381250331051e7bf877f175e1e6408788ab0ece34c40ba889d178e329c80f820504da080c33089351ffe2eac7c38f73026e36547278e58821f067c60d82f880c701044a6800b00c63fe40b69027015e1204805810f024a0662087cf7f09a63dac3468f2f0d3a39947008277042a001c7488f1906121dec267877f024a0a3c0a887671a6205d444e83050f32082413682030cb2407c6538da11f0e3dcc09b8d951c9e3962031c48f035a0b2c6e3806304a502be0058041007e127c0a081b5015e206416240af859606b401f8835022e33ac24f81df1b8e084c4eb89171d060ee42808629198e051a020c12510560fa41168915023a010470a8c3c8083402c24081831efe3dac3468f2f0d3a3994092822d023a08540038e91015e3c64184877b099e134c3bf8fa9021e060c7bf80af045a04941378b21129a20ac5b986190fb604ec62180eb13a62e2c5c984d70b0a030c1308a61012a010434c84f50c2623342f9410f9ff22ebc3cc88ab0ece34c40ba889d178e329c80f820504da080c33089351ffe2eac7c38f73026e36547278e58812b002c4158b7301d613a426b8c430b0a09846018671012a134c7b5900b0902001c7488125023a245470a8c3d11561d9c6988175113a1a34797869d1cca085478c83090ef6133c3bf8fa9178e0d043cc893310562dcc62185850596393c72c8d95026e3dcc7c38bab1a92407c102826d0406198449a900106721cbc38f871b02de132c138810e82df393c70a882b1cca06b40b785431af6096c759876e84c306b448b8542830704940cc40af801608b41308125000e12047b5894d201620ac48a8e91015e135c03680c303720c7c24f85b503be06b40928b5d10961fcc0c1867d0b0a319c047826480db127c0d683cf00d90996384823e84c3049424f894d105606b45b987f9027603ac26b806d922e01b2116c22d024a20ac1f4422d801605b424781a7164224ec41581ad13a62c1c40287ff0e5a1e242a1416d8cf613a2005c1251056001c16581ad00162e5c1228b61180a18b46f7816d024a002c5cb8def10562d843168245180a0b2c0d6848f045a04940058b2102d508b66e3871913ad05b67d4818b1efe134c0b68b3d12b2001c5f7859913d105b6116816d0b3227a20b6c125172e18647fc82451ed61a347978f19000e3a4434e8e651c0209dc10a83090ef6133c3bf8baf204e0a3c45587671a6205d444e8bc702da06ce1478e4f1cb105b66ca81370365002e092800b10560fa2005cf6b04ca1664813900b12b23cbc092882b0d3a399448a80071d2212040058f190d1a05b423e826482db3ea408e8199042a3dfc18484d31c2a0a343bd8c3d0276133c4558ff90ece0a2c00740638a0613fc38c844c801712040058f6b04ca16648058959024a20ac00382cb035a2454748806303be05b418f85b509ba11d4512808d1d5a22442808af282db3ea47278269099e02bc1308ff902d902be0318e4f0332385414e87671a6209a42678fa9204e20ac09d8ff9001e00546ca8e59187a0472005cf6b04ca1664813900b122a04940038e91090202bc005826b052204940cc42919efe134c146c68d1e5e3c6434e8e651c0209dc10a83090ef6133c3bf8fa91c2a0a3c45587671a6205d444e8bc706821e64104826d0406196480f8d4917563e1c7b981371b2a3454143c6531836362a135c47d04c9094e09286191632274c32681a712663582005c0af0d1a3c642408f6b04ca1664813900b12b23cbc092882b0d3a399400389151d22385400583090ef6133c129847d04c9094e7d4813b1ff2047461e88ab0ece34c40ba8199001f3dfc269800e823b1cf460d87fc8213132c6c740af89023dac1328599204e402c4ac81251056001c16581ad1d2200fc031849f0b6a0c7c084831f0b6a077c24080af08fa)) (q (ReplayFast.packedGroup 6 0x1bca003c125000e0fa44154007803a00844a1800700160b2c0d68031167a324c4948033013a023c223806901be0b0c124801f079e280428889170196192431b825d0936128c5bd80bd01ee20d2019c0c3024a00740108943001600c40c58c93125237bc59e8007059606b441582bd058600cc1e78a010196371c38c891307820ca473686ff008e2b9c5da86290c5612fc1cf83a104ce2f62019c00700160b2c0d682c3024a20ac018818b004208d43f98035006601545e18397072a0e640678434806b002c124801d0042250c0188c93125237bc59e82cb035a0b14596859d019636b2018c02102ae002a010c125004220ac1f440218186001c00582cb035a0b0c1248041057a049400e8031031600e42238035013a00840438def129a192c0228033106a08ac0248ce5176d011e43285f11cd9010600381ad05960af4092882b00622cf400e8e8f102216643ff880515f610043968b731032001c00582cb035a0b0c124808704762cb41f18c6f03b500e606180311bde2cf44a6800700160b2c0d6882b057a00e4019820100823a3c1f881a5008e08fa020cdc712260f042db81a5065a0c741a68741138a01cc56d80510f0900e600381ad00160b2c15e882b0062192c0648191010e37bc59e894d04760b1419981b90b32119c3a08dc70e3201cc11f8ae115be17744e2813280630494018882b07d100c60188447000e0b2c0058035013a021c32580c9003a25340d68125033200e400581910c96021c064894d035a2c844e982a700a2010201cc045019a00cc15e8835045601240a28bb680631a34092801d023a001c00580870c963dac2408191201625347978fa9059606b448a8e91007200c459089d3009a07e401d40319c02371c087861d1156409c018881b1c2a00cc14381491a2a393c7fc82310e921e74698877b007d012622382cb0996007c55881050f720f3c25180750de2053c09a89dc808b08ec1628cb68083026411d403f802a133c007403b8c7608fa01cc1250331007600e8039091e069a00ec12510560fa400e4039824a20ac1f4401d803a37bc59e800700160b2c0d68a6f173e19cc3358d9f1056123c49d8c4d17de371c38c88a511221134048862d0c522d046008841163a00e4471832500761c0c28084a70c2100ee1928a4708d61c0a01cc2cb035a00cc54d883502fa2dec17f86d904c6081c25c4035844e067200ec01d0016192c0c88007059606b4537824b173e19cc33583c7091e00d404e808f088e10dc21c833706661314253846b031e1fac01983a30222378c03a815f029d00d601a812510560fa201ac01d0016001c16581ad14de092c6cf8b9f091e0f1c32581910ce619ac16581ad006a123c1e3893b0c9606440d68b2113a6281c0fc87ee806b00c440d8033042620d4196859d044e08ac3148044806306c40608d60803b049400e83c7091e245c4d0401d9276049441586bb0016001c0d68b9f0ce619ac018893b1056001c0d68b9f1642083c003800b035a2e7c59083c7127619cc335882b003900c60188b7506e500c61e38b41035a0b2c6e3801d16461c642aa891300622bdc01980a6803b06b44e98b41140e05c43ea400b824a00745cb882b059609145b08b63180a18b45008943007200d40478447122e2bbc5728323062e00ec00580ed09f209640bc842d03ea2c8c0d088708017002c01a812080772c8417b8630806b049400e824510562e5c6028b610c5a167416581ad0faa00ec0058125003a091401a8943172e2d8c5008a03105630145b0862d0b3a2dbc5b481ad138e2c8444982f30b9e2cd4587805f167627240b2852b113e02ec10e887e807724646f787188073002c092801d048a250c5cb8b631402280c4158c0516c218b42ce82cb035a00fc24f82df0426023401d889317aa091c3184035824a20ac00e8b97180a09145b0862d0b3a002c5b182cb035a123c4078a3d122e1fbc5018a01112624640bd8e1b161a23ac50e401d824a007441583e8803f006400f808f11222764375891714be01fa018c0fb03450076020800b066a04940cc80630372019400e83cf140628040188021088e245c0838a61150615e412c803500aa0e84681823a806b04940058041003a0f3c018891700c606e40328021020e280c5008a8314c215e412c84470332012411d809709821bc2018c01d1402280c032800b129a20ac16581ad0062371c44984d700da00d2018c3cf066a0f04570823f071e39b442b8c00803b019403181b9024a0664020800b066a253441581ad01861fcc4258299031a040416581ad003a00e40278031020e2d1c16284cb00d504061e081010042023c08384cb0dd6276403f8aee82030cd4570823f072616744d282c480ff277c162406b93b202343774065801625342ea882b059606b400d801f03be08940bd81870ad224cc08a8e1b053218740328055161a212c2f8881b058a266c5018a01011a224c4798cde80c704940cc804100160cd44a685d510560b2c0d6839707360e3408a806b00160e6c1cb812503320cd44a681ad00c60f3c5018a0105e6224c2ca835306d600d421d8d0d012e01fc61f4063801604940d68199073604541c6839700820cd44a685d510560b2c061884b086a018c5708a9e80d7371c1e08ae10042041c03480df00d60f3c21e89170c6a191c251849b16f60eca035c84b086a) (ReplayFast.packedGroup 6 0x1dfc08d8f6b02ea22745e3834101e624e44158b731632310c0758e6704b60432079d00b1efe3a447fc8ca701e631b409b8d951c9e3962011cbcd122a034c3468e911e3239946bc873d0d3a08541848e1501f222ac3b38d3111623cbc4a08dc51efe00ac8138023013e3a3c3da8ff91c023dac32984d31a2a365408e802b01a6008c0438b13020e20ac3da8b9719a627843168def013e2f340d680dd096e29f4232802901321e242aa85410a8504767d484810071041e59e8b971796071c49c882b14be1d1c74580d704f629e43d48c7d17f216c43648076804700ac8138bcd035a034c3468e911e3239946bc873d0d3a08541848e1501f222ac3b38d3111623cbc4a08dc5127220ac5e58a5f0052046c08388d1011a2c844f3813b013a27141918ff9021e3ea406e84b714de0f1c04c81f103de16dc00e851f04be18b4011410780562f340698e911c2a35e439e80f9122a402c240811b09a63dac813868d1e32399434e8215061222ac3b38d3111623cbc4a08dc51efe38043298d151b2a3c8c09b80db01ea3dcc7c380c10682041c0b1411b90560fa208ac67b14f9034e069882b172e334c088cbcd00ae13040d681d100520cbc63540d382362f3402b81ad09f62f2c06981e7011a316c53780df132e2a8a069c02b204e2f3402b81ad09f606ac19a84c1122a3a4478c8e651af21cf434e82150612385407c88ab0ece34c4458882b1c02194c68a8d951e4625240b981111ed61e341f580b301a60f4453788e5022a08ea069cfa901ee3fe45b980d282372f3402b81ad09f606ac26084e30f1a2ec40598c5b0d6a261c08ac1e31691044641583e8821f3dac6c380f681f738545e68d7901f5041e6bc8653122a3a4408d871a820b2f345d38057035a175427d81550a8607740f28ad681f7194c7008b2103ce274c10f40f7a016120400740f3a01612043cc804881a72d84075885681670f3417a409f96e63a1202acbcb0da22344105809e807706ac061402b979e2f2c0698a5f127210440158001179900ae0698bcb005606ec33b8bcd0b7200a4658899f154900ae06989391796297c2088bcf179a00a40d6882b00563acc49c87410ede23ac3e6825b007500ae069802b12722f2c52f84111efe3cbc3468e911e3235e439e8bcd1c2a03e4455820d06121dec5e78841099603ec7b584cf09a61dfc1e581ad122a00a4813863f1b1e3ea47fc848109b2020c31386670cde2ebc082807f1c020a1c68a80f7046206440528d31050205d4059889d1c9e03cc5e3812d080e08dc09b871f18da015207bcff91e5e1a3478c873d179a385407c88ab041a0c243bd8f6b099e134c3bf8baf09021a7473287671a6205d444e8bc7046e03dc38f8d950e5e04dc19c8c6d0511041626c83cb1272297c2088bcd0c7e2d64078899f1c62314c0c38def03622e1a080c939011a2fbc03f899316b103be34f80ee81f720ac0e388471a4a29d45408589113e195a07bce150ca62f3448a871b1c9e3442079cba118a903b64158b9704f2257206acbcb0f4a2f2c3858721030236bc16040d38cf2020a067cbcd1af21cf470a80f91c9e3962066c65303f500a60d6802881872ec415f40c19efe134c14940b59276153a03dc91117061f4c3ec8375048500ae015807b179e00ac5ba89ed18122f2c26084d90c7e01a203dcc110cf2020a034c74701be2f340d685d50b0a015c05a402b8056030c33b8bcb0182297c5e78bcd0b9e0714066862700d203042658bca80d3015c44c82c100d213041d980df01b2035416a83cf187e1b2463b89870b62024403d813903ca03cc3ea40cd979e076403a40cb96021e6c3d0888e81872f3c5e580c1179a139c00040c180562f3c33a8bcb179a16343a8800113f20e9a043c93b189900ae0158075879618fc030cbcd00ae1e34585402b80562f2c043807516ee01845e68589035a0ae433780ba817b07bc0f8851b13cd02ee5e681ad00ae13ec0f282c7059a2f3402b86270baa307c27d854303ba2aec25889b0816b2aec2a14087810e2f3204fc2430e16106a043c02b035a125a030cbcf03b100ae5e7806100562f32030c001179900ae0438cd717962f3c05a8cb309ce027c25d802b1d62018429b4087944606b45e5802b09ce021c25d8057157601845d340878aea2f2a030c0570c4e175460f84d900c2021a04fc809100e10a44198bcb11861d140f984a9013e0c343988a5f0f4e090c47f86d4816b2024403842916e62bb2057c4d31ae502a62698780814f1b4452f883f128614642ad82f2801305640044019803202d204ec93b14be2a0c3a38a4d00fd026604d8ac90279025e11480d2811f0ec45bd408d92862c844c14039838200e2043c8970faa061c10c407f9642078441f407594fe02fa039c1e3189101b619486fe80d7035410d40699132250c3a94065818e083201ec3ad007900e6791889d1e6e2f1c6948d1b007101367bf8f7301ea0132031cda10482329c0c4405f81ba1af201ec03d028100e63c08bab175e00e202acfff0e5e08e410b404f81c23dca026cf8702fd00e67ff803880433fe4010403fa00200fa024cff90902093a023d01f015d010661d8e8d0de100fe80587a3201a4084102826d1ac6080a01cc239006b08f4054403393f22e02010c781004100c63d18d7e80430c146d08250803f3dac134803e803b06dc11f400b9402)))) (q (q (q (ReplayFast.packedGroup 6 0x4dc44e8f7301820d0402a8061049601a40308023049609241df8bcc80d3409c128805b979a2aac02d804080c301547fc84d31efe003c7b58e911af21cf40108e0105f222ac70a8653179a245468a82311a6205d444e868d1e5e3c6410683090ef6133c3bf8e4f0a2e28cc09b8f7301820d047c381ad096e0f1c5e78e650d3a344438d871f0e5e09047ff823912960a1410283010406196481385a7190600a431e855909d202cc1084055979a03745e78bcb12e2008c4168b7300a73acc34f876e804300845e680dd096e0294011824b049201545e586d114be2c840118bcf11a220b40e1805300ee1f5c3ff80ab07b101563558a0e80a724ec5908bcb0da22f3c4bf89c300a900862698f7f1ed6003c3468f2f1d223c647328d790e7a2f3c34e821506121dec2678023105a2f3470a80f91156151c698817500a624ec813889d1d22025409d80211f0e3dcc72781f680a72c845e68bcf078e008c4168bcb011a18844e2832300a6023430988d10fb62dcc2f940538b4e05b426b859308de320c014801c809b2dd45cc86c4801f01340298bcf001e2f2c31f84d90f6a3044260806880a7008c5e7800f009a180c30787b517722f342ea81ad188a172c2a1404d801e2f3c011882d07d1003e00780230562003c01182a9195e2f3c0078023186e01342608bcd00ae0aa4156882d00a6034404f89e1157618b4030405380a6003c0118c37009a2f3448a8bcb179e066426984c11f523dac6bc873d1c2a03e4455820d1e323a4418485471a6222c4267805705520ab4813882d2016074401485d511960cd43c68481032601cc4a18a5f017e380c3d0887680e72aec2a18ae1076a023470086531c9e07f2030cbcd00ae07440148549112d01360078023186e2f3c0cc800f08f2008c25d86730cd60aa45e6805703a200a42ea806119060cd427d86350a86023c570400f801e2f2c5e78bcd000213da00dc451116a14c400d86cd006b15542db8b2318c2148a007c00f1796013401a80730252250c5e6857513f21d4c05d858880e72f3c02681d8806b003c011886310e6123406e84bb179a162401a8073009a2f2c2ba40739d62189c0948104806b003c0118bcd01ba16245e5894316322f340d6886300ae00d427d8073054102ae0f68820809b01d4007ccd7001e2f3c0cc400f9ed63a4478c8d790e7a2f3470a80f91156083418485471a6222c426780ab1ff2014c8138bcf004620b4240800f179a015c748873d1c2a03e4455820d0612151c69888b1099e3dfc269877f0d3a399448a81ad078e037404082bd1c9e39646ca8f2312920134411871b1a22194c70081e70921003e7d48e4f1cb236541f5800f01ee02045cb8c0481572f3c011882d0d76008c4168bcf16e62d8432680eb00c10206088900a80a7014c011825504ae30dc27080ab179901f606f87510b11014e0298bcf0331014e03e84c109c62f2c52f80230492092c4718bb10d6a014c071407d9796171c5e78bcd00462c04040807d172e027c2718bb1038a015c24385cf098220b407785c71796008c580808100fa2e5c52f882d0e8e032c22f40ef80d62aec35a89870faa2d241948c0102060e9203ecbcd038a015c24385cf09ae0cd41d584c100fa138c5d8805714be169c3ef89430166109c35a85df174e143c334811e80a71d1c02940ed9efe134c44e40e381c6261a029c0e3179e2f2c0528053028625ec3d685b081cf034c01f40d5922a26ea069cf7f01f900d62ea816906620c8c01a40239796008c5e784f700022f32015c481005500d66ea87268047008c5e7402b978e0d046a48034804700ac01181988083384c0c7403b865a27445438434804700ec020802280e30b5c41b4041979a06ec052864b1a5a00a40e485b9034a18f471182c5047e01145d88092807700ec069802b1bde008c3468f2f1d223c646bc873d204e3a3c05a8e0105f22f3470a88ab122a194c1068d15061208c43bd8d31128237142698bcd122a3fe47bf8e910902192c014882b172e1ed46028f6b1c9e1e7401c8fa9096e005c2a08c528077008c32580a5179a39840c88d2d005200ec0e48e170c3a08ec03880d480772f340d68029004634b432580a51cc224e45e58a5f00762f2c01580d3179a046c2698f7f1e5e1a347488f191af21cf470a80f911560834184877b1ed6133c3bf9027122a06b4011882b03221204805893901be0b0c72782d501f623dc72c8d310f3a05d409b889d1ee603041a08799041209b41018659203e329c7fc8b7316323acc077403b9d1a30ec0208e130bc238c46358bb10076398c14182c3025e174c07340d5879a2cc2069c0ff004503465cb882b17961d1c52f8aa313c21e843c8879b0b621b2443e87e91106212442783828047034c5e6802b035a008c08380d51b1e04547d48047020e1ed2023c4d31efe3a446bc873d179a385407c88ab0ece34c47b58175113a2f1c04f8ff90d1a3c64732869d042a0c244588f2f128237143bf8baf172e24544158095180238043298d151b2a04dc6368fff04723fe42d38bcd122a38547328e910902135c0148555008e2e84068873e81ab24e44158bcb0e8e3a2c23480ed1506035459e8816820f008c5e681ad01a61a347488f191cca35e439e869d042a0c2470a80f911561d9c69888b11e5e25046e2802b1efe2f2c26b85c9126604540148fa9089e) (ReplayFast.packedGroup 6 0x445e7824d0c4e00ac391888917961c2c416860d173200cc43d8bcd032606b401c82d50d3e1b5c5a8817d03d624ec53d802112462c7c07281e50a41000e0158023179e20b45e58b19000624446dc847317061c440ca819b111201ec36c4003801e008c0088bcf00562f2c001403981ba00e2001c627105a180c307860d0006293c0234003838e2c6449d838704fe15443938a6d18e629946328ad114f6101444a88750122000c2db8ded179a160c05b8c4a808f011c16a83c301be03744fc84de808f1c2c13e4043979a385406a4041927602f401cc589179900ae0118011179e093401c802b048a3dfc813800f016a021c5908e0109a63a446bc873d1c9e031c3b38d310d1a3cbc78c806506121dec4a08dc50a26036c7fc8f23026e03d41828f6b1ee63e1c06086030d3a39945e68e15122a194c688871b0e3e1cbc1208fff04720a140ea80d300823ea2015cbcf004600445e586030b7201040154039802200e44f68bcf179624ec011860d0c1e180c416805d18f603c45e685890052026416a86dd111a06a42414039801e3a445e78023002209346bc873d1c9e031c3b38d311ed605d40768f7f0d1a3cbc78c806506121dec4a08dc509a61dfc01c90272016180c34e8e65186e2f2c5e68e15122a03e417581371ee603041a080411f5204046368e011a920464329806701a501065e68c37005a06b401480dd002e07fc5fd85890b82089416684fb0226014471182a0807300440118bcd0b922f2c3068603179e00e45e685c9002d00e6499802b986e180c307893b179a17240a681c504aa17f441680290c7a399c2d3899f0cda388c71a8b59095e0a845d8807d16a227ac0288bfb059a014c27d81dd136100863a58734802300445e7819880230044011882d179e0fa2008c4d31ed63a446bc873d1c9e031c0239027179a385407c88f71cb234c40088467016a38047fc89150ca61e7401c802108e20f1c011802b0022092c02d40399efe003c3468f2f1e3235e439e806506121dec2678fa9090200e2008c00f1ed63a446bc873d004600ac72780c7179a385407c88f71a6205d43468f2f1e320194184877b099e092c1248047204e00841548295179600445e6802b0322008c1258249008e00841548dc311d6281c51c87df008900467fc80f71f520f1c0088471013a22bc02081d3035e010a022c64b014a0144022402b9efe134c0078f6b1d2235e439e8bcd1c2a03e445585471a621a347978f19179e1a74732821506121dec2678047204e008401182a9052a20b448a802b08ce02d40438b971c023fe45918c050d5a194c3f28d151b2a015423284711062010a02acfa900d100ae5e68f7f09a6003c7b58e911af21cf470a80f91156151c6988175113a3c64797868d179e1a74732821506121dec267877f008e409c805805520162f3448a8f7f09a6003c7b58e911af21cf470a80f91156151c6988175113a1a347978f19179e1a74732821506121dec267877f1796011c0e39027004620b45b98dc30c32310c4758b37167e2e2c2bd802b008e370c4758023105a2f3c5b98c43179a005c7d4402b805631b409b8d951a2a197400b810880ab3fe424083050f32082413682030cb2407c65380c11ee604dc6ca8e4f1cb1010e0218a1e808f008401180470492092c1548072808f2f2c01084691b1e19ec7d48047179a402c7bf84d3001e3dac7488d790e7a385407c88ab0a8e34c40ba889d0d1a3cbc78c8bcf0d3a399410a83090ef6133c3bf80210cf63ea45e38341179611a46c78023105a24542dc80611c9e3acc72c81d71b2a197409b8d1118da1c6c6a4871f01cd00fe2a6854b0dd900860108bcf004620b41f44011802212dc0528a0e80432f2c0108033007e003c0108fa91ed63a443468f2f1e3235e439e8f7f09a6393c063806506121dec2678055204e3a3c05a8e011ff20be45e68e1511ee396448a86531a621e740344055804601545e681c504960924039c64b014a072431e804480ab134c7bf803f001e00847d48f6b1d221a347978bcf1e3235e439e8e650d3a027c10a8ff906121dec2678055204e3a3c700828f179a38544558547122a194c6988d151b2a01a6240803880ab00847d4803f1796132c6c78047979e003c023403f979600840198021001e2f2c01f902709a63dfc8058fa91ed63a443468f2f1e3235e439e8bcd1c2a03e4455820d06121dec267877f1c9e23dc72c8d3102ea03b45e3834104a2029c0158e01122a0334636403f801e2f2c0108fa9179e008c6bc873d179a385407c8055007e01844168eb280c33dac748873d1156151c698817501da134c7bf868d1e5e3c6410683090ef6133c3bf8bc7068203ca02acbcd0492092c0e48e17047500fe2698f7f1ed6003c3468f2f1d223c646bc873d179a385407c88ab041a0c243bd84cf0efe402c5e580210996363c7d48e650a8e34c40ba80ed178e0d0401f8bcb00422f3c468800f1ed63a445e68d790e7a385407c88ab0a8e34c40ba80ed09a63dfc3468f2f1e320834184877b099e1dfc7d48bc70682008c416808d070e1c2c32180f2807f38042dc891503ae36fc230871f026e059c0698d49007d00865e78199096e134c7bf8f6b001e1a347978e911e3235e439e80211c020be4455820d06121dec267877f078e008c5e68e15122a194c68a8e4f0462145c6988a3302ea)) (q (ReplayFast.packedGroup 6 0x954512402985aa00a2018c233050a1204018404592aa2ce2020cca7046e00c201bcf2f009d00c60188041029500b63d18045006e00b41364047979a06fc5314045a0420312020d01f018900e67928948806f409c3514031a04e0822016d0270e6d00ae68a823080531a6c001401f947e2a6200cc67900bd004618382688017002c001801f002200645e5805f006500665e78011003e002c00189cb0056011c022401197960044019800b0006007c041825704aa006200dc0291799006606e804880232f3c00c8003063e002c00f83cb129a127400d800b0006007c24e802b17960f2c4a68b7316362f34014801113b6274c2fe863b0b162474085401b8c4e13642da80210a450066005801f07962534001849d005a000c005801f179e00ac01c8fa91af2380417c8e9109a618fc7bf869d10562f2c4a68f2f0e7a00dc30685fd04ae0954175824d0172393c75980191b3a21341348f6b009607343bf80ed178e0d047328fa91efe007c80580031af22f3470a8043035a24541be871b204e3c941e28c6d1a9200c4069801b0c76274c591831f1579006e79780031af22f2c1de81d70212006a01bc0030016007c5e7802b093a0042016c627063e13642da85230043159426c86270b2218fc5e68029035a314c4cf83c1005a12bc3768ae916f614e4072401996e60f2c4a6871114b22ce40108d46802706ec16087cd0b92030c04484ef031a0774111801900b200da008c63f179a00a40d6802d057e0b040088bb10112004c0c6866d03ba049c110403981ba19041ab835d05420afa00fcbcb0016007c33c8032803f2f3c0208003063e002c5e680010cde199c30485ff0c0a181c2fb801f035a00a40428bc118d600445d884af0072353a020cb730016000c5e68001129a19bc33387cd0c1217fc30385f7179606b401480110082004c0c68089047e31ac1e0899f095e03c43768ae913da039403c81dd16f60ff462d852f024e28e2020cbcd0052000c005866f0cce18242ff86070bee2f2c5d8803900821f345e680a101261f547318c250b8235d408984c515d20392020c23b048e014427d878d044a31ac07889ed140628040268afc80232f341998e2300221e342e08123008101360488586804b2534546802519662c12024ca250c81011e1e5863f04aa095c5e6834f0baa015c260833506aa29c450e84fb16f20e92022cbcd069e29c415c8a63176100761a7801c808300e4089403d863e148c2b285b5179a00a425084991bc500e616382c2806f18fc4cf866d0782130457489ae806b297c5e9402b80022f32012c0971799008e18c802480132e84004400b979e002c0cc402193da242437e8449124d003606c800c803f16d42cb400b80162f340008bce8017002c5e7401d979a06b45318bb1006d005e045823a802308bc5e6400b9056000c005831f09a612047fc80110d1a3cbc7488d790e7a2f3470a80f911563dfc8058bcb122a06b47278e5911ee1d24698877b003a2f340088bcb002e00a41f48fa916423a446bc873d1c2a03e4455800b1c9e23dc69887491cb206b42408ff91276402c4e9863b0782007c2ad8b2111a21b445e684c501e2327c500840105e61f3c1f681311041007e059801f078202cc00185b5063e2f2c3f684d700420f3c3a987f3001a20a200fd027003e365406480451459007670086530a2e28cc6ce8dc50efe008c7d484cb07d22ebc6c78f6b021e1e640148015204e03b42e485b909ae2f1c653804918da03842038da51b462e840ae815b0d7e150c00e86290c5616141dd864717bd008e5e680030b6a06b41e3831519b612dc0148c8318b202840598443022e398c16682c70ba6170469b402189ae31ac64185f10d7d005e5e6800302ee2c8449d89d300fe212c00b400b8ff20f3c5b98c4316322f3449d89d3179606b4001800b179a2dcc6218b191276274c00b400b89960fa452f800b0c662744731863b18d6026c2238e8d095e130c71180df0e96096401087d3179a23443ff8b2b07d90086010808b00de2edc11d40219d0616d418f8afd081618a428e837b1bfd006e732869d05d100465e68003179606b400d8bcd035a175400183510966122c1e3803d039e004200dc4cb00d6298c017835501d100466418e62801f1d4445389f7074d000e5e5800f000613da007c003179e00045e640038056000c011801117322f2c019800f12562cf41d480dd0bfa18344168eb30a462f340d68589062e37bc150852700a2077427d400f9e32003c7978e91179e008c008824d1af21cf472780c70ece34c44a08bcb0056033c6ca81371e46028c5e689151c2a402c001801b204e20b475984811ff218342fe825f032e1a3403283090ef6371434e8e65186e297c2ba89f9009a363c7b58c7b005202a40028f73008202c40578e01060a0cf417e879900c5006e019825504ae30dc1df8bcc8007008c0158bcf000620b4026400380562f2c019802300221834007868d1e5e3a4478c8d790e7a393c03283090ef62f3c12680c70ece34c44a08dc51ed605d4054862700420e1c0018ff9127600ac34e8e6504aa095c61b8bcb14be15d44fc8b9b011a363c1d3900b1c02144c240801b026e3dcc6b983050f3200e48138bcd1c2a010c48a80290e361c7c3998da1194e407c47489351ffe090419e8da517421d9401a4039877e2f32010c0030046) (ReplayFast.packedGroup 4 0x13040c2806d047e00943198273073a2ab2008ce651a221c6c01c81cd01da0c140208bc71f52007c01440099af2380417c869d1d222f3470a89150ca6393c13a8c79001600143da8e011d22027c38e8cb3129a2e5c4158c0119a6009c6c7869d09a63dfc7b58d790e7a0be4455820d179a245470a8653005634c40088de71ff200540768305000616d418f800b1796006c63483c10d1200fc7d48bc700622eac7c380370e36101c0218ba1001239942a18545014a00ea002c0750006002c38e8cb3179a01247d484d31efe1ed47b58d790e7a380417c88ab041a245470a865300563a4469880111bce012c7fc8baf0c4e0c7c4a68c4d16460f2c0138d8f0d3a00843378605015a393c13a8c79002a03b45e3803d194e00b47c38037000a101a010c0030016012c18f894d189a2c8c24e8020807b000c650849d0016308422e803c805b134c5d58903005a15ac80e40218796008462f404b801602d2013c02700163a3a014c00310b200a408b4027800616d418f800b01ae2f2c3a38b3d129a2a0c64380271796000c4a68bcd035a012423640278f6a20ac5cb871d179a3a146698c01196619f46328831081a02443ea84450882045c16a82cd058e009c02b81e90bb20eca013cb6f001620ac00185ed0dae05f401340498cf2037432084971b7a))) (q (q (ReplayFast.packedGroup 3 0x45e640058012002c002818b09b2189c001831f179a002c0d685b50022148c22e85e50a6632fa008cbcd00ae000c01781ad093a002c6c8834f008e00740e8801b0aa6232c27d80c317620d1c049823f0a76089c115866f004500260ec800580163a3c0138d8f0d3a3a440058d791c020be4002882b172e2d6c00484c11c9e004463c81bd10be2e840ac8e6500da061411f401180060024260800500162e5c415809f18020c7c66987b51ff2009c34e8e91179a015c717856b1c0235e470a8653179a24540d6800b172e334c04084d31efe3dac39e82f911561d2447b8d310eee379c6008b5b129a31340088bcd035a) (ReplayFast.packedGroup 2 0x11fc633801680132f3c005800116ea2f2c00480450e9e01c2004c0050dea27b45ae4001800a2f3c5e680010cee000c004835906be0a840058b3d079625640094009979a001400185ab0cee1daa002cbcf0012002c0c58003001e2f2c0028751003200d2007c00500122f2c5e6800b0bca1ac40074009800a)) (q (ReplayFast.packedGroup 1 0x145e681c5179600241ad80328013000c2788004800300045e7882b00162e5c004809f18023014001831f000a2f3400685ab0b721fb400d84d707ee) (ReplayFast.packedGroup 0 0x5e78001000e2f32000c001000a002c5e780030cee062a001c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808040800a0000080400000000000000000a000a000004810200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808040800a0000080400000000000000000a000a000004810200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808040800a0000080400000000000000000a000a000004810200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 59, 62, 85, 87, 101, 103, 174, 183, 205, 207, 219, 226, 235, 243, 250] 0x40808040800a0000080400000000000000000a000a000004810200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 31 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 30) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 30 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j11.mp hpred)

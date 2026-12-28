import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842f851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d81b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43a859) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc6d8623e)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21c434867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xb6565234)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x103163) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422744d895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1378be))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1be36c678cb)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c698c3)) (.fork (leaf 0x108a0f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf616c1d81b)) (.fork (leaf 0x16629c51883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d239464869)) (.fork (leaf 0x12223c46889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xce595242)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x6a054)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15226444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbf57723a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdc5b1360)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xd619c31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635469853)) (.fork (leaf 0xde19c2782f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xca58d240)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023e470881)) (.fork (leaf 0x1be2844f897) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2023846f8d9)) (.fork (leaf 0x14622c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xba56d236)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61ec39863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10c145) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d22a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d85d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b235462895)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd1d9c336)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21b43584d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1962ac45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc357f23c)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18e31461883)) (.fork (leaf 0x1021842c851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2ec578ab)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f891) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043c841) (leaf 0x13a844))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb8569236)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x124898)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1a433863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1be36c6b8d3)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235469895)) (.fork (leaf 0x1021c437869) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x15a29416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x122894)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623445883) (leaf 0x13c848))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc157b2f4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b45582b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x114a27)) (.fork (leaf 0x1422644b889) (leaf 0x1438d6))) (.fork (.fork (leaf 0x10915d) (leaf 0xdd5b3364)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x118629450))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de39c678c7)) (leaf 0x17a2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e23c4580f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x121812)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x85)) (.fork (leaf 0x1be2844f81f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdb5af24a)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13a2544681d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb4561234)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x123896)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19a2444688b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc4d82302)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e634c59873)) (.fork (leaf 0x13e2744d893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021842e851) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e42c839) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2ec568ab)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1822844f899) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2744888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc758730c)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21e434867) (leaf 0x12b826))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043e841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11b806)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61dc39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd65a5348)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354668c5)) (.fork (leaf 0x10a163) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b2354698c5)) (.fork (leaf 0x10c16f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14227c1081f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16224447889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcf597242)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da344668c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e25c4781f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc05792f0)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c678af)) (.fork (leaf 0x115197) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xdcdb2362)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619c31823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba354668c5)) (leaf 0x1da2b45288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844e891) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xcb58f240)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x20238460881)) (.fork (leaf 0x14227c4781f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbc5712e0)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0xae12423843) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12581a)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31847) (leaf 0x12a824))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb355f2bc)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd2d9e33a)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235464859)) (.fork (leaf 0xee1cc33837) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e899) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e2444788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x120890)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1b435863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x20220430841) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb956b236)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x102145) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd85a9248)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde19c31847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x104a07) (leaf 0x138840))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb155b2b4)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea35469895)) (.fork (leaf 0x1021c437831) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a224446889) (leaf 0x140850))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd159b244)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e88c)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc3585b) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ba36c668cb)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c698c3)) (.fork (leaf 0x10416f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcd593242)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x87)) (.fork (leaf 0x1be27c4d897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15224444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11d80a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdbdb035e)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2744681d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb5563234)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf61d439853) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19a2744688b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11f88e)) (leaf 0x1161b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe0dba372)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021842e859) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434859) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc568ab)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc758723e)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043e871) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb6d66234)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2744a893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354648c5)) (.fork (leaf 0x105163) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2744d895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1de3ac678cb)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x10a16f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x1662ac51883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d239454869)) (.fork (leaf 0x14224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xced96242)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x79072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbfd782ee)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdcdb224a)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31843) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844e891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xcad8e240)) (leaf 0x16e29c4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d63346588b)) (.fork (leaf 0xf61b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023c470881)) (.fork (leaf 0x1be2844f88f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846c8a1)) (.fork (leaf 0x18622c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbbd702de)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d22c454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd9dac248)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd259d338)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1722844c889) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdfdb824c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac578ab)) (leaf 0x17a2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b6354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2444788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x120810)) (leaf 0x1722dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b6334658c3)) (.fork (leaf 0x102169) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc70881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c6789f)) (.fork (leaf 0x20220438841) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb8d6a236)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd7da8248)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e895) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x10317b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021c437851) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd0d9a244)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1be27c4781f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19623445883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11e80c)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768b1)) (.fork (leaf 0x1722644b889) (leaf 0x144681286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12681c)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ee39c6b8c7)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c69893)) (.fork (leaf 0x10116f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e821) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x121892)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61bc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbdd742e6)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x139842))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd45a1246)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1322240c809)) (.fork (leaf 0x14227c4e899) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15a2744688b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x1141b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b23544c859)) (.fork (leaf 0xee19c2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba24c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842e821) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be36c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac568ab)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc7d8830e)) (leaf 0x17a2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb7d68236)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b857)) (.fork (leaf 0xf61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x124818)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca35462845)) (.fork (leaf 0x10c163) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc6a8d3)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x122814)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ec35863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc0d7a2f2)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x10815d) (leaf 0xdd5b324a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x1da2f45688d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227448821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23a473869)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x18624c41803) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1be35c63857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12589a)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2744a88d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1d439863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x1131a5) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x123816)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x18620c21803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc4581300)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe05b924c)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a631c61883)) (.fork (leaf 0xd619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2444788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc9d8c240)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61bc3686b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4b88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x116a2b)) (.fork (leaf 0x12622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb9d6c236)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0xf61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x109145) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd8daa248)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde19c31827) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746a89d)) (.fork (leaf 0x10817b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb1d5c2b6)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021c436851) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16228448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd1d9c244)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15626c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc2d7e23c)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1422644a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b724c)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca31461845)) (.fork (leaf 0x101163) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac668cb)) (leaf 0x17e2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x10716f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16629451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcdd94242)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x5d03a)) (.fork (leaf 0x13e26c4781f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394628a5)) (.fork (leaf 0x19224444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11d88a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ee35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdc5b124a)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433829) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1ba2744681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043f861) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5d64234)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x19222424809)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2344580d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc658523e)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12781e)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87a1e0c89f07810fb631386330ce90fa63378af30ce10f9e3f985fd0cdd0f963b8876f043d0f7e37389ba8783227410f43bf8fc209a21dec8251416258a1b8c37114c10eee450821e874b0d4c562834e873709742834397854a09c2186c30105f60872182c30d06090e5650889fc872709f4136438f8d8a1cba1c6c2450d521b8c352436b91ca0daa1c3c925123e29ba1bdc389071608721b8c1f5117a0dae4748222860b0c1410e43698d8a1a921b3c73915fe1cca1b2c107021208821abc823132225921a6c385070608720faca61117207d445e434586b20d7c11043439dde3bfa157c2af1a8d0d061578d44867f0abc6a14337855e3502198c2af1a7d09ae1358c5e863f09ac62e431d84d6316a18dc26b18b10c261358c56851b0a346284303851a313a17cc28d18990bde1468c4a85eb0a346244293852630ca179c29318610bc61498c2e85df0a4c61642ed852630aa175c00b18450ba61538bd085bb0a9c5e742d7854e2f32169c2a717950b460968bae852f0a5c5cf42cf852e2e7214cc29917210aa614c8b8e85032e04154828116e50b2e1548b6e858b295c165407f94ae01fa029ca5b00a50b0e590891685830e0410e42bf891a0af635f87368577121c15cc2e506950ade344868b14dd0ad612185c7111e16ea158cd5b05ce3572157cd3b000234f202bc32700ae0cba14dcba717520a562e78a608527309c1228c28851b31143658c4684f330d45548c3684eb31840be8c6284d7314c1248c54825f30546098aa317d503ce0798bfe8017002c6078bff04c6002c14782a7181e04bc5e08bd117c6002c153812d181e04bc6088bf717f22fac5ef8bcf055e2efa131cbd5153e2f5a097cbff176e2a4c5dc400b856204bc1538bd3051e2f1414d8bb5052e2e9413a826b04f20a34149826300163bf477d8b348017002c5a1426384c62d42149c29316b50a361468b6884f309e45bc426b84d62e2213ac295172d04be153828f025a0a5c14c8be717d22f5c5e88bc117862ee45d88b9f17220ad4140827516e22dcc5b68b61025e2d7a15acb810cb62df2158c2a7051e04b45fd8bfd17d60ab45f18bd117860abe5d78ba7151a2ea2156cbeb17aa2a645eb42a985522d741208b5e855309d45b042a7978e091c5e4428f825a0a6c5d9412d854e0aa4147828104ea2e0c5c28b7d16e22dcc5b68b61025a2d7a154c29917250a9e14b8ba085370a6c14c829517290a6e14b8ba285332e2c0018b8c852f2e641218b9a852b09ac1478b8684d709e41358b7684f30a3413c8b66851b0a4c1468b5885270a4c14a8efb1df22cca14ac00b16810a4e1318b4e851f09ac1408b7484d709e41358b6484f30a3413c8b56851b0a341478ef91dee2cc2147c00b167d0a361318b4c850309ac13a8b6284d709e41358b5484f309e41408ef71dea2cba140c00b167909e61318b4a84eb09ac5a9827504f23bcc7788b2a84f3002c59c427584c62d1a135c26b04ea3bd47798b2c84eb002c59d426b9692098e52d8b448017295c59b400980122b84005425f80122b7c005425d80122b74005424d80122b6c005424b80122b54005400780122b040054005800a29fc0034249800a29f40034247800a29ec0034003800a29e40034001800229dc0014245800229d40014243800229cc0014241800229c4001422394ba2964535422194b6295c534421f94b22974533421d94ae296c5324217948a002a10aca410015084e51d800a842328e400541ff93d6002a0fec951001507ee41f800683ef20f400341f59076001a0eec837000d073e41a8006839b203400141c79016000a0e0c805001506fe36a8006836f1b4c00341b38da2001a0d8c6cf000d06b63668006832b1a7c00141918d3a000a0c7c5f5000d06262f8800682ff17bc00341738bda001a0b3c5e9000d05962f3800682c716dc00141618b6a000a0afc5b3000505762d7800682b716b400341598b56001a0abc5a9000d05562d2800682a7168c00341518b42001a09fc571000504c62b68002825f15a4001412d8ace000a095c0070ac60012094c0070ac20012093c0070abe0012092c0070aba0012091c0070ab60012090c0030ab2000208fc0030aae000208ec0030aaa000208dc0030aa2000208cc0030a9e000208bc5390011044e29a800882231404004410f895a0022081c4ab00110406203800881ff101400440fd8806002207dc401001103e617b800481eb0bd400240ef85e60012075c2f10009039e177800481c70bb400240db85d60012065c2e90009031e162800081870b0c00040bf8582000205dc2bf000102ae15d800081530ad400440a782ca0012052c1610009028e0af800481430574002409f82b6001204ec1590009026e0978000813304ac0004091824e000203bc0ab000901c6053800480df0294002406d81460012035c0a10009019e04f800480cb0274002406381320012030c0710001017e037800080bb01b4000405b80d6000202cc0670009015e0318004809f0184002404980ba0012016c05b000900ae02c8004805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xbde17b82f90562358217cc5591add0bde2ab8d7c855f0abc17b856f1a550bde2ad8d3885df0d04177856f1a510bbe2ad8d3685a70cfc169856f1a4d0b4e2ad8d34859f0cdc167856f1a490b3e2ad8d3285970b2c18e80b7187a0be2165c27518d10aa6154831b05ee0bbc61d42a984ea319a14dc2d30a920a6c16782a905961572255c6ad0eca1602163ce271c4a24a453040db80020cbc02b80db058d060e47c84aa826709140c18149026515ae6fe8dff0a0215aa2f2c17b05b9170653085cb11de22f22ddc2430b8216ea29fca6111da14fa29dc73d0a7501ce121807900e515160008544811f090c057808f00e514de12185368bc7090c2fc853689ff00f427f45e18486024c03944b9848601ca25bc98d131e12e425b45d380122922225c0090895173e12184088843002421045b98a4626ea2dbc27d04e10da612283688b6b30543418c128a671914576864a834b068c55381a4815b091c056424d849a27b212fc25f0a6516ce12385f68b6322fc53045af917629822d6c001058d16ae45e8a6088170914099424b8496102a2d4c2490dad169e12180728b4b09040174169849205a2034c00300d1160612286a48a7b097c52142f18012292216bc2430b750a66004853c816f0bc405b8c1d18261a0c60a426397aa186c5eb40b78b020b5c5ff826305ae2ffc2c080b705322fc45ec82d30a920a6c16782a90aba0b2c5b58a8316d9098e5f58bef04c60a6205bcbd5016e2f5a2d1c29f04e51686493860b0585166e1888317043916663e585cd0c8d01fe14a807e8b2f324c3a28c948b1f1cf415e458d91de23dc537458b93b616264dd8b1e8abb15745bf42d785ae301a2a8c5511d8516162a88ec08b030b5c604429b85362eaa2a4c549177515fe4e889ba80b300f402c83288afb025415582248af73a744ee8e9e86c336b41b08dae8af333843ce8ce28aef37f44758dfe8ae7071c26340e7864e039c19445718ea607ac1118005044115be69082a31a3d15b66768cef19c2338c66a8abd199915ae4788a6e8ad30cbc540832a8acf0dec2704565811a08921c3c387122d158e47388e314dd1586118822a8abf05ec13d826e85d7122c0b8846e85bb09fc13442d18d921cba156c17b04d10a9e4ed838e852704f4254428f827a0a140d0428d8b3a167c1a842798df61bf410f426b8dee1bbc10f412d911e222c10f40f3924624a418684ca801709e42af826b051a0a5c621829305ba0b44005812d051e0a9c6118c13184a2f5415680f317ae30543108ba881e72ebc5e180f317ae30543268bb881e72f445df8bcf17ca2fdc0798c0a85a30b445ef82eb025e2fca16ec2eb025e0b745fb8c0d001630922afc27518d909e663f8c7d0abe09e4637455f852e30fc181831f05e709d4635429785e6157c16b8c0d052e0b745fc455f98420b5c6038bff183e30545528c1285af0a5c5fa8bf3055a0a661408bda852f0a041688be085030b5c2af8561052e0a642ae82808ac30a6c5d6455f8a922ef22aecb7d0b3e2dea2adcd2d000e34ba2accd69000a35aa2abcd7710c5155671883f91c65154e749847f1d29154675f8a0f1d79153e76f825f1dc10ba677380091dd10b761688be505d215241478bc085a30b742a7829b05a1153e2a48bbe8a9b0f942a5c3bb13f515265db80971771151e506875d13fd151616f8311058d150e44684f08a830094069453f9046230229dc6bf0e6914e64dd8b228a6f22542e285ba8a6b1b2c04b8793044914c627a852b8bf217ec10f4525871e087a220ce73088239d228ec1dd039e14565308507164e22fa289c967162e25a2284c173031e19c2283c8b714c106b639781ad0e6508f623f8056847708ac112808d044208f411d8a6c8a0b051c281c4bd098b02341104147828e1312280cdfd1bfe23e453044ff83d6067a27ec9fb164e27fa160c37d058113ee3f9866e89f328ac4fd40e3873a038c1d144f782f611dc0d144f58ce6059c279c67d044513c65058a0081b7036c11044ef87ba24a432444ed8276074c0d344eb846604ec10444e9829a0892273c85710ba087a26fc0b9017a087226ec419082e087226dc3f906a9136653088251246223426bca0b098d133653088bd162e22fa0b3c67302ce19ba265c345065113261348273157e1f0a263c8b914c11316119822a897b089411480a1097708d411044b98d261a5453744b79326263c4c6899104461a343478a6e896b39cc4ca8e7489670dac1cf84b191ea12be47d8222895b0d141a944ab91ea23c447d82230e9a29ba254c2031516081a152c2a5094f05b4138449d8e1e0694558819e8777228c1dd44979096087a249c6c5043d123639b8ae70e6910e63f98438889725242254475993232b2238cce10472338a236c67f0d02109a235c6510cba1922234c62b0c46108c574867888cb2304530445d82be065410f445993062c644c3445389220d42227c6e10d561a92225c80114910afe24582be88933a9c1268ea8888f1afc11143bf8f9e0efa221cdd11bc910fe71e824b1c7d10ce764843288731f3c2fe86e707f61f0a200c4011da510ce2008ed08853263c4c68a6e884f289c50f8a6e884b19d457386768847188c31586748843289c3fc8a4888371b9c4dd44098bf216ea203c6af044510163af86a48807182c48b44019d9a097476743fd8b3a0f9a1fdc7750ee6)) (q (ReplayFast.packedGroup 6 0x209c14a84c680fb01f426347b180f608d410447ad853a09c23d4c3611b751e8e200861f08661e7a3d0c3f9128e0d2a316ca0b103a258a005c3430c5a002c0ed8c8080170b2c0054343986a04f461b429b8686010414d479f9dba0ba23cec6110bb60b5a025c0b302f2012a3cdc17b090e11ba3ccc59718dd1af635e874b0e6d1e5e0bc80328063010c01885a4854b02cc152445385ca114a3caca2d14051e4e1fc8943074d18563088615043d0e3610f86c70719012e0258033806616923c8c67d02b619223c7caeb0c891e2e33f868114dd1e2653088270f031734263473d95da11922c9c2230b2613d238bc67b0bae19d22e7c5db0b9d1a1e17085ac8d0b24d45304087806e169203ac08700e91426343868514dd05960b285088ce3282c53042a9876229b2140c29d0e2d05fe39e822282cb05fc0b28670825f0a0409782a88efb36dc3bdcd8d1b41076e64981db19291de66fe83b91bfd1dde35f8987036e1cda3a1ce571ccd1cfe179831e8e730b44364871c8e5b324c3a98c948b6b32e46604197852e322464e8c9f192612840cb85b506860a02258cdfd096237fa0b9c17302ca16aa0c4c4650312131a395c825138e06ca394c08901591c96649874b19291c8e36489db05a21c760aa8736894b025c1ce408381061292284c5090b551c6e2c0821e8b4f37d4705407580ea169a38ccd490dd6352a38bc18704cd1c5614f82668e231a7430684010c3e0bcc219831e8e1f277c17842a584fe0a92385ccc119a91c1e2e382d68e03170c16b41b392c606cc4b546ff84ce2ac413646fd8cf6176433a46f5890211ba378c29104d91b6e3e786da8b9319ec2e486468dd7209c53046e988ee00fc19346e5844e2aac11446db8db61f0a371c18b031a0b02370c233028a08aa36ec6f10dda087a36cc097012a19ba36bc29d04e5052e09c814b08151b5609c816b08151b4e11a808d044d1b462e5867b0c8d1b3e35882228d9b25a40fb89628d8326444c982228d7717442dd46b783ae1ad601e81a48d530b8c2d646a58292102a351c41508260872350c19f155e068234fc1d303ae088225cc09300f212e2313c28502720682307ca0b13f917ee30782d68bf324a453045f7839a26022face0d0be737c42f8cdd51bb9152673b85488bdf395473445ed9caa399219bce4b1c520cda2f5ce031c2917a66ec8df28bcf37646f645719b663722158c2b11b3915be6c48d9c8ab736246d145578ab6155a2accce719f5154e6738d0086130c246684551997a33422a7ccbd19ad0bd617a8cac84830904645452d98e6322a294c241190912866398c8486630bdc2fd8e1685ef0b3c2fc8e04859f0b3c2fb8dee859f0b3c2fa8dda859f0b3c2f98dca859f0b3c2b78db4859f0ac42ac8d9e85630ac416782f706623542158c2b11b150b3e22782cf0be2344a227c44f0bde33f2227c44f0bda33a2227c3090bd6334a184c3090bd232fa184c2f50bce32ba17ac2750612326a13ac24105ea321a120c2ed04ea31d2017c00f001a0904025830d005d10263a581e30ae1101637682450d8a1ab420243ff913e170c12187670bba1022159c2450ee6113a041c2b30105035e1ff80d681030ffc040449f8942127a02ac52d00a90b3629482cc83e314a40f842818502189a154c28118060aa42a98c1a85db0a04176854f1809112622485508c3b18742a846218892188234ec61d0c411a6e7388e828d3339bc74146979ce23a0234ace6f1d011a467288e608d1f394472f468d9c420d02345cdfb1c211a266fc8e108cd337ec70746659bf2383a32ecdd11bcd196e6d48dbe8cb336ac6df46559b563702326c31d1b290abe68382ae8c7f3424157463d99be33c231cccdd19e118de66f8cf28c6332d4664462f996e332a005c00b194d18b60058ca48c4f300c17642818c4e0a045ee462797b22fc2174ced705d10c7e76a82e886073b5c76d42f39daa3b6a05bc0b7191d0b2e05b8c8c801702dc0058c90852f0b2c63b40b78c4e0bcc18f8303016e0a5c6204627859631ea311c2cb18f10ba676c82e888033b2c20045519d761542310ceb90aa1161675b85848c3f3ad42c244499d22112230ece8f08911576746855c8c1b3a2c2ae45499d1215222aace870a910d067178340867f38b419f443f9c5610fc2aa8e36887f10fc72145fb9c0217e66f585f79bae17d66e385f39b6215be6cd85598562361a18ecd5706390c6e6aa831a85f3354c17c45579a9e0bda158c3310aae15646a682b11abd15662ac8d6c8aaf155c6bd42af9a360aba177cd1705dd0b4e68a82d28ab7344416743318be20cc42ad8d0f0ade348a2adc55b1a6117c667c85ef99ca17b666785eb997617a665585e7992e0c2664182f584ea31c2176cc19055109d62a9827506120bd461c8c1705d909d613a8c648aa730042a7cbd917d90a6e5b6829a86872dac14d42e986860ba42a78ee485d30ba477643438686154c2a78ee28aa70ba4775444988923a942a98e9a88931124757455d8aba3a8c2a98e988abb112475645498a923a842a98e968a93112475543418682155471d4341887e391a19fc33f0aaa38e219fc43f1c890cde19b85551c690cde21f8e40863b0c7419b82b11acd0cde2ac8d74863b155c6c1431b86360c741588d64863b15646b9431b8aae360217cc2f906360ac46b1431b8ab235c217cc5571afd) (q (ReplayFast.packedGroup 6 0x29b24c1c767056925ee37c827b11ad0d461aa8a8706a125e63b28767043d25de1f1884c92e71b0c2c049678d8e16023cac75d0f29258606f80dd065925764ed84511375255611a807b1135254e48689fa92a308ac119850291c7238c57186d0929f02541f8839c8d2334341448d0a816f1a4405b894b191102de05b8ca09297324c64a8ab9190125166e28dc31122298249fc27b019a05ec2d1493985b20e9c07a8352926b1044404402b805a00ac0d440ad83b20754536407187f6280a035c5c505ad018e035807100c602b2499cc6f0a5a327464f81db19021282497c97f1cc524ae060827f04d1248e151859d0e65248653089290b551bd6516875d141a280a239c4730de9247609d81e3034d246e2ce88ea923317f43e149159c0e38242bb8de90bcd244e13e84df04d1244636489db130124364468a60920b208c34648ff87b629b247bc27d018209a2475c7fb05a1238e2e5867b0c911ef650586c10f9a20e435787bc881f103c20888a691c3223431e48db90be21841f248d784d22a6c137463d941621fa31bc63d0c6e33846718cd9157a333246ac011002e0b0416f83ef0739234e1fc82df073921fe4fe8b1314011eb60c387ac8d1f2ffc131812e8c0f213c43f43418682181a17cc3410d1d0b4e16982f885970b2c6504691816e328a303c6070d2123263038e5c866310fc7018e1a863b0cdc38c829b06860cc218dc31b0e320c746cb48c78636364a405c31b1b2110fe21f880a867f387c19f48a7819e229a3a6ca6109621d443a6856a88b311644c3898313ce0b9c1a548a5824a2292455c015115506162fe8184832f098c1a18196918b0fbc1fc88c28ba7277c2e947f7824a1fda2fdc7610b8e17ea0a5c16b0295111650589fc871b04841c644419ce639d422084448fc31f845304797817a1e5a1c0c0cf07021782162c6eb058914b6311852c9187249c2ff8916896f10a425b87d70c8d2306430885f043d22fe5158a00917b040c53648bb881e104410e48b98ec627f245bce1d067d22d62ce872e9167276c0d6404d809a1692458c47d04bd22b610f826b0d861d6445048ab8d461a1a454ca0b1401229e068821c914b1b04358896491431ab42c0489f8f720cba44ec2a30dfd226e13e820487e70fcc1eb489784f608121c6c11d02361d641c64379818a032410e42c7858e1a3a1bac57106ea0de453642f584ea0bd423a81db1901224e493891680c7018c03282049113381c442c80b1c3210fa044c021003212ec04486e480e301bc03b820480d701ac03882049103191c571864882ff1d040bf487f90c61ee4197487d8ed61da410f41b7836e088a394c021003e006425d87288f7f394c72b8e6d0d361a74200879f0866187c3df860c86f336b41bc8dae86eb36bc1ba8dac90f736b45668dae8bd717ac19b485190be09e224bc851092d21e60d48a85034d177e37789db1375170e30285c30eb6177a43bc17502f20872439c0f5044101b6100806d040d21b666a8cea876b28441da486b876a29822e9c8010ba51ca61b28728897708cc25d45df9136177c16b426784de2a5c13348698d82261a433c35115860d3a432ca2b09e1216e14f8237012a08a242bc21d09be1692222c44514d9215609c81aa90a709fc0d141e9876e0e6a058c1e503d229b2057c0af01620872426c3e114d9016607380590441212e3038e5a9093025441f47d58faa1f3c41b48458b96088a421c76d145e280a420c5c5103a087a41fc3a315860e8241ec2e705ca20ee4c48aff130520e650588348b770d14195417394c205cc2dd483788ee209a161c9170586136a41ac96515fa25aa419c76d145a280a418c8fb0d8220be001882987660882413c03f0341132e17f84ca904303ac07a8568903f218440c481b90c2206642f83fa902f0eec50148159456280a409c2890272013a408c03f08f60c9a407ca2d13f507ae6498c9503c607ac11044f387ee02541ce41438cf613ca086c1a10146068a085c10b021a29b209bc1370286102a406c2a3053e19d239ec03702f20682388c24904451a36530873d0b5d15ee2bd87108c3b15ec30e42c7858e1a3219bce49058e0cda2a4c57b0a9115562bd8554887f0b1c21f46238686188a2abc7190aad0be638c82f886371c6418d464d8e321932165c34305950a5e1a1829684830a6c1a18240816f0d0c05b42b185360d0c38c82b086130d0c14d8308859f0a6c38c8343059d14a614d83430a51113e1a1829b089d0bd61a1829b05e909d61a1829b04e90bb61a1829b05d904be1a1829b025d18c600586308c5f002c317469d8af61a72224c57b089118862bd86208abb15ec2ae460d8af61832348ce490d211a3e724868e867f0b1c19f4341858e388c1a0480b9c923932303ce491c9d180e3018607043d20260a6840a900f0a7c2db42e3843a0b04171839c830b1f2c3f1404f8342013c0d341818302061410e480584de2a8413848038316063410e47ff88e233b23fec9c1138a29ba3fbc1270b2213d23f8c2e507391fa613f817b03411f8e3f986f30f851f862d78b150b551e061d680eb04410ed64938780875b0eb41da8a6c80770d7c01d832c8fbf05d416e4683982a1a0c60947d98d8211623e6c6c112d11f260c387c1853a09ba3dfc4b51cf91ef641182228f770a7c059826c8f730d6c1ae8a6c85b70d1416d83548f6f) (ReplayFast.packedGroup 6 0x18042af827b054606c40a182c10272102c36581410e5e1cdc2cf85910446091c2e58a430e1a013c11082d906b20d4a348c9a91362122c54880d1019e03042438a0b08b61144230846308be276c2af827b054606c443a8a0b0c02116c23089db145607743488143118217744a1880c90eb15141f7821d0272102c365872f0e6e167c43a859115350a9e09281290d621f320d6c9b108be276c2ce855f054606b4153814309ce058433c49f3904627ca54dc40b0d961804435814112720b9c4c289910d82050c12385cb0442290c386804e9533208c0a14a9791ca035254ac3b90441207640e84c69527164411141b1824a04a415f81b10f992a463ba877311812a3e4cb822a8e971d2c3a98222951b239453a80d51517050c3fb859115e219e2543c13908150576123834482a7054c324815102b21cca0a9c15302ba1cca539c9cf03ea050a538c27b04d1290e2998041148629cc32346858d0a273c5388656928b0d1419a806690d70dd41ce821b08150e3e1118591071d13be02084ee8d230914362886b114d153e23984890a9e1a4213bc277052209ba32bc6530286195c45948bd9bfa0ebc6ff486b93020b9c2d64719903a21aa07dc8ff14da0cbc07d83d68b4b00dc2d2833d06551ba61a685448d370394374461f8c3e10ca348c8ff065d03fe193832b01fe22f22a7c4890f7110fe4418943118502a605481a686eb16b4030821c86873b141ba43379d8a1a6a17acec5128a153a131cca904c60bd218ec9451952098c21f42f7928a098c654831c853725141318ca90d220cdc38c829b06860bdc70a47bf9d8a1efa2bdcec50af515c64a285708cbb251432e4443928a110a120c26304810ac61318ca905610c261318ca906110b3e4a28ca904c61a44167452984c614a2227c2631952113a13ac26304e904be131812e88eb32a423a4631995218c2005cca9001632d466544019d8a1002219cec508652a0e4a28dcc94ff32a46594a7d995232c253dc9451b9d29e63b9877509cd29de24989e694eb1afc4c989e6913f23fc44f402f806e00ba539c685064d29c649381f48f47182c3e146219d8a18843d14a6b827621e4053820694b306544b1402d94c2098452c802d10120984128802d104e02f4446885f10c20fec5058a0314ae218c26f834d11561bac4ba896a94d3001c536402d8c32098412880c1017a223442f886107f6282c5018a5710c60b9409e813909be0d3445586eb0592258c23f89c9007e04344298a691196249c48b83f900ce08840168a4694d31bac3464a678b221d4c4da4a65827a2592531c51312ca11fc52fc6eb0ad1297623f81a294b302f405c86a314b202f405c86a3000221841fd8a5714c1296626f824514b1209e23f89c9104d296e5058a6094b3218442f83bb07f6183c5304a57911a183a52ac077149d294e2ce89e10e65154e2a982d294a31b2c39748b9941a22e2527c3f912860e7a526c221068a0b241964a4b814a08aa14cc3f50531292609a840a948f21642564a4590f63662317cca9196618ba2b6ccdb0ad9290e3238ae50c951ffe6668cd90ffd290601e8328899700f42654a3f921624042324a37909639aa2c5c6f30b1527ce4c8896a83bb28dc0ee89f30d1928f62b78a3b8ab2155a51cc21d09be0d342f04a37911a298251ac991106928be25d8208943b32e42388cc110d9286614f80cd0dfd07760ee81fb107528564a4870e940f0fdc028848b05fe0d2a502c48b06260d2a4fcc26317fe1a0c13a422d897608b2176c26305d9267e6618cd5133d27ce0e781f71075266604a899893e3202c6d249ed843a27ae049839c93d31d7c3b0821e8a0f29842838b250b5d0bb634182ec8daf0b641fa8354830f061c36b484194c21a3442084cc8df71bec2c049e7930a2c6c4c349dd827a258a4ecc27b0559273e32486471102010414481a091ff0f6447f4711876623d43884039807200b40cf479f85a633ac67f4375928a36e46e68ddd0bea37c445b884b1cd639f4306844908021e7c21985850aaa39e47338e57110a381c7048dfd0bce0edc1ba49cd89a609a24e5c52111ad12964bc87010949270e04d8224937f09ec1384137821a04dc01b821c937b0a7c40243b5876a29824dcca610b9a26e221fc691087e0d0c38c829b05ee386a169c69105a50c76348831c8aaf1a442ab42ef8d220bba31fc6910c7d0abe34882ae85631a441584911945a24424dcca611422131a4dbca050f151c463888220936b1bcc3f9873285ab0b542d649b3813e02740d3469b9cc62324735869b0af612d473e46b98d7216040d8873a935f1bac4b58a0f09c121ce28f82808f270fe43c9806710e526960a7843c80c3017c030839c80cf0e9c033839c934709ec36b49a19b4e1ea21cac88d07291f262fe87cb0f8516d62bb8de88af333b42b685790b690a063e48a970501267e2388cea84bf139412f48458856398a2a7c6911cc6153c6758cff05a636346d08db71b9a37746f88e07110a2324735869b0aa215642ab856f0ae2179c2f58e591cce39fc306844908021cfc21985850aaa12d473c47d1941620523e2c7c50fa229ba149c997052503564228a6080ab015406a40f180f603c2050c29f04520284112499d87f62052482c2a304dd211642283708e5301ec39448e594c22394482499b8d8220b44c44999853e08924cbc2370462)))) (q (q (ReplayFast.packedGroup 6 0x36946dd8a7b1bc637d42fa862f0c6e0abc32686590cba1a2c2388c8104f63ac47318e8507a6276c0ae8a190bfe1be40bc81751376241c27889c1138a07ca1e9c269078a0f3c197833506b212d403381eb061215642ab856f0ae21e5419f83410d2a15ec73e8e6b1ca6212a185c86110be0fec22240538b3e014a0f9c2c105fa11b40f9428785be16b20e2c287038a1b4c110885912710a1e28188591271097e17e88ff0f720cb211ec2fd113d0856033834483bb0a1c12f415d842a07740ae884f10b22a2411e885f10c20bf442c827b15120dfc1f789db10fa173c460827912ce1b1c4dd895b08fe261427682e706a61ce211ec2fd06fe0fbc4d1829d12720f143708503007a0d7c196421593b60774379884f0616057413d89bb08fe1a6c10a827b078a096c11e832f06b225444d98502842b168c4ed81dd0de62164427815d120e0fbc1bf860b0616218442f89bb08fe1fcc3fb8a0b138a270449385a507f6114403882150f8e109c339842503e614fc2e0859f012e09144098223127220fc4208249152907760ee815d04f609a41e283d3100a045c1bf83ef04ee213c37786f70bfe217c460860708fa2a14196833506be0d6432787b88c0f217c12f8057065e181c19a83590c9d07764ed89bb02ba09dc13d8269078a11fc12f80d107a6201408b87e50bfe0dfc1f7884f10c2217c0ee8607065e091409c84e3046e0cd446084a5040d1ce61a280668e1f0cbc542832c8c9f138c03384a5089f29ac1104447938a1ff42148a25130d0e062278556842b19ec3f985ff124e1f0c31581f5098e088c4af86bf11661604327806b118105760ae86f913b605e40ba89bb03bb11fc2ff837f13b60c2c42789071382271450581f30cf611b40ee867d0d82111c4c341f387de109404b88d5073a087419a8381052a07ca0ffc097084905760e186f913b626ec23f8931109e0c2c1bf83ef12b2241c42f88610c161be4493887d0fda0574387821506fe1b2439b81ff0e721fd4360898505ce253a4acc09501c6253c19a832b007a12f412b4931819a0a7c37f470f94661c3a423c95908c91fd62e584cd031e16340e086468fcb09ec4e547d5904a282c0c4479983f611923cacddf1be2375448a477d8506068a374c6e904391c5650887948d37282c419465786fe0f7406083d68bf70a2c1f1825e8b0f02cc13e85a28a8b17742fd42b185620d842b841f78ade15c20e7c1f7039e261229bc7590eb6087a299c3dd064d1326411896c85e31fd4178447385360b3c6f485770bd51186370850288a30fec3f143d98b0619f4299438f94de0dd63f287a28363050c299415d8fda1f0a054c0cd0e290176231845f00ba18043058a7080bb02a44d48a0b08c6117c22d846108a2249c44689f305d626c448b884f13b6057405489a91416117c22d846108a2249c44689f305d6217c43089b1122e213c4ed83fb03621a6c02e83d908e50176054888d10c2217c1fd860f08c6117c22d846108a2249c505899d136209ec4d489f305d6245c1fc884f13b61a6c1ec88c1048a0da409e86ab0342013c012834d0a8a0dd410e82d900ba28ba0d8c88d10c2217c1fd860f08c6117c22d846108a2249c50589b104f6213c2d284c90f9e06c4054886110be0fec231888d0c1e26c413d845f09921f3c2308451109e249c2d28a0b08b626744d489f305d6245c4ed83d90faa00fc2b4862702760d3419a835f0f2506c6460824506d20d3409e86a70a8a20dc10e85e1052a29ca0aec27b04d209bc34d82a30362195c0ae85c50b960e3c460415d939e19240a9813b0082088c0ae832a88e7101446043d98b8a14dc3f986630d76054c4598222877f32042c34157827a144a054c88d0151036e0ab86468153036c054845f13b2282c41940a981b602a422f846304f609a2054c0a914ae1dd43b988c081f7038c25e40a986fe118c22f845b08c2114406d848908e626c4305854507de0f5c430884f10be16941fd83db07b2265c3f1827b09c20efc27180fb0efa090c29b821d012e04e4054477d918209141b4821d027a024c054c0a904511cae6cc8d8506c21df2389c6ef0d862282342c9270c85161e29487988a9f0dac2e584cc835b157431040db835a036c486837f0c1d13be163869488d3265c10443bd8fe6157a0f9c32f09de0caa06dc1ad1416036c4468a0281b706b42348a2b08be116c27084e309ca036c4fa846304ee157c13d80d1019e0304505860108a211842a781f3138e209439583bd146a161c0a187130a6511a64868444878f04ec0b441f38a8a0fbc2a7821d1262209409c8a87028226e402783c681b703340d68a0b153e06b45508a2d0c0206b4379825b01821fcc22f87e30f9e09ec3e88a0b08b61144230846313b627d424584e1153a211c2ce8a530e5e247436585350da608ac52183fd08d207cc34280da953b096c06880cf0fe615141f78a43043a1b2c0a088130e5e2a742814aa1921a111254fc90d14052a762cf893895371de45248220952327243de4a499bfa0ecc6ff47d1910e1f423ccc4750f32098a521ca87114d21d64a682f090d71c5c2c9482f9bfa37fc3bc882f0961173e2e285ce8e1b1aec3604691828229221e3c86b0436083416c83a3041201bc11041ad89162a440668a0b0c02116c228846108c6117c4ed89b1135227cc0d68691078e282c4f980d10182) (ReplayFast.packedGroup 6 0x36946dd8a7b0cba01fc09e819d0276144c64980fd132611d4417899f1baa13343328cff1bc20b1c1698df50d2a36346d084d311ae09bc13b818e80ff36146378297016e18bc53f8beb05da24cc53e8cc70c6e33dc157864d10b236641b0865b09fa1ffc68182ef101636946dd8a7b0cba0e542388ccd10be276c037847f137609ac2e28605096a1be4729847b08fa218c430827b1902128402b8e13124e398c6f48e8510f20794121827b13b6007c04f80a70456089c08b8097093201ac251808112f201fc27541e581fa37542668de11bea1a2c163869505ea006400e81e503d611d44cf8cff05a6134c6c688d704de36840c742f59baa276c4dd826b0df233dc6f48e851536382c45b8a0b09a627cc46b826f04ee2ffc08b8683077e126466182f5093632e40f8897903de05cc3a5418f8612045c51e834281fb36146378297016e18bc53f8beb05da24cc53e8cc70c6e33dc157864d1b320d8432d87ff1a060bbc4058da51b7629ec32e8c810942063c6c28c6f052e02dc3178a7f17d60bb44998a7d198e18dc67b82af0c9a36641b0865b0ffe340c177880b1b4a36ec53d865d08e2333413d84a11bd2006400e835f03d61c3c23a899f19fe0b4c3958a831bc637d434585f5058e22dc34a884b1cd639f4306844908020c0c17484330b0a155473c8e671cae22143ca85710ade155c2ac8309053e212404a88d7045203f40898996831f23146f48a9b098a1994277852681af37a46f183c880df36146378297016e18bc53f8beb05da24cc53e8cc70c6e33dc157864d10b236641b0865b118a218c64084a1072a015c70989271cc637a474283d300de13f43ff8d0305de202c6d28dbb14f6197406b813b0272394c54d84b50cca0b1c34a8527098a0d342d280370c020cac48b8335068a023452740d784f601bc0d08037008221e40878d8518de0a5c05b862f14fe2fac176893314fa331c31b8cf7055e193442c8d9906c2196c27e87ff1a060bbc4058da51b7629ec32e839510c63204250805713b6063c11989b3045626641138117012612642ff84a301ae150413484d309a20f420c7c86310b20f4c13d8e13124e37a47428a9b0cca12bc1a68245118218142e28917099a19240c78a0b09a613540fa826f08161d2c15186cb0ca61cc2257c3d3153612d44628cf71cc637a42628dd51bc237d470588b706821a5450584af19fe0b4c3958a831bba37c47038885119239ac73e860d0892100418182e9086616142aa8e791cce394c72b4527953637a46ea8de11bea382c45b884b1cd639f4306844908020c0c50582e9095e10cc67f858505a615543958e791506399c6ee8e571be22222257cccd133e287423a85cd0e4a1cb426681f5095d13161d383a305b2131227eca2d11b6282c50143d1850e102c10e421999fe0b4a07dc2df073901be0bc839502ea0d3442c88c510c609ec02b8e131d0a127c0378911145a1c5446d82e714060e745078219040d01be462817902ea0d3424f83d300de05e40ba834d0226143412a84d1050e21dc049822901f608c411b83d080df05e40ba834d118a09ec493806f1b0a31bc14b80b70c5e29fc5f582ed126629f4663863719ee0abc3268d9906c2196c3ff8d0305de202c6d28dbb14f619746668471190212847318de9003e008c0f58475133e33fc169872b1506378c6fa868b0bea22dc1a08e53096a212c34a8e6b1cfa183422484010e7e10cc2c285551cf2399c72b88850f2a15c42b785570ab20284184406f89fa024c07d80e3107e094c110806f0bc113f643b828705be13041d3806704420ecc26682950b9a080224fc19b0276251419543d3807a0d7c19540a1812a0282184cbeb17fe1a0c18443d1807a03fa1cac84f00ae0e54430885f07f611121cacd851d62384c6378297016e18bc53f8beb05da24cc53e8cc70c6e398c6f48e8519ee0abc326885910c2217c1ca8d99010633343ff8361143a340c729865b19fe0bbc25a82d31016363439589a1150629ec6f1865d079337d434585f5058e22dc34a884b1cd639f43068620872b28b446d84fc866f08d425d8345065f0b641a9430b88fe26ea0f9c85906c236646c28c6f052e02dc3178a7f198e18dc67b82af0c9a196c4308eb11bd23a1442f88e1010633343ff8cb908e228746818cff05de0b4c4058d8d0e5626845418a7b1bc619746fa868b0bea22dc1a08337110a1e542b8856f0aae15642a884751926325439281e3105e381c2f88df082bb149c24c849f0a5d020e4bc839480af015c0ae830b0a41015e427815d04f60f5402b816d053a09c202bc15d04f6044c1e183d107aa276c02b815d0a420f341e183d113b61be40bc81751376243c483847f065e0cd427889c1138a13cc0f9405784e2015c542847b065a12641af84a301020f2202bc15d02260f0c1e889db065e015c08183c9010612621e4c10302ba144413d8113079a0f2419a835b06b2265c14887b9074e019c1ce81110442024c09d807f041505760ae830b109e09ec1e9816d053a20121e9c2fd04f605741f789db143217fc1e9847f150a26ec42f89070df209ac52b8a0b04d205844f983c5079e10941968143066a092410a43d382ba0fbc17e88e11432216467b8beb05da24cc53e8ccd0d0631bc5ff8263133e33fc169872b150637a41b08d85052e02dc53f8cc70ffe340c177880b1b32)) (q (ReplayFast.packedGroup 6 0x276c23f847d137609ac12185c502ba082c21d8431150e090c0ae86d30856123c172827b010e0a441728259004e0d4c0c7835f0f7212ec271839b044e0e442704087939a09a40188087074e129425f833d14d6073c387420b84e2051c01384ac83e707bc09b41f1914e09a20f7c38513d504de0ae8011006e04dc2dd41cf905224820b7c5c70a8105761a688ab0439040e6db8a8280af015c42c406d807e214a02bc06d00ae11143ba87731181015e427810300ae05741f780c105fa0f7447b87df07ae05e4160415d8206015c0ae816d053a099a0aece1300da015c081828518de3204430816f0f762ffc3478197094229f40f941138e42102433d86788207213c089806d00ae0a144ed803f02060fbc17e80c10a220f7429988110e1e00ec23f833506b60d642dc86f9027e09c41488a6d079a217c1d3806701060444227410380ae01b4081816d02de2182081c06d00ae00fc08989db10c205bc37c89bb10c611fc195832702060f8c0ae419386660c920b7ce1306c2361467b8d991d6231bc14b80b714fe18bc74288e1199a11c429786390d1e0abc499864d14fa196c66387ff1a060bbc4058da51b7629ec32e834315061cac1698cff143a020c42f416b856e1b0208bc36d132d01b6036884e81ff019403b883e80db218c07f86f900ae00fc036828513b626ec23f832b0672045c557816b02de067c1a6849e822f00fc23f832b06720a140bc81f1007e11fc195833906b20cd419385f907a61be44ed81930976045c14287ed0d921c8c35e873703c60d14123807b011a088c10584b3039e07ba08bc11704ad07c60cf8139069a127a0f7ca0f08c9045e4a8809f0a0503fe02b806d10c61bcc01f828513b626ec23f810d06560d1419a80ff08fe020405e40ff8c4e0ce41a6806681030c042d24073827606a2036c84f10c601cc02b89db00da1be44dd847f0bf605e40ba834d02da00fc142832706560f4c2fc8339066a0d641d384bb00ce127c1a2819f03c6027c0ef808112a20a8c08b873701fe1b1427183b7118212a42e384cc81031b243fd873680db218c02b807304ce0a7402b807311ee0b7430d8255017a099c08b829100da04f409d813912260d3400082df0102282c1d38067068a15a4387896114c611fc23e847b12ba17e441880fd04d6133427185c7113501b602b807304ce0a4443082dd0c36045c01f8285104e21e40d085df021e11f442f88c109fa03f4271823700da07bc04f89790552089a0f7c9db00ae0a1443c810f0932126c0f888270bbe230442f803f034211f4430806d143627cc4bc82a70d76088c3a5800303dd0aa604b82b481fb1ee42bd4073909e216443180731512015c0b6879701fa133c1a681390d4903f60398a8902da148402b8285053a09c430d825501fa06bc09d813909be0b7c03384ac84ab0fe419c89170bf21c3a039c85909a6218402b803f0a1a044c14289db00e61be412a89bb10c6217c23f83d3064e0cac2fc83e102060ce419a8359074e019c24f8221033e029c04f81df047603fc27183b709520aa4266407390c6015c286811309a20a1c1a3813b0272137c2db829100e6010a1a3cc6f00ae14bc34784fd1902128429088611c26143408982851cc63a1441388790bbe043c42f88c10c2a12fc14288791b320d846c28cf718de0a5c05b862f14fe14bc347893314fa331c31b82af0c9a196c3ff8d0305de202c6d28dbb14f6197466684b51ca637a40368a0b12f20a9c4f986bb056a088c04b872d08ea267c67f82d30e562a0c6f18df50d1617d416388b70d2a212c7358e7d0c1a1124200830305d210cc2c285551cf2399c72b8885068e08cc04f8226868f37a429385a08553171c4564073812601ca021c4df007e215c10e834900860cf41a385a5074e019c387847b04420f8415445a18be6381a2bdc84d0e1d15063ad879c8a5f02cc403406d850a12a4535806d132e0d141f0870e8a4f37f46ff8a9b076e0ebc05845258ed6173a277c1490af9080e1018aa7040912be23f8512894704e40d7444788ea330a1e8c18f04410f2623a8550872b37f46ff877905e90d0e7318e53096a035a19bc555065f161421943099b1e368217ac8fb0e2109e62e588fb099908be135852483cb294411341cb8aa228ea0e2cda11be206d66db810195063772040c20f073901be2c8873080af015c08085a1124e182c48b806f010106be13d816d10f1045635b8231046e045423e8a6c81fb06d407e408190c60fe4544818f0c16276c13d816d053a03f443c813d02760204281816d00061adc23f89bb0a2621443d9870c831f0b641ac83528203249c02b839500de09ec0b6829d04de213c42c886304e2180448b83f90a1a13f4269816d04f60a7407e887902761214544826f022607141af803d0e1e01a40e58101151d03f654481d7035e074c19b822f011a0d1419782208103218442f887d0c161fbc4a4893b0b9e09e446089bb0f861b1c3e3844680ff324c64a81eb048e1d2a037c84f00ae01bc4ed86f31376217c493860b122e21844e089c5141601c4305893b08a21f1c213406f9b0a31bc14b80b70c5e29fc5f582ed126629f4663863719ee0abc326827b190212841ca80571c26249c7318de913b63a14431885910be36641b0865b00de11fc23e847b1376394c37c826b096a171427e8ccd0ffe11c468182ef1016) (q (ReplayFast.packedGroup 6 0x9a445380d10a4914ae21f80328a4b0f3c455450b9456150a27ec0330a4210fa017c179005d12ae44285e91c0d10b62c88672811f01e404740fd885a162c07e42f182da268a0e1c7d30f8e10a207ec2f1007e03f40dd81c3085a1bcc4ed81a508fe26ea178c42d0c160bc427e442b844a019411542f193b600cc53a80fd0376070c21686f31202217c43089bb120e0f6c4e089c5034a010417884ab08550bc651882f089fb276c0198a7501fa06ec0e1842d0de6217c43089bb124e182c1ed89c1138a245c4a081a5008210ac255c36b0ac61f1c349864481fb10b430584ab085a1bcc1ed803f01fa0f7401989291286245a255c42d0c1612aa259cceb0aa5045e08b84ba8857133421585c514ed12ae4ed842d0de6249c43084b30fe612aa259c9db085a1bcc4dd803314ea0dac49384cd085617144f386c5118112b61fd87d08957217c0a985c5118208bc362871c894b049c545449f938e20944b1449d84f6201224dc6050c12087a24cc5d90b6511d636284aa889f24a426644418a422862219c9430c2a245a216c033085a28ac278442d8866148450c803313b6282c216419b833616ea219c43f006510b64728a750286249c2ff8943084a2a3446f88dd054614d44c0442b92ae211a1edc47f12b90f4651187fc878f0bec143439b8a6a1cba1c8c8bd14d215aa1b6c93314f90d266dc8a82854f1484153434790ee168a1a1c1430a561922080c72b020108561728214867b0a8c13843398b2219e219ac86110be22b2017c0c9005d02c6058822080d3075c034433380d6087a12cc2590aad0c960d4813d12c50c561dc85aa85eb2fac6378bff0d06098a16ec99110562622169c6cf0a250ad60ea877c8553232473542a787de0bf432b4259879215620fbcd851b320d840fb41f38286109206dc0db0c8507c626f82dc83bb030416e41979b42040a0c9c29f137d05a66fe8dff02bb0ebc1db8a6c826f105420981f082270c5402540338066213a06bcd0305dd021e29386b51535010e73989951ce900ce021803310be21841fd860e80af0ee417a404380ae124402140818a160f6c0ee404380ae010c46282e510c605e40ba81ef02b9010e02b80430066021c431808110be218443e87ed10b20b9443186f313b609ec30588c501ae044c43e873d027a14944b9821e82270d3412285251181035e1ce8067012e01ac10f86c30e5e1cdc2cf891d0959020608883d305ca09ec46281ef04b204dc040802104b61412043c057008600cc2178863010e2164430885f10c61bcc4ed87ed10fa035c36186fb0e5e1cdc09e859f07a61054216827b0e7a24741a688c500ce0f4206bc5251181021e3698413082a10b413d88c503de087401b832b021a0d12021c47f0066276c37989ba8067216402b848f010e00fc4ed803300861be410380fd07c20f8c2418d8519ee36641b08c6f052e124464083dd1c2637544cb84711d6202dc53f862f1d0a18f45058ccd1402218c42f88610c7215a41e98083055e0d642828cb90c9a0a8c14f8291198a196c5ff844119b2110c0cb8ced14fa394c6818a1d05de33fc40582d31b4a1cac3d48a8314f6035c422892f08761cdc36983450276078c0b44075993a29f2021c087006609ec01f80430c7a015c08688630ad210ec03a40fd83260c9a03ac6d30689010e0198057091e120c172808704f6276c23e82070dde183c431804307de23dc402829101fa240446083cd02be0e9c1db84cc808736641b08d8519ee00cc31e8ccd18de0a5c05b862f08e218e4157864d0cb629fc043852f0d1e24cc53e8cc70ffe340c177880b1b4a36ec53d865d00ae124464084a108fe276c5058a010c1e081c37786f71ca63ac413d8de91d0a384c42f88c1010618540b08cb9143a33fc169872b087625d454186d30a26378c09e8df510f21a2c2fa82c7116e212c3df88850f2a15c42b785570ab2154423a8c950e3e044a019c057010e00cc0bc817503e6005403c8a388067021c02b82a7010e015c03a847d08fe123c24182e504f6276c006800f002202f41808033122609c41a4829101fa138c42f82550c22134c021839d14d6025c3b38706854f09641c280790172178212fc1e309390966351811103e501d601f827b0c4e043412c834d03e602e403a83450ad2218a12cc0bd0101095613589ba810f2164043420788fe26ea0f9c30d02b9044609c8808810f015c24888c505ca276c218842b0876021c08886f902f205d44dd886308fe0f4c27889c5138228b44bf8a27143e1b4c0f988c3127629bc3f5872f0e6e167c3a7818f148e12ec1e34111810e015c21d8431118a123c2418491150e096417e825504f6201414882e508fe11f4542825f09e2111411b89750a2604f43c1820702220e9c1be88a7079a09a212cceb106c2361467b8c6f052e02dc3178a7f17d60bb44998a7d198e18dc157864d1b32196c6f48e851c2621844708ccd0ffe26642388d0317fe0bbc341880b10be0efc6d28083133e36ec65c8cff14f61544169865d0ab21cac2ab8a830ade378c2b88df50f2a1a2c2fa8885067e23241a087be84ab07cc105c0d1010107ce17282c10d0e27b20e7c4091929021e02b88c505ca021c0bc8175069a218c1ce809302b9021e02b843b08622a1c46282e504f62184431885f09fa1b4c2ff81f300ae10ec369843114162a1c46282e504f6) (ReplayFast.packedGroup 6 0xcfc34583411ca6212c07f87d50dd60b2426b8687147e11744d489651d0a07ec3df807f059e0c742da833081ff09ec067884f079e240448583c510c6229c43b824502722a1c515849d1182086c10685c501fe08243db870e828302ac485886110be25e450689fc822316f42ea40ab8156240448581111182091445387df061d02ae11381410dd603341e783cb0c36091445380ab059229845058a3f03e5089e46085c514c107ce2e5811d10be241c135822713ee28ac1b488d5074e1a9c04b88f503e5089e42f8861120e242c501850b08ba236c52c8965138a1b040b580030fee109425d82a3012e08a20a0c1411182091445380cf079e0a1a0a0c5c514c1044642780cf079e240448583d5078a218c08880970bb6177427088d5141e229c43b80ff0e1e1bac26341119216033c48087e5114e21dc08889db019a186c1ea8901120e242c16b80cf13ee1f9443b87ed0cfa19ec36088a7130e1b2c54340ff907e03fc0a08315068903fe2058227026a03fc1a247ed8c8e19d414487af12091f9618787df8dd6298450584c689af1bac26b8a60838f071c0e6883513de20ea3eac017050d1f26375807c8def025c37b41b1920206c44e4861b0182220433e867b0f7a29823e0ca09136d085610a82e506a91eee5098a1714dd1ece4ed89ba8f3b27243954583868a101e1a98a8906a906c6530879d018203341ea861b0b96241c36f89db139226ec36784070d5e1fdc2c181b10546157a3d4c9c9080d1e765058a6085ab0b2416a43d187a226220d6ce791d6206b2093c12b024e276c4cd46138286088c2ec867689f7165430984fa8f2f11dc036471f94161c7a3cac2e710de0d2a3c9c01700220d341ce478387f2136c5448352882f01d42cb836c83e3105c20c81f08efb1dcc1b445498bda15221bbce0911090dbe04a86e4822f08cc11a811706de0ddc110475b911a230a265c4770032006c2654391872217aa058c3b701610ed6530888d07691bd61dd86f48eb328343a3c89910291cfe1518722885f1b14217473d837606e41a5464d8c9a2302143c30d050d1ce637c872b93b626ea253c27f094d060610e830d009b0604026457999821ffc66d85788b5b09fc2d647238d961b2411247218b9a249c323471f911a27f20aec9751cc5001e478815d11f2001a1c8c3911bf917562ea82d68e3b0eec4fe471b828a15f238ac76d101d1c4e44c84f88e230a7c37f470d84fa1eea0e5ccb9199a11c40e5470788ee1e6a322c6e10d86191237bc14f04491bc63f986da8dd303fc11446dd83ee179a367c82314691b1e0a1888086fb0fec4fe430f86fa0c3a361c3590d8519964e486ae8807223420143f3888619921bdc3dd06f60fca357c6af1326144a361c2d906a9101e360896913e6101a0d8c7cf0361018e25d806304411af617289a48d6b1f3c48c46ab808e0d3a34dc88710c91a4e07f82208d1f1374237406380f6018a343c96308ba131a0b5c98d131e05aa049c093107d19760a782248ca7330443682188c9f14b42cb80748c9b1aac4b146458a06190e023863f86be219a1ebc3ef07ad0bbe67582ee8c5f1b1c4b3895b1315081e40582068c431b044b246098eda28b44ff46079b7615ea07ec47f12c5017602e80fc861f0c3c14343919bfe0edc1c841378a4209ec09b44a5894a088a0cbcd9906c2065a2fdc7ed0de617ea181c27b11ad07166c681c485d30c0c17445fb8f961e8a09fc419082e229c4ec4131826204fc47545f5824a1292058c3b3016117ce703833e8b830a7424e458b8f8e191a1f9c0b507e5159e4638da48ac3382419f446989ba1ba202dc05d00b510be36e871a800f001c5374403941620ca18fc21f0d5a258a179c2f3063d0f6e2e284c6875f29d44a189e7094a1bf436043758e8e1d24537423d80fa11a2105c12f0941081e6d2819b9b7615aa042c16d0f8101ae27283e31161016e42789db07b603f437982070906123c019806b1416210c040837500b610bc2608227075e082c2e0889680b703f44ed83db0de6081c0198a0b108601ac2dd82fd0b16123c241808106ea082c13d85b90ace087445383af09c608f4148814704e608a402d808503350dd611b8231047901ae50589db124e182c430885f080601c41fd8941126e288446c806b0de609543fe87c706e915161488560875f1fcc37985450f921d7c460419b83360822058c3b9075e02c22ddc45f0b7517c61ac870e86e737dc70541e79926079c64a4117932e0dcc08b45c180b61a8a2ddc5bb0a410356094812301a916ee21f8032839f073c64945b982ea04422d6c87704e116a6649874b1929169635885a88b431644399458b87121a1a18dc63f06350abe157831a8b0b18fc3264401855e1932181c40106050bce20082f28af729ec32e457194f6378a2b5ca7b1bc10b2e1658a7e816f02dc53f42ef9a0a0bba2b1cc9f14f903ce530824701e606222acc9430f25155e3ea8a608aab148c49f4553825222922a0c011115514ce4a188d28a570a74491416f911e05ba040c47d010114963ac87128a17200450a44fd88fe25721edc52b006603f4218850b09fa123c241843b07b614cc17e827b0102082c2928175069a159c34384e3114e1bc411e452584f609a45438525114d082e0bc820a8a6710fc019452b8066142c27e86f9006603f4218850b087614ac17e827b150e))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c024859f07ce059c04b88690d961b2436286bf045a001429841c98392089216ec7f307360f9a0ffc0a70a6a103c24c41638de614d406686190fe61fdc0b5859d0ce6059c0b18a790fc61f4c2ce882b08da151c11141638a6a033430c87f30b3a059c4f081cd0fee058c3ec82dd0d8a1afc2984163814e14d42078498814f073429a80cd0fe605ac30c86f3014e0ff42ce89e10a722174339816713820fec22886330c5617e42e987c100e2058c10f86b90a3a164a053c6090de614d419f89db06d21b1c4e089c505fa04440b582e704c2186412880a70a6a033430c8a2d08da07fc21a40a7814e1dd43b988c0814f0fbc3f98657014e1304535839d00ce0d142c586d88c1302ac29a45f993822714236458b8b3e0d4a0e6c16b0399151e35f854688b31afc1a58459057e1d24236454d87de0e74530837f0889151e4ea87490e7514d630c840514c113ee1f786c289eb0fbc2c144af90c21c721c0ccb908e20e0221cc77914920e5434f803d10f2068c09e84ae886f29842fc888d122d10d6088825b0cdd108605289b30455106e5168546880b223444943f5924e2184096891687bf06142028794874b27241ef43699392106a053c90b10be218405342e3911a0e92146c6eb0655071e1fa8a6c82d7186412d81c702d61b2c36486c5133214d427d84250776217c48b863308a105ae4ed86b70222096c0b580c9018a02541b4828d0de610dc35188bb13321b1c4ab8608851b24444e18379018e02fc279416b8de6276c35b825b0c321fcc27a8431086a10dc21c8863051a089c21087f3132605ac38b82e2851b262c516858b028e08941a2828d0db113d642c89db0d6e24444c287b504b618641714369930a262c21b8a2d13310b8e3798863132210843f98227028613d40b584250b3e091c04b85d104522304119877306d20d144ad886708b6176a0e3c9db0d6e044412d8619019a071c35580cd019e03444ed86f30d6e044412d86190d46103c363886305c6218442f8a2d0eda18bc2a646ab8f6a24444c289910286109404b866f91aa1f9221cc7f307fa22d435586f6838f033406780d10222096c30c86c9038e218c17141c78d92033412d86cb045608cc35b82350c321fcc06780d10cde167c2ce83ef05fa071c04c821d017e0d141a941c7819a186412d86b70d921b2c115826104a2071c33d84250a69071e30c87f30fee19bc2ca86bf0842276c37982230d82001441d84bb143e14d4212867f0d021ff44dd8455009e1bc40e384388cdf19bc29a47bd8d761ef21d2c927122d0b8e1f787f30b16051c17180970db20ff42cf834507490b8e27482e28f6b264c35f898481570304055416b8d8205ac216471393b6122c20d46d58dd6258a2bfca1f13921b9c2bf84270f8a1f9c3e146b794c21adc30c86d5111a298236ac927122d1ade06080aa846b08d411546ab945a1fbc4c58991132621aa053c3fb13f5011e02381d703a1029605280a7034d13b623f84771375126606080aa8223044424c80c10f6a298224cc43f14c106460c88964882b052436a41af868a124435582da803f008c00f813b0d3e06ba1e8c47f139213b21e0c5cb09310ebe23f89c90d6d089e4e287d3125a282429e411f93a627044dd4111823e0ebc08884150826089c53043af8e261dcc460411f8222090c08f86a301a20eba088c111075f10fc530411f8eea1c4a088c0cd0c321fcc2fa80cf01a2276c53a86f30fea044406686190fe6276c36283ae8223230408c85dd023e1ebc1e084dd02221fe41e8411f823e046430c84508ff31a0449e867487a31f1c0e183d0822320b411181430ff204421e8c3d113751fee3f985f48ff3234446786748feb28c43fc89d710e91fb64ed8a748fcb270c45347df813e06aa2c1c2fd0b0500a60618029043905160a28a4a893319ec47484988fab231432247bf85be1e0a3dac43f01551e563b088c08efb023441f47578312119447982228843278c21043678b221d041b3404d8dbe0db201ac0bd006a013239cc859109e36646c289f08533145c14c470190be218404146ed8dbe1b1e4ed89ba8d7b05e449546a782da01b2175c59b05d51a2e23b803f01cd195e1bf89528c9f0a8c3fd822a85b70b6c110464b945622fc58789fa8c7b09f413846278c361ed413845fb8e1a2ad429740e581ca2faa2edc6f30e55175636f872a8b7f09ec13944f98082192a1e0c3c109f116f649385c50d8d0b5e2df85d105ad162e01080190a09127613e87b0885f0b941cf440b92421bac19343d58bfe250c21242cb8596324c05b829718de2adc64a40d38c02034a1e5c11b085d0dee17e837a809b00440264287802e0a1a1e2c5210cad0cfe3b18184862b05ec39c430f89221af2145c5fd0de101ae145806a827f2b6409f42f58eae17ea06ac12b01a9089e453843e84371054404421990c61e52106c6ed0ef907ee327836c83e7007400c81ea8397008c00f81ea836300fc313414191461c0209cc67f0b1501261aa8049069503fe3608223105a20ea055cdd514c206c46378297016e2fac176836d198e050465c857901563ac40058637079e240448583d5109e2164430885f1b0a36642c283610cb6110c307863d1152282c1fd8ccd19ee28742388a19019e09ec06b821917fe0bd4042880b1b1a1a0c0e58c811342065c0fb856b1bba17a448a8df71c1a) (ReplayFast.packedGroup 6 0x1dcc3f986b48197148c47b40c78f1e1922061cdfd11e237fa05dcd9906c2196a05ac66b0cda1cba045ca610116016a057c13b0951029608480450209026e1f782b881171bac263407782da0e5a039c073121607ec1768beb10c204bc5ff8073016a0a5c144886310be213c1ee8113007e022c1768beb025e2ffc14483cd0a4201dc290812f17fe0bb45f580b5051205b41cb8a5b06f901de6408c8900ea07cc0e5803f07ba0a7c05a808f14c2026c03b8a4c813721dc31e8a0b06f9022e04587cb0e21022e38685a305e205d4640837b19120df403a8a0f192607cc0e580630332039a03bc10701e101ce42c807701160b6403980a503f604bc5ff83f7012a026c43186c3073e029e075803314c1026e4468a60811702940fd812f17fe0a5c04d812f17fe0bb45f586410c76022a04dc075191232041558095025e2ffc02883f705da2fac0598105003e0d92039c0a503f6216414b80a7025e2ffc1fb82ed17d60a2402881710916026c50382ab00e611dc0d880ae814f320464480750176324c64a81ed03821d540f382ed17d618a431a86410c761f4c0618021039e031c2eb80a6818f04bc5ff83f705da2fac0bd85870a32143c42d8a6d02160d8c1d583e10495030e0978bff05da2fac31d8641011502ee0978bff05da17ec5f540a794c2101444689491276163453785b3042616aa045c1eb00fe1ca41dc8a6110461452039c12f17fe0fdc028808b05da2fac16c869f012a0414074807306c9026e16f809a814b07ec0978bff05da2fac3e785fb13921bb2045c2ed17d604bc0458bfe81370c441a54077887e2982030cc810b2e08b202fc57901ad01561f7864480a728b43ae838d0a9500b645182d6800b0014530400790361b6a002c7f313b61bcc4318227000e098400282650c32282c446885f10c201c41fd837d042e287c3d186db0f8e13b449d8429004e1ff44b5811f0dd6016c2374029877e1542012cdfd1bfe1de454d8831000610e200ec08d14aa08a2003c029004a0984128825b000e017c04d400780a600a4012800507f2044412d8a610e3e223426a807700be016c030801d0006014c530871f111a282c012800704c2094402d86eb01760b14166841f00aa1134493804f031200b202ac41d0616015204dc421089a0c2a030c0cb0441017e029828a80ab026402740538ee61dd4460402d827a1882014c40314c10096012861900521ebc0164029800a252449d805f000e096c01482e700a61f1c0e187d31076109c4ea87231309014e30c87e2805300141fc811100c1009e3e387d314dd0096003800507f2096c30c802505ce02fc16c8053043a00a40138947127625241a7891100aa276c01686cb0386261203bc08d09aa1ba202ac35f097608aa029c0530832015412288c10eea12ba029c0990136009416c82e7000e0984128825b061624444ed822b046a0e94029405594162982029c04f014a0882012c111004a014c2018a6080a72664279809b018e0de2012c0250c3200b63f188611031009600283f9128e044430c87ab005a0e7403383a7012e29845058863004900b63d7890d09aa1114530402594c201241a583550b3e03d433c82210cfa18ac12480571532141a003c005005a0994088802500020b9400283f913b6121c241848f044e1bcc1d2811f11fa240c43083fb0862298452b8a0b00660e0c2708a030dd60e9c2728217000d00b64a38025005a0b9400283f900aa01dc061816300920d2c483805280ef01540888025005a0b9400283f909320bec00b8011002a01241a5805301ee298407d888d00ed001e003846480a7004400a805280ab0094002825b00aa09940888025002a0b9400283f904c209441c1841300ce0c3c4ca8863050e190c16d83d1135d01561fc82fb0c8a243438a4025800a21c40128487014e0444172800507f2096c43189db05761bcc02483550b3e009c3f9805501a6052c16840d38a0a053407c843c80ab087403040258de6276c43180a702220b9400283f904c2094412d87f301a610ec0308a87043a0094481805510661592069c00507f2044412d86c300920d2c282859f004e0b440a5821d00c1029e08882e5000a0fe412d843100c21fcc05389470009029e05389db0de6218c1d286c300920d2c282859f004e0b4410e873d094501565058a6080a7014c02a80d2809b0db4026879c87fb05bc46043ed8caa19645228da481f708741a680fa87cf279448d439b87ee025416f8792867f0bb4250408b820e022c082430b93b61bcc18542dd825a016a065c0cb01d60e9a116cc8900e9008e010802309e9079637281e483ff28ac4438a02839b0a441508a6c839329844418464837f1ac40df87a70f4a1ff44b4416b99b233b20b3c7eb100229ba0b1c0c9018a1a8c486807790be2184338837c80cb019403b83a2814f104445d859b004e0aea012c94707f2009c01287a106a6276c27e834506d20432002c0a7039a14d406687f302d60b9c088825b0c321bcc0b183ef03fe276c0028a2d12fa25c40b386f305fa1fcc173859f0b2a0fec22887d30392025c486854c83930fbc173842508460fb422c851d0285059e39786d903922812002c1ff13b614d4379816305fa04441f780cd014e07343f9816b05ce096c30c800509161ddc16e859507f6114432b839d012e109421183ed0a3a050a002c7f30fee)) (q (ReplayFast.packedGroup 6 0x137c05f82a704fe05b4353887908fe05142ef82dd0c8602441fa414983aa074c0dd81b9069e219a09aca6102de0cd2048c5590f0500ee1ef827f010900d653083df087a09fc0b684450a2e1434431884f10be218401f803514360a74138828d012224a401d81d503a604d40e981d5109e218c12286a5118206740b783da826b0d3426f813508fe269c1e88329027a0d3c0b78537060104d60eb81d303b2075450d82df078e29343758781011a0c7c1d4816f07d608fc056403b94c20f7c21e84450a2e14344318861109e286c0b6827f053a09c41468091125200d401f81a3077211fc375813500b61c3c01d8359067609540e8814906990a3601f827f02da220c448812d048a137c1e382d50dd60ee40ea81d903a6075c1f6869e81230f7c2228521087a05b413f829d04e2186c4318859006a00fc286851714c2245c1fc8943051a11fc1e8810d056a01b41d6834d048a0244460816f069e0e64112428d853a218c222884f14c2286c01a803f0a1a145c0b6813503aa074c1d6834d048a1a94460813d033a05bc4b1834f05190eb60eb81d303b207541d64135853a10f4431885914c2286c01a803f04fe05b40d483b90dd6016c32186c304aa0d3412281350122108c4604255887a0f7c222851f007e298450d816d04fe0ee437581a9053a09c442f83c713b6137c12a81350122108a222c3df04fe021221ec3df10e610da21cc611130510de4e485d4886b0fdc04a80a48863218c22942b7856e088a215ce850c1910a673e855c884708840b7842a884337c41b081b480eb076c03a44199cae106218ec2cf1c120c72198ce070661107e2f68e7a883b2324736441b90961a5a20cc84b1cd9105e6fb8e0c882737d434444079bea3832005c00b0c71101631886388807002c31b43179d621a7213aceb10c3d05ae5058a60828318140a041638706058a08ec11d02d500c618b8030805b1d9c0164035801a00d20f0c1df03c10906609827480eb090403a440193b61bcc4dd4325888619a2141c1d505060c921f6c7810ef90f6e1a7832885a7286c4f986c105a50aee0eb82bb09890f2e28080c307950f4613f882687970dd43a643998732101a011c2d900450efe0ac80f08773297419241119b1e368408843ad898a0eb415d423999c608e467040f193a2270407843ab8212377216bcc8905ad0d9666683648207040c13243a38ace0dea143cd8d050d0d9622383648567330415940b181621312143c251050d0c8e1e48322840f0d841034305860a11ba1cbccf700090e364468a02871304ec3ef4259999a11c412c437b86c2066a1b6c4710ca50d9666a84710f3d0d8e2bb8de91be1092e6c6824a869f0d1411f87b88697363c2ad43498d0607ea030c1df00c231ba157cc81055d0a1e0cd8287148a3682197c03504390c8e259877a84e705ec13d8272847f023411f82288623298444a83da831b0dfc1d14031831a00c2187c35b07d60d52180c96711810bee530812d0999077e0ef80750ac6252c19f42f584461b0426442ed947607ac1e442db97fe1a0c29442d783b601d2168c1db07910b360b685c085970bf427d42c593b6122c4dd40a38f2e028c41b42bb8d3e0eac1d880ac8573001413940a98712200c05442b399aa0bba090c12100ea158c4a5820a855f0134644856300c231bc105405f8c62017a145c8950f7909060268240850f36f42b542659b7a15c2131cdbd0af5098646383ec84a3231c6d3424d90160fb2125c80b1b4d08d61658cc4845f0b2c66340b7816e3312109c0b7198d002e05b800a83f7098c2a841e184c6330a0efc2ed0a5904be1768622824304bc296411b8236048408e89db045d070e29186e307ad058e00a816282fb1d5c53041778c2216f20b5c121079503ae0bb80ea805b184401640f587ba10da01ac3010069034e44a80f4811f0bf404d4073800e361453085cd09b1017e31b805f055d0136097862280973334238816a800f012c0038297016e023c0258007052e02dc005804d1972331431b85850af201cc2ff87e30ed21dac460408f999a070c238858519da33646628cb9030a1d843af88c0809b0bd4025c007052e02dc005804b19ee100402681c30c6e07ec662812f19722ffc0be817501a611041a6808f14c221dc21f839a81a729844468a1110fd001e0038c6f0f9e182c63786e70fc6034c3ba88c08387333400584710c71014e05b804d8016331c31b4007800e188c05b800b18de33dc2008637198a331c65c806108e218e4666804d10e6106a003c5ff00a604bc5ff852f18de1fcc003417d81660a7c2db4053809605b40ba8c810596002c0298c6f02fa1f3c3f987a30385014e67b84010c6e331465c84710c72333463781df00a621820efc12f17fe0d34047821d0736170c19a41c38eea065e3b988c080970c0402581970096188c05b800b0602003467b80351902322420b8cc70c6e16142bc87ff05ea32e20cbc4010c4602dc005800d0c6e331c1b680610069012e180812f17fe012a0c0c5eb02e3149c0ef81e102d1058e35186a882a32a6c2f5414d84f609a20a5c6c50565044e2a4832e8223065c43d81028217147c20684e08213040c1a48a450add041e19083230d41041606381510ced03e6151878d0a0503de13d84f6806f087401b818081eb1dc42e740f1931a0932075c419150d03a614284ea81a7) (q (ReplayFast.packedGroup 6 0x1fc18e815105ee030c2808069072902d670988b7016a1be437789a704d617140b3829f032602540b1839b01420de411485170a1a13a411880871cc606fa0b3c01d14c204b44628c8117d631bc19f847119723334030870b0f3e375409780b700960bbc4278d85050e37a46cc8111116e0d843bd81b51be20b6c18d826104960fb472982f9124e2ffc0b386830376285c0fb89f3098e179c375837705ba054436181fe816b33dc4ed8a611c261cac4e28167053e025439185ff016a0b8a0ffc07f0535059e637801d109e2ffc34181bb02ce142c51341f9946e0cc40ad41ef86fe0fbc485813d12be13fc51f84c7052a13ac10484c5076612ea0ebc5eb02a1059e6f4801d06c237542388beb025e32e405b804b199a018438582ef0f3e09440cd8d8506960eac6f88407116e394c16d831b04c20fb41638a61190236640fb85e706ee05442f581d7053501a60b38152807b0d7c01e806882731fd453085cd0f96166406d85c90272133434082d311ce1ff2005cccd08e2002a06aca6105a6286c06a401d803a218442f89e90309060e2d3818283a337c40dfca371112056a0ceca3702b5060e16388b70105056e72984b5082505460d68e53096a06740a8415993b6068a01dce53096a106c20c803a82a31034205842a82830734112412985521a6418b82e904ea12d4206410586960eaa066c38b0369031e13285b504c502fe2f38150810728dc20d803a803b298400e8861019a020a01dc317081a00ea024c67d0671007621b80490a420074530884f111a298450d85530dd604a409282d3138a11fc4c986bf049217fc4938859087e173444988c5099a16ec4a4893b10c61b0c0df83d30b4a015c1108375011a08440e8401d8bfe298450d80cd10c20074447812d04d61b1445086ad06ae050c3bf8720803b29840248521017e286c2ff892710b210fc427850d0a2e276c2e685ab0f12224c46281f50b76252449d886302861b0c39080c705121f743eb8041096e00744d387870a25007649d8949023e13b453783d30656097447c821106ba0d6c41e81cd003a0e9c0f7823b04420e0c43b89b281e314ec573858e809317fc0788049019f2984441843f0882249c4a18a6114361fb447281f9019e050c2ee8104819f298421f89db0b9a050c1b88647018e16442fa82890aea0564151843d010a09bc06786f910ee1cd4000849281e317fc5308a11111a1734078892710c215cc4bc838d0257287c171893b1292249c2e6834f118200b40a0865108d6191c3ee87d7084e1ff41698791077d03c653085cd069e0dfc446804907de249c066886105f6087c07887d70cfe191a078ca610b9a09b450881f5069e276c3b381730bc6025c41f839d11e20b9c3da83430286088c0ad864702b203c43ee84271405048e091812b0b5101260248a6114220ffc0ff8765118101262ff8048817f14941fe40498092276c0d1404990c60d3c530888d118a0b9405f8a1113b601241a78a61111a2314172837f073a025c43080cd0282087a024c8c107ea21641da87670282252449d8667045e1bac50180970cc61944019897f143e108c217872100921cc43ee80570ea20dd40c14299891e0a8414c435589060d741aa443d85461fcc37f4423853a1972209c7431cf21a642098422822f12ec08b8a408857100c73c833705d1108e19b840305d1034e06988c0883b1074530427984f2298209bc1370156053220ec82311ea1a3216bc2af009a0b5a209ce7f0855103e73e8448881b39f4215440b9cae17ba128cd8f04a10cde7428336862f3a1418b44039d0a18721f6c6070825098e1318412878f110c209426584c619a20f0c1e10ad904260848264857704246ef41d383a60aea168c7e1078d042e28f810a82c71bcc4bd402985a200a204cc94d013105063b38140802300440b14087810e11ec0b443ad88fe0caa1c7c92d138a14f2023c14f0922011a136ca6114362072117c86114c2249c46085c505f507e61178a60821710341d640cd94c2286c44587188153147c14f80cd015209b40fc810a8667180c19940278de6009c1c741238e4a048c2d443db85fa148c23b816f081e1e6a1e3c40b0b5d0ee63c583d4832f1dd40cb407580ea01821d6c2ff0e0d044e72984b502250ea629286f483f72fac5ff868303f505be291816e873f1734342439983c233521c5c3650ef50d3e377847483a320f41cf412b95ce1bf2091c123025607421a4c27b000a061a19dc47109650cd600c80210da62aac230431f853a1b82180c27b02da06a2176c8db13f501de13d807685b702dc20142b586c2066a0c9c6f90de6064a054c38b015104d672b85ef083a04d2037c75300dd0ab614f855e83b32fac0ec428d97d60b6a12ac2d9097908fe65c8779149208e4176422f8a9e088a0eccbff0d0600a20ebc3cb1929044665c85a7080e37f46ff87791be223ec0e78ddd04b204420e8c2230c261764300889d07d104d673e8134837711c46668cb917d60d2451d41ad9cb210720d1c9c90dbe26ea0cec4b5083505be13d82ac80c304bc0304035806a29843804149845e1ffa0a2ce7d1cae399c09ac41b035902fe508875d145a0e3204cca290ba5024644c864a807709d4174403590c600d4530843d07be09fc0b68a1b10b2218401f803b0a3e145c28684cf053a09c430d8135029221e41dc80990dd6) (ReplayFast.packedGroup 6 0x258c4d44037806e1f6c2ff8a61124e286c1ec88e30f5100de13d803707be021201bca6114361734493827b003a05ec23b85ff13b60bfc023804114c217fc00e87cb027e00da020c721073e1b4406d80410d820b4c07b81a114ca26ac41181430e961afc246404794c211bc446808a807b015c262403794362234095834f11821d9c5014029860600142df4027924e220c48b402381a6282c446876f1405007600e8a61111a282c5168a0311b500764278a61004e008c52b801d06de15f401e87730eea218c01b84e6803b008c5308a57003a1dcc3ba88c0803b37540118a6110b20d846c28d99003a32e466680ab0e1611c45f580990d062ffc01484b30ef606d409780b700960bbc143869b1bd237c420b82db0b0a09341e3888d118a218c013833519ee0a7418f8a3b0c8a0d140d781f713b62a241a98e630bce0b9c2b0834102520cc43da882e807b009c38d84ef066a223442c88c510c601441a2835305be0de403b4037804e022415586e1068a0fdc0288867031e276c2428495037a140c1d281150079008e5308047004600dc013829c806f009c42c800505e20cd43708345087e182c493888d1416089c0cb875b10c6134426988c5071a24ec3df8645082a00dc513857e806f00dc01987b70bc1008e53080470046218442f84ac80472984505804710b2009c19a802307de0bf4493888d00920154013829c80ab1b842308055035e160c00189db00660b9c375818906221b044c281911181011e013829d14c20b3413d816d04e2011c06280c9004e13bc04a83f7087e03ea023cdd51b0a2fac097801d197202dc0258cf701ae11c46668027053a02ac385879f050e05b41668e1303b60b6c2c2824d14c2026421f885904b237a408281f70dc20f1c1b08df10bce023c2038561068202d473180471536075a05ac2a902b502665f5809913f102ae5f581df01330564637404985fa009c4e4829d0e260152013c84f009229840138a0b10c2217c446837c811f36646f48d8508e233343cf81c5010101a62d384071bfa37fc3bc8df111f6073c19181b4804f009c0248a6110c2217c25640278092009c0248a61141609ec00e890b0bb6271437989db10c62984493885f10c20c2c21b860b07f601c450f8069023a1b140f7848c80d32984493811f13b62304530888d07de04642e285e30622210404b86eb031a0f4c02b88f100d1009e2ed89c514c2249c379811f10be21843058197111a282c03882e3143e289c01381fd045e11944af811c80c307cc0e584c5083a09e42d44049886e0124530843f009229842bb801d08e232e46668beb00c21c2c67b879f025e02dc02582ef109e3614125836110b236643bd81031baa06d41b98c8118de1a6c2208bff037607dc2f485f30d061484487890705b60c6c13080c71ca60be44418a0b11ca048c1678331083202640ad8e63011e0c5409b408f94c2220c47289070d36249c42f8859109e218c23f89c51382269c04786eb0392239c46683b8811f0f4c02d82cb011e14142cf82a3023622cc29840a79b3236146f48c8117d631bc1b08471199a32e45ff8683037611cc0fb81f3039602fa040cde9014d01267298de919022fac637833f003a11c40978cb9016e012c66680610e160bbc16d831b19ee1e7c130836114c2375442788591b0a366412582870ef604441f681b505f237c404080ab14c2020444688c51416295c493885f10c2216413d89db120e243c05a86f9134e09ac4de88050d0e058415186eb009219d41f480330cf6167c39386c10432023c4c240b594c2020444688c513b6213c6ea886319ee13b405a829f1432025411483cd0786146c28880e3022d02d600e872b138a047c48789070a86289c52b8de906c2276c4278d8508e232e46668beb00c21c2c3cf88591b321dec0da8df1025e02dc02582ef050e0b6c18d826104960fb47298c8118de0cfc08882f917fe11b40dd842503ee05842f388c10ac21b1401d848d07960cc2055ce13116e00ec053c88906ee021e11f86dc810337a46ea801d06c2213c6c28471197233345f580610e1633dc3cf88591b321dec0da8df1025e02dc02582ef050e0b6c18d826104960fb47298c8118de0cfc530811105f2217c4308863016a37a46ea801d06c2213c6c28471197233345f580610e1633dc3cf88591b321dec0da8df1025e02dc02582ef050e0b6c18d826104960fb47298c8118de0cfc530811105f2217c13d8441010214845ff81bb03ee179c2b080a70df209ac4028277029a090c15080d1015613043518a6b1cc6021c0fc40a79bd2375400e836113b6213c6c28471197233345f580610e1633dc3cf88591b321dec0da8df1190231bc19f812f016e012c177828714c204442208bff037607dc2f3856106fe282c1f7890b05b60c6c130824b07da394c17c892704f6218c39584ed138a030c362848d03de0d5c2c0816303e6072c03f84c5014e1b0a0b1c6831bd200741b0884f1b0a11c465c8ccd17d60184385879f0ef606d46f88c81063a05444fb82f70a160f2a061c01d0e5627144ed84ed023e37a46ea8361109e36142388cb9199a2fac030870b0f3e21646cc877b036a37c46408c6f067e04bc05b804b05de0a1c5308111037607dc2f385610d06243c48582db0636098412583ed1ca60be4493886110c623042e284c703ea1bac16e83d30596)))) (q (q (ReplayFast.packedGroup 6 0x37a46ea82af10b21c2c6cc879f00ba0a1c3bd88b7078e06d41a080291be22224348882e8083394c008818b015a0bfc530888d1416003c5008a2d13fa02d47098471199a37541b08245197211bc4e4858708222ffc731884f009a22fc3578d85016e37a4003804b017e33dc133828110b2035c15182af1b3202ec39c86df0e160dec1b3879f078e12c402e877b008102fe3ba88c0816b062c12280cb0eea2302007c18b001e004c28f868e816304f44e48962815b11dc0d840ab85ae194a04ccd8506c2001c32d409182420aca03bc28508fe00fc350407391da23bc2d4406f94da02b423d81a480db147c2f2405780ae002c2fe87fa80af03fc005405387e6060a022cde900b9004600880530a422184022885e80a7014c153801080ab09241a2870f06521bac23f81b280a7014c48688b880a7004449586bd02ea0b0400880c105fa0f741eb40358626070a008c0110ec60612016c4f30736134c1a34011806a276c02a8cf700e6384c6408a0d069e0d8405a8c6f007e02fc6f48863109e2164430885f118236146cc83a90776014c121865b143e289c03b8bff0c2a00b4157820b0292035c4f8809914c2171c21c8097002211fc4e289c1134e394c6ea82d1033602ac1e388b7058e01b40ba817910ee0d34299883f01ea245c1c388f5065222bc3f5835f0aa6015c058842c80db394c23f803f04fe276c1e8810d00da04f41ab85a90e960d94246877b0d7e24bc0da882f03a1004601a834f118221841d48055016a02fc121807714c210e404b89db141a00b404c88591b32213c6c28cf719022ffc157814901ae27c4637820b10be0d84039865b00a6218c6f4803f04fe384c18a8e5313e60b4c2d4800306ca1dec0818263058e375402e81b5116e37c4048827f12ea25fc289896b027a1bac0d4821b002201bc26f833c8123398c51b815b111237f46ff88bd15360edc086809108f611f40a0409990c600fc13f851f08ee05ec27b87e9135226c40f88267027a11bc15186cd0131030e4d58098817f0d3c3ac8767118102d601a834f141a276c36f86b313922304078802d14c210e417a80970e820d9c39f848c8163142415b4055941a0d3c02a88c0815737a42d384070ef229246f881eb019902a64658de8814f15a4052c6eb0311028601f827f0fe6276c37981a100da04f4533835704461d2c15e40998e961ccc15f8a928123027c04e887881171d042d04089816601d614f809501420fdc03b8229014a0e1403a4087853e10d2040c385097101de059829f073616b203ac0e30d2501863a2873680bb3754143877b1baa1084203405392f2205a028c37306c6105a024c27b02f60ae42af403d824e1292011c00b14c2220c493801d0122147c21f85ff00a2035409c8125007a02a4011403d8016298450d88e5003a148c18389db08ee042c53a8049007a17d2024ca610b9a002c02482230f0a0f02028c01d13510126530800b028613e41b582d08047298450d800b124e220c2ff8a97019e19f42cc400b94c2002c4708022806f37546cc8d850ef606d46f885f3010e1582018c6eb0d0d008e01b829f003a216417f803108be02541fb8022806f00dc0058a6111c2014a01bc04914c217fc49388e3006e298450586cf0bfe249c471817f003a26b4332848d00a21b14460404980162984470804914c2014e00e885909160bfc14e888d0fa90126530800b11c2002c530805d14ae394c6f488591b3211c43418bff17d604bc03a821318de0784666839905de32e40fd833b0ace014c18d80bb06c227e46ea82b507da12d403b8cf70376044418482f9036a37c40248de91baa21641b08d9900ba31bc5ff8beb0d0633341cc8cb903f60cec4fc800b14c222345058a5700ee33dc0dd8309036a37c4238812f00ea084c0f082ef0ace014c18d80bb056a0fb4729811105f200744628927190205bc1ed83cf1cc6018415885e70ac200a418e8d85109d0126709884f116e0124053813480ef1dcc3ba88c080933204637804880bb002c530870080ab04643b3871c80830b1c020405194c2249c505817710460c42020c8b7036a0102027ce630051011e513844a808b28341a789790e3901066f8888900530aa472984b50289002e00e800b0a3d008e01186c30979008e022863e8017002c5308a2d0045002e005802880630074156829f000a09ca014c01d053e05ec014400b803a002c14e83490abd002e005803114c100f615183bc806f282c38287030e120f643e640319416199436f89db139217fc49388e30f5227cc3a08177091a1b14460400b803a010422d8a61006e042c73182ff13b609ec0bd85ff09aa1304505888d10b229ac46286c3001600143f986f3109e00f414a82030bc212ec01884dc807b2984493801d08ee0bfc26684c702a61bac1e9803c801712d46f48beb025e1a0c5ff807504261ffc0058471199a32e438582ef0636076425982611baa298442c8d9907460f1c7298361190231bc49384d5111a282c462806107020c240da8df1082e0be434a828d003a33dc09f884f1c26029c04088b7008d012644483771bfa37fc3bc85e711f6073c15840478816107c15484290226103c179404194c2249c01b801d021609ec0bd847705fe22342378a0b0116017424482950dd61a3400e84770082231409e84eb0402069c02784e5098602c2020c6eb003a) (ReplayFast.packedGroup 6 0x2142a2822b0a2e08dc03740679902082c12c802103ee054403386f902ea05e418a811f138a03b4461843f01d20fe46f4834d042a0a642f384830721019e002801d006632e45308dd51416127c6c283dd1c2600240018cf710b236641b08013199a11c45ff804d016e012c06b89f103360484385879f0ef606d402888b71ca6026406382c7041600840a8806701ca0364609847280cf09f444689cd04e209a425f80ed118610fc10283f9041e1fc2032c29d094d018e25f806189c607341c9402f86c236646c28cf71972013405b804b01ae27c40cd8471199a007404c800907ba384c7298e6302b231bc090870b0f3e1dec06381b5058e014445b8a3702b600841058c8102da0a742db80e501b20902010c3611b323614238879f0ef606d465c8259011e07dc2bb84aa803300145308a0b0026217c001801d07ba24a444682a5011210cc4a189170cc2197c08d4013945a236c1c640038c2e29844468929000a282c00e83dd122e24ec430885f07f600bc0b98071042e004c05f8a1f0006007400c8021066a023425e825702b20c2c05040038006092418f82230b221f8c20089db00c1000e530888d12520014505801d07ba218442f83fb005e05cc121891707f201c442c886315020d1402b896f0d820da400182210d86063c02d8a8905920c845338877034901864da81c10ff9015e24f89650a261bac1d6402f841a2302013c41b035a102c2068e7908060cdc1744017924e1f242b4401586be0d6400a4005800a00f400589430bfe009c530400594c2147c0028017005e09ca00bc51f04fa0014134817a800b147c0028873002e099c0bd404981720202019c0110045005e129803304fa0a8c23b803f0dbe276c1b3804909be00cc05e80b91392298450580470c36223400b8a9108d21bac41c864d031226344c785d111fa2494284880c809303ac42a86cb00c100ce13e80330546147c036817b03e211dc01f80b9015a1e5c0518305051e0bac4ed8a6102d6223402b805b0dd6258c07980c280672984017c24f04ae096c151851f005e207c3e8402f8016061c0cb8a0b0c2e2234017883708ee04f4050820d0d762302017c6f30c2e27241b3814b0516230200ac4bb050a02bc0314013941628b4048400d939201da004ca610012002c34d803d087d00260048a610d36012400688590012213c530888d141622a452b88630b2e09ec64a8c930e9e1d540e58013002a29840088009111a22a464a8c930eaa1d3c50580130042127403f813d017d00560f58409068a0b640c486eb006615a4161835110ce136c0cc86270b3e0a8c0b24013923e2494213400d920229844468a611416004464a8c93001a20944e389dd093a0624204400d94c2218c50583dd001a3254649802106b21024052870e801b2984505801103d601fc24e813d017d0026004800d0026005403c8a388013218c4278073001201cc42788630022298413d81e7192a324c0f6872d1122220c484890300ca29844418891048a00bc1fb821d05be019c05381ea80cb02d4010824700f601fc41180c9141e0314360806514ca082205ac1e7192a324c0f681eb08120b6433d8425012e0e841ce83b1104211f4058400994c200f449380490dde21642cb81e7192a324c3a781ed0eaa072c4628009118a249c64a8c930e9e1d54392872d141e02d42e5863b0c4a088c1c78893104614fc0be894914dd0026004801112a900260f58409068a1b0c2e5805b0f661bac4e280090b61032601081cb03e6018a062c4e509c602c2053c88305b2224427940098dde00fc2c6800913be13b4073856907c20f8c4bb80ef132e07a2039c03d10c2298409688c10b8a217c24d8927122e03144278863192a324c3a78755045e029c03989490f7503161fc8a61124e218c42c8c9519261d3c3aa844f00e602d44a487ba816b165c26381f50dd601fc02d86c2814f131c0fa86eb0be201fa024c59702f609ec01f801114c2072c0f98049016a298464a8c93004210245058359125211dc17f80a6809301fc0248a0f00c502fe411879912c9029e4468557014d02d617f80b50d16213a05ac59702f600fc530807f14160122023c9e3008d02c61f581c680d33754530823900d102ae2f5815081231db4501403d854e00f202bc03f009327cc1ab8479051d00f6005801d0122148451580570c0202c4024810b054602ac01e40b18122002c33d85d907a9015e005809100ae19ec2ec83d480af002c515801d0122148408589db13b229d402b40ab82161fb2048c0910aaa0072048c3f105fa0f1202ec471197233dc2fd80d717fe02ac1d1404188e2333465c804d016e012c048400f94c2062c0088041019622347098cf71416091447089fd016217ec5ff80ad06c202fc140800f090e116c73188bf00b9003e008818b048a298402080cb111a282c4fe88e1016202b405f828106c217ec5ff8a011c2633dc0078455016a22fc02e40bf88ae117c007404194c21c7c12280be801f0bfc53080411416223400789fd048a02fa020c18b05fe29844468a0b001e28040568041016b398c0ae89351392055a058c4d902be125a020c01103160bfc530888d1416003c5008a2d0bf62ffc67b88bf008202b44fe80b51c260d84233884f00ba0cd418f8133068a297c058405d9972013405b804b08e2333420280d7063636141268a610cca)) (q (ReplayFast.packedGroup 6 0x7437c869b1bd232e467b86df18de0a5c05b80150a5e2ffc090805f008200ac1308ccd0e1600246c2824b0032003467b801519721b7c637801d0df214bc5ff8121005601046c2824b1ca6298434d8de9052e02dc02f8261001233340ee8805059a144428d82911902082c12c834b0212031c42c8d9903ee0fbc17e804505760be46f883611ca6298434d8de9096a375400285e7010600ec731833105ca00ba00cce1310b20d846cc877b0206031c02282c7116e00ec6ea81b5003237c4105888919020c7c012402f86aa05a200ac001002a2234530402d878e16d4192402b999a0db2013c13b04bd008e21d8e6280432984446886110be282c1be4005800a00da00fc005011d00660028020802b28b41764013801a1272008c05f017500360088022800b00440114003836a04143bd825907ce3662000c00502b2218c0028003027a00741428859001a004c42c800d000a2984505801d00021d1c1cd80188027209c29786f30f650036530888d000a282c0008a03109e361400e800718de00cc5168bff0082093400a805b0dd6276c1428003027a1ec401f8dd51b320d844f8819b003e398c3a38de9078e00345308a0b0002001400f8bff111a005402d86eb13b6280c427801d00660a14001813d145a1ec401f8dd512520f8c19081070632062403e828f033e10241008209005e006408784e3046226d416f80b10b15003602a8027001a1a8424a8485058a11f400986f9040206a414184c3018a074a013cdd518de00cc5ff80411b0a36644f8819b19723334090870b08e200741428a611ca632041058009007a0f240348e1309660be445b877b146e06d40ad8df10042222467b84b10616299c0cf401f94c2223400a805b0dd600cc0028a0b003a0a14001813d091e120c016801f12520f8411e401f800a000400a849114c2223402d86eb13b6282c501884f003a00cc1428003027a1ec401f897512fe25ac23f8827033e1be402c825f0919006643b8048802b001400e885914c2223450580011406213c6cc809906c2218c6c28033145a32e46378297016e012c666803f050a000c09e8dd51ca61d1c6f48019000a000c00a895f0df21caa00cc1a1035211f423d801919020c2c67b803d0112002406b8e1317fe08b44f8820b0e16066c034825900420f1c17c88b703ee179c00f4019850a04f43d8869f03aa0d6416c86c30dae0c3c0628292802b001442c886314c2282c000884f003a00cc1428003027a1ec43a3801514c222340028a0b00250056100820901d2130c26084e509c608c41a28867002a007401f82d50d8602c423d828f1042024c43b4015897600e4015847f0df21caa009c01d124e01f2000c84f007a298421f8361000a0074019802d007a384c0048285000604f400987b108e233346c28007007e31bc5308dd51ca632e46f4801517fe0104090824d0e16000442c83970e7236643cf819b008a0f1c17c88b700320d846cc8d85199a31bc090870b08e21e7c3bd81b51be2002400e803f06b2292402188890836009c20c85eb081a179c20181f705d2096419b820b1cf232043a18301037210c47314019803232041058259004207dc2f3801f10f2067c37c847f0e5500060008003032a1dd4460400190b2394c01e8e131bd23614002801d000e31bc0198013002a2ffc020824d1baa0d846cc89f103360f1c1638cb9199a0484385800908e2000c09e8a61111a33dc03280470f3e3204022820b116e096401081f70bce018400e804910ee00040ba830d007e0c54430847f08ba15a4194892909ad018600e803f050a06840d485b708fa0a840b880aa805b1434035401f9ca61064002815b007a384c73182990302054200cc69f06010056002801d00920a14059829f012a021c12a802c802729845058012800729840018a0b0025000e002801f08fe00745308a0b093e00fc00c803300062234431886110be039c19483fb06be0d6c1ae80150976139427181cd097a08ac04b86cb0df60cca00fc019000a007c530888d1416144c316801910c225bc038401f8de626ea00cc061003e0062030c863006600145308a0b093e011c00e803f00060184002801d007e1c3c408832706b6005423e806280c30ca437580fc808f001400e835b06ba005425f84e500c1007e002801d017a02e4351861b007a00cc0018a611416127c446803f0b72137c18683830a820b84375896308fe0ca41af835b06ba005427284e3039a051c2ac8927122d006667b803d1c2600240198471199a001400e8a611416127c6c280071baa394c65c8e630032001400e8065000a0074019827d00062984505849f0172056400f803f02da021425f84d112aa005420a84df061a293419683af0da900666408159046a31bc025829701ae08b4126870b0f3e092c14388591b3200641b0877b0166031c0da8bff058e014410588b70042067200ccd8519ee32e411a804b01ae11c46668009052e08b4385879f050e092c00e8007049a00f47098e531b320d843bd80c7036a0b1c02888b7146e056c010820b087e01d45ff4003800a298450580130066375424f800310b200645ff802f06c236646c28cf71972013405b804b01ae27c40cd8471199a007404c886304fa00241ee8e13111a0f8c54083e11ca605640238c6f02421c2c3cf877b018e06d41638051116e019c0b6814f053a) (q (ReplayFast.packedGroup 5 0x1442c8487001600646f48001001a32e42fd8bff009a02dc67b848b055e00446ea85791b323204666805d005a394c01580d7091212044278463001e3614080800701960a440228df11c2622dc17c8025111205a454d83e30995002e0058004801f002413e845f08c609ba005ca2d13b6122c24386c9026217dc00f400590b20024427886314c2282c430885f001600540028003136226a44d68007001e0d7c1ac834501f212ec014824700261b4c046813d0d96079424681550041003e5308015141600245308477124e00c42b440078012003413e84ea800b394c00180090002003414a8a61001600745058dd51b32213c04c8863197209f467b85fb136226b4007802717fe384c02680b70096035c003802d058e00bc0158101000a22dc00b800900f201ec13e86430f5a0c7c19780df01ba293200bc017003608cc01f817b08ee04ec1c4810d05a206ac32780a903c6022c6f8848d072a24bc4448022802f282c00b402f801200042fd8bff055e0c7c00b4029853a1182013c0090182032c1ee8034803f28b400f4021936226a44d689690d9a06dc246401f87ca007a00bc00908ee223403d8345002d00060008020804b0004027400f8002003a011c0010051007e00089fa803b0004454401980021a6a00ac00114ad002e00088e080130004005869b14c1001e6c28206800b014453040038002000c142801c8007000c530888d10c2217c1fd860e8007298450584b50032003465c8cf7002a276c00e85891376068c34d8d8510c611fc01f8c6f1bd2001c14b80b70096035c1268e5306c2000c52480e706b20f7449488590ad2384c6ea8d990dd62234430854314ae217c4f884c703361174029815d00ad000e00a89db003216240d18863137611fc00e803f1ca636140038cf7001a32e46378297016e012c06b824d14c21a6c6f48a0b096a0d84017801513b600642c483610346218c4dd847f003a00fc7298d85000e33dc0068cb918de0a5c05b804b01ae0934530869b1bd212d40048ccd06be12ec01282a3053a0a7c6408bff045a082c6ea870b0056000c14380511be20f1c17c801f13b616246c2801d000e003400a8cb9034631bc14b80b70096035c1268a610d3637a46ea8009053a3204116802b050e0f1c14f8bff0416000c02882f9054626ec01f847f096a333401387370a56223400284f1125e020a00fc34515361b4c04685f30d960794041803b116a167c7318023003e026c709402f8ad20ca46ea86eb07ba24a442c8e131b322234430854314ae217c4f8807d098e066c275845d00ae264c0ae882f00a5009625d822b0a06027404f819e8033213c0068e5314c2) (ReplayFast.packedGroup 1 0x222345304001800600240038009000a000413e845f08c60384134400794c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808a40800080000008000a0000000004000100090a00008a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808a40800080000008000a0000000004000100090a00008a4200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808a40800080000008000a0000000004000100090a00008a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 59, 77, 79, 84, 87, 100, 118, 157, 159, 175, 203, 219, 226, 229, 231, 235, 243, 250] 0x40808a40800080000008000a0000000004000100090a00008a4200000000000 hsat ?_ (by rfl)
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
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 59 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j20.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j19.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j21.mpr trivial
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
    exact (j8.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1578fe)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d432863) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x17a2744a81d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc56831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1cc31833) (leaf 0x11b806))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x5d03a)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0xde1ac2582b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844e899) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3544a855)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62ec59893) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21dc39857) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2ac4682d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f636c6585b)) (.fork (leaf 0x1b62744d893) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xea1941a825)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da39471865)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x15626c45883) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21d439865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x105145) (leaf 0x1d239454869)) (.fork (leaf 0x1762bc568ab) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x13225c4a889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x15222414809)) (.fork (leaf 0x1722dc4c839) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235c63857)) (.fork (leaf 0x340580a012223846010) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ea2f45a895) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0xcf597242))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2ac5382f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746689d)) (.fork (leaf 0x17a2744d895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x20230440841)) (.fork (leaf 0x1822f45d89d) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2bb)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ca19422825) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ce394718a3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469893)) (.fork (leaf 0x19226444809) (leaf 0x12581a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e22c457831) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61cc31833) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1622a452889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3a473867)) (.fork (leaf 0x15629451883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16224447889) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc2b837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1622bc5588f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1622bc1882f)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433829) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x14227c4e891) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1aa34c62895)) (.fork (leaf 0x19a2b44888d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de3446788f)) (.fork (leaf 0xea1cc2a835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23bc738af)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1b22844c889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0xde19c2782f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1be35c63857)) (.fork (leaf 0x1a626c49883) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x2023f460881)) (.fork (leaf 0x16e2cc53897) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e234467891)) (.fork (leaf 0x1021fc3785f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1e634c59873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744a81d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xba16c2a853)) (.fork (leaf 0x1822f45a89d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2b3)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca1d436865) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x202384688a1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x13224444809) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822c457891) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da374668cb)) (.fork (leaf 0x1e61dc39863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15229c52889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca35462845)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1c22844e891) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128820))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1dc39857) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1da2f4568a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b62744d81b) (leaf 0x130830))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b235469895)) (.fork (leaf 0x19a2744688b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762d459893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x1762b45582b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1422644a889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c53867)) (.fork (leaf 0x1ca29451825) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c69857)) (.fork (leaf 0x1a625449883) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023fc7e881)) (.fork (leaf 0x1722dc53897) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021f43a85d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x106605262))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc33863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e639471863)) (.fork (leaf 0x14227c4b88f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x15623445883) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1d22c454889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1b235464859)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45b839) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1c62ac51883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1a224446889) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d44a835) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1622bc5382f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1b435863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e2444788b) (leaf 0x12781e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x112a23)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1131ab) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x17627c4e89b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x10615d) (leaf 0x1422741081d)) (.fork (leaf 0x17e2ec5983b) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1021c437831) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x16a2644a893) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x85)) (.fork (leaf 0x16e29c4b837) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c234466891)) (.fork (leaf 0x2022043e861) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1b23542c855)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18c7112ae)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca19431845) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846f8a1)) (.fork (leaf 0x17a2744681d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae35469853)) (.fork (leaf 0x18624c41803) (leaf 0x124898))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e61d439853) (leaf 0xb8569236))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1d239c72869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744c895) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x7506a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744c821) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3544a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1111b3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21dc33857) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1622b45282d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b62744d88b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x620bc1682b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1bc33847) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3a472865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1141d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1762b4558a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1722644b889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d232463889)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c4b857)) (.fork (leaf 0x13625449883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ea2d44a835) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x102a03) (leaf 0x122894))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a26c4681d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(bitC h 40 1 3 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bf)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x11e23445883) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822c456891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3446688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d22a452889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23646a859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11620c05803)) (.fork (leaf 0x1822e45b8a9) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b435865) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c63867)) (.fork (leaf 0x15629c51883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b235c69897)) (.fork (leaf 0x14224446889) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x110a1f)) (.fork (leaf 0x1722d452895) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee19c2b837) (leaf 0x121812))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63d479873)) (.fork (leaf 0x1622bc5582f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746a89d)) (.fork (leaf 0x17627c4d81b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21e434867) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da39452865)) (.fork (leaf 0x1c22844f89d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x19a2744680d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d432855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x109147) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10f1ab) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2744d893) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x10413f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023e460881)) (.fork (leaf 0x17e2dc53837) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x123896))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422744681d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2d45689d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b7)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca1d432845) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635469853)) (.fork (leaf 0x19224444809) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1e22c457891) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xe618c29833) (leaf 0xba56d236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1722a453889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3a473867)) (.fork (leaf 0x1c22844e821) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x12223c46889) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1cc33857) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b627c4d893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1f62ec5583b) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c632c61883)) (.fork (leaf 0xd219c32849) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239462865)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba35469855)) (.fork (leaf 0x15a2744888d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1cc32855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63746d85b)) (.fork (leaf 0x1b22644a889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ae34c63857)) (.fork (leaf 0x1a625c49883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x2023fc70881)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c64851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17a2844e895) (leaf 0x107607262))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x15623c45883) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1101b1) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f23a472869)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f23646a859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12222408809)) (.fork (leaf 0x1722dc54839) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21bc35867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be3646b857)) (.fork (leaf 0x1a228448889) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d452895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43b839) (leaf 0xce595242))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1de2c45788f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546685d)) (.fork (leaf 0x1422744d895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1722dc1c837)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1822844f891) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235462895)) (.fork (leaf 0x15e27c4888f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1d42a835) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13e2744d81b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1d439863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a893) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x12622c41803) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622bc568a9) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744a88d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda19431845) (leaf 0xda1ac32863)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x18bf102ae)) (leaf 0x1822fc5789f)) (.fork (leaf 0xca18c22825) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x14624c41803) (leaf 0x124818))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822c4578a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x16a2744c895) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ca354648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844e899) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1aa3144a855)) (.fork (leaf 0x15e27c4788b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1da2b45582d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1762744d88b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762cc5589b) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18e31461883)) (.fork (leaf 0xde19c23827) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x10f1d3)) (.fork (leaf 0x1962ac45883) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2d459893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d439855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x109145) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15e2b45588b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1101d9)) (.fork (leaf 0x1422644b889) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x19222424809)) (.fork (leaf 0x1f22e45b839) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b232463889)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ee3646b857)) (.fork (leaf 0x12e25449883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2944a835) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x122814))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ba2744d895) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea1942a845)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bd)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ce39471863)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1922a444809) (leaf 0x12589a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61cc29833) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722a452889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc5a839) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x16629451883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1a224447889) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x17a2e45a835) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1de2c4578ab) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x720dc1a833)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1822844f89d) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea35469855)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762dc59893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x101147) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b22e44c889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11a804))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1a62cc49883) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x2023e470881)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc2f83f) (leaf 0x123816))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822f45689d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b5)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1b432845) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469893)) (.fork (leaf 0x15224444809) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c457831) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3346588d)) (.fork (leaf 0x1e61dc39833) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1622a453889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b235c64859)) (.fork (leaf 0x1aa2744a815) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b8b5) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14227448821) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19e27c4780f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ea2d459895) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc39837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2b45282d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4d893) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d2394628a5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1b235469855)) (.fork (leaf 0x19a2b44688b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3946686d)) (.fork (leaf 0x1762bc558a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1722644a889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45a899) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232462889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c63867)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625c49883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2023fc78881)) (.fork (leaf 0x1722dc53837) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021f43685d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e29c4782f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1c237c6789f)) (.fork (leaf 0x1422744a88d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2ec5689d) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1be2844f897) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c69893)) (.fork (leaf 0x19623445883) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3545a875)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1d22e454889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x18620c21803)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c71867)) (.fork (leaf 0x1c62cc51883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x16228448889) (leaf 0x129822))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ea2e45a835) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43b869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1de2fc588af) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce19431843) (leaf 0xee1cc1b833)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1b43584b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c22844f899) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e2444788b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2cc51833) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d432855) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1622b45582d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466891)) (.fork (leaf 0x2022043c841) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x10a163) (leaf 0x20238440861)) (.fork (leaf 0x17a2b44e83d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18ff1862e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca19431825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b6354698c3)) (.fork (leaf 0x18628c41803) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622bc54831) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a32c6288d)) (.fork (leaf 0xee1cc31833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ce2dc53827) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x79072)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844e891) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2cc52895) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc2b837) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17a2c45682d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762cc5583b) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12681c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be344678c7)) (.fork (leaf 0xfa1d439865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762b45588b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1be3746d85b)) (.fork (leaf 0x1b22644b889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1822e45a899) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c698c7)) (.fork (leaf 0x16625449883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c66851)) (.fork (leaf 0x104a07) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63cc71873)) (.fork (leaf 0x1de2bc5582f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619431843) (leaf 0xee19c2b847)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x63e)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x13623445883) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a472869)) (.fork (leaf 0x1722c454889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45b899) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c53867)) (.fork (leaf 0x1662ac51883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c69857)) (.fork (leaf 0x16224446889) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1141fb)) (.fork (leaf 0x1722d452835) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x121892))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746689d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xea1cc1a833)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(finish h)⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ca324628c3)) (.fork (leaf 0xf21a432849) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea394628a5)) (.fork (leaf 0x14227c4e821) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x13e2444788b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762dc59833) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c658c7)) (.fork (leaf 0xf21d432835) (leaf 0x11f80e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c678af)) (.fork (leaf 0x1121ab) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f636c698cb)) (.fork (leaf 0x13e2744d88b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b633c668cb)) (.fork (leaf 0x108a0f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee35c4b857)) (.fork (leaf 0x13a2644a893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x5)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x2022043e879) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee1cc2b853)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b9)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d432825) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ce394718c3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x15226444809) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1622bc48831) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c64869)) (.fork (leaf 0x1d22a453889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e2644b893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc5a899) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14e29451883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2e45a895) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622bc558a7) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17627c4d88b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1622b41882d)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c32829) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239452865)) (.fork (leaf 0x14227c4e899) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea354698c5)) (.fork (leaf 0x19a2744888d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62d459893) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1be3446784f)) (.fork (leaf 0xea1cc32835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc5582b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c6985b)) (.fork (leaf 0x1722844c889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1541a815)) (.fork (leaf 0x17a2ec5983b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac2782f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ae34c4b857)) (.fork (leaf 0x16626c49883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2dc598a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c234467891)) (.fork (leaf 0x1021fc3b83f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1e638c69873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb215c2a853)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33827) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1be27c4d897) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x19623c45883) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x103145) (leaf 0x1d239464869)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b23544c859)) (.fork (leaf 0x16e27c4b817) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1322240c809)) (.fork (leaf 0x1f22e45b899) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19231c62889)) (.fork (leaf 0xe21bc3584f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c63897)) (.fork (leaf 0x1a22c448889) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023f4768dd)) (.fork (leaf 0x17a2d452835) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e43a859) (leaf 0xced96242))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1de2c45782f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x131832))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1ac3184b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3646a895)) (.fork (leaf 0x19e27c4888f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1942a835) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x17a2b45588d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1f636c6589b)) (.fork (leaf 0x1762744d893) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x15a29416825)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b63346588b)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x5702e)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x14622c41803) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622bc56891) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13a2544681d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xea1cc32863)) (.fork (leaf 0x1822fc5d89f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x316c57d411585e2045201bc351006e0d5a128c62500de093631880c88343067c0d080c08487034c0b98144840b081406981e2812f068402d40938126025c060423f87ee0fd4060423b88a611645c84239970621144e48909161208da037c62500de188211bc949170508d63238649172508ce5418a7f14fa2a0406486410c862e4a117cf91150a3e4a116c999133e0322114c1dd175207820e6c4d10399083e70c820f1c35075e0eb8a7884472e0440387350fad08864c7898b0191086e3cf8b92842f2a1c5458b928427373c6f2420b9c32082c70d42118d0607e2106cc150c55081e4a88b8284032e141f581ff88ce07ca0fec237170107ee595867d0efa1e142cb80a703f32cac0b881f794e6314453b41f5970a11145fe844883e711145c240e59f7e03947e041f197b208da0f7caf7188e2bf20f6ceff1e2107ae7af80e31ec107967f081e483d327d40f3c2f30731071e0e38fea83cb071c7f441d994fe29f45c941d7964a2c745c941d5970208e45ea819483a721145c1416d96fe107420b816c83a32d2c592880f16cd073e2da8574839b068c24f41cb9136315444c41c79fca03b47f341c58e821cfc06241bb923606ea0e1c7d5188e1f6a0e0c621184a188a0dfc73d0e7203120decbf5073506ee48c80c4837306a411b41b791c2238c5c941b59c32083470d419b91a631544684199908a2c2451e419784722e02056c0ad1705065611a8b80831f1cd4595877c830b2cb43be41838d0603120b5c16b16fd06063d2816882ff235462888d882fb2bec62f8af682e3286c50e80c482d3239446f80c882cf14c4472889e82c725f40b1416585fe0c0406040ad815a25340b1c9810191057e4218a81147d02b65c18949015a25320add007202d041e0838e7c82b3041c73d4155820e39e20a7c1071ced03860708d92829303846c8413d81c2363a09dc0e11b1904e60708d8a81eb03d46c2413781ea360a09ac0f51b0104ce07a8d7e826303d46be40f781ee359a096c0f71ac904ae07b8d62825303dc6b0412781ee357a092c00b1aad048e06f8d0c8243037c685411f81be342208ec0df1a0d046e07e8cea8207040c66d411982063362082c1051999042e0828cca81f332f408580f9195d045e0858caa80eb2ddc03a411585ea0302089c63d0c7e2e4a088c841150221ca087ce8f10ba3a42083ce71000239ca080c16716fd03fe6718ce501f7162c5c140f79ab603746ae40f59af21a1c6bd40f39ad22efc6b540e19b0e03846c440f19a9635245dc8d268017002c69c8d468017043c07a80df1a1e0424680810719e2040c670810101e603dc07d80ff01e2002c80a901318e1002e0058c7e81e303c464640ff81fe325a07dc0fb194903de07b8cb481e703cc66241018202334a07ac0df021203f408181051a4634946898d0d19fa33fc67a8ced19b6333408880f901ea32b46578ca9193a015464d4111997a187465c410f81be042407e8d351a6e349c0868d1f1a1a33fc6758ce3175a3392086cd271a222edc689410b821632640678c9a821703d464e40df9a06037c682410981fa041c67740fd8212042c07e80f901ea32fc6608cb9195a32bc6548c9d00a6326a085c105199d04260818cdc820f041c082810119a1041e0818cde820b331c0018cc88207335406b8cd6820303cc07e8cc281e703dc0798cb281ef03ec07b8ca281f703fc07d8c9481ff03fc0809013202231ba080c00b18f903fe0788c8a81fb03cc07c8cb081e703dc0798ca081ef03ec07b8c9281f703ec07e9011201e31b207ec00b18f503ee0788c8881f303cc07a8c9e81e703dc0798c9081ef03dc07c900f201a31aa07cc00b18f103de0788c8681eb03cc64780f501ee402c8048c6681ef002c63a40f581e2320a079c0f301ea40348058c6881eb002c63b40f3990a03c65bd8c8080172ddc63940098012302c00540ef8012302400540ed8012301c00540e58012301400540e380122fec005400780122f840054005800a2e8c00340e1800a2e8400340df800a2e7c0034003800a2e74003400180022e6c00140dd80022e6400140d780022e5c00140cf80022e5400140c996fa2de45c740c796f62ddc5c640c596f22df45c540c196ee2dec5c440bf80162dc400440bd80162dbc00440bb96ca002a05ccb3f001502de502800a816b280c00540b390de001a058c86d000d02b643480068157219400340a9903a002a053c69b000d029634a800681471a4c00340a18d1e001a048c68d000d023e3448006811b194c001408b8ca2000a044c64f0005021e2d98006810b16c400340838b5e001a040c5ad000d01f62d5800680f3169c00340738b4a001a037c5a3000d01b62d0800680d7158c00140698aba001a033c559000d01962ab800680c31554003405f8aa6001a02cc54f000d015e2a6800680ab145c00140538a2a000a028c0070a260012027c0070a220012026c0070a1e0012025c0070a1a0012024c0070a160012023c0070a120012022c0030a0e0002021c0030a06000201ec00309fe000201dc479001100de15c8004806b09ec004402b81820002013c08f0009009604580048047022400240218106001200fc0550001007602880008037013c0004019809a001200bc02700010056002801d000d004e002801b000d00460028019000d003e000801500050036000800d0005) (q (ReplayFast.packedGroup 6 0x3b9477c43359d7a3b42099cebd1dad046608c81328667387c71a43019c3e38ea141c2831c110a5e6fa8e08852337d4707413982723792093c1271b810a3e6d38dc0851b049c6dd428b9b4e36ea143c285052e3882142c2830522382a141c283051e37da141c139051a379a000c00110ae236c4478830827304c41458dd08263049c09c8dbc824f04c40938da88423010c01e8210807311dc01c40f981f20c02085c0f91a7a042c1438d50826303e409882831a7d0396072828485fb039417e42f985f20bf2198cf8f1f390cbe7c68f9c865b3e3c7cd432b9f1a3e6a194cf751f050c9e7ba8f80864b3d0c0aa43239e463cd2190cf211e690c7e7918f32863b3c84799431b9dfe3c4a18ccedd1de10c5e76f8ef0862b3b7477943139dbe3bca188c10f1d91041e7208106861f390c083430d9c2e38aa185ce151c550c2670b8e2c860f37b4700400b80163772182c00b1bb50c0669e813081f30c0407c8d188603345469541239fde048a0a4cfed024504de7f78ff2823f3fb47f941038206371208bc1031b85002e081800b1b8d041608b8daa82070c0408f8149026e04140818d748603045c6d742ff822e36b2091cff10245071e7f181c6850b3f4c14242fd9fa20a12152cfcf05490bee7e682a481cb3ea407242f99f4e039213fcfa504fd0a267d1827e82b33e840ac41559ea205520a7cf4f029d07ae7a681eb05123d620f5c1eb1ec9043e746810e82773a2c09d41359d1204d2099ce850265041e729810682533944094411d9c9e047208cce4b02310a5e70382919be60a3e6f1828d9b9a0a2e6dc8139824e3692098cd4f0215049e143828b027204c46b68d4d024d0a2e6ca8d98850f34ec141cd151a5103fe65480fe82b7329c07f412382b6048c1418ffc8247048c802415b82b60a1c1418ffa850f048c80140e581ca3ef41438fb281cb03947e3427f84fe3eec1438fb084ff03947e2415982b23ee41438fae82b303947e1415582aa0a247ae415583d63da20a7c14f05123d6a0a7c1eb1ecd04f609e82891ead04f60f58f62821f04f40a7810f1d35053e1468ea8827b0a2c75b413b827604f40878e98827b0a34753413b85163ad209ac1350276043c74b413b851a3a9209ac28b1d6504ce0998135021e3a5209ac28d1d4504ce1458eb0820f041c09982971cc104ce1478e6e8253056409482971cbd04a61478e6c823b055408e82971cb904761478e6a8233053c08c82971cb504661478e68822f045c09e81051ae204d208bcd951b39042e085813b026604a46b7410b9b2a366a07fc11d04fe03fc08c810b022e0a42178cfb515723eda13dca170cce1cb415e40c381ba039c06142659e4a3c9c132827a85df0004440885710610bb65c18b0905410bae06b857b0ae9016e06b806300b50ba650089a7073d08d606b807f00b5025e06b8096846729f453f82350465038e0718993141507a606e80e90185074650081e8839f035c0e7400980120742088c00502210b9e3068c1b0c250b960a08bbb0285070e0e18b8085c7001c41042e1800220c2076c0ed16810b7e002887281df03bc27642dd8fae2e0216dc7d317010b664a58b8285af25345c142d581c6282a169c0dd01850b4607183d4859f035c02d4029819e00a2164c44d17090b0e2238b84857f11245c242bd81ba197215dc0ef16c508f611e8b808573035c2ba42b78fb62e02095c7d11701041609581051aa6352431b8d4a820b34e408242219e4a088479342b585860b2406042b396561cd412f42b18fca162430742ad969e0e6203ac0fb00e90aae1f180c08553264c4cd8b92854f11345c24291852232ea082c1051a810a161428fda854b0a147ec40ff81fe339a13fc27f19ed0a8e5c1884513ba2522150cb83075e0a7e4228950853b38643c98e1a85373c944c18f26853314d445042979cae205472a42959c4e38645ee8e1a85273b844738ee284f726545c942298b3e01fc3be418587322ed41d0416f82d209ec064412d82de2dfa092c97f12f62e4a090cb81049208f208dc59d030904365c0824f03f904262ce862081fb036c11440f781b6096409f40f58cca19a412c802d027d03ce030806911310386067852481bf19f43c68780801703cc09680e101ea040c6bb80f70242046c00580fd0212037c6ab8d59021a04946898d4b0bba3392092cceb19fe04946898d4b0c2e33d2092cd0d19f6342c6908d311a72350a08dc11b1a3604940788d2c8243049407881211a6235140058d58825b36546d040f39b6636c409680f31b4504b60818d73026e052408fcd951b3d040e096811f020a351408181211a65047e6aa81051a723502082c1031a5e34b408680f91a2d040e07c811b1a3903e608f8293052a040c082829101f10a5607f8ce8852709fc67c4291996e152c65c428f9cc6001c732428d9d3a001474f428b9d5621ec75642899ea628047aa42879f5a2aac7d542859fae2c347ea42839fee03bc7fc41239ffe0024800412182363484091827f021233f208dc121050603fc08d428384fe33ea140ce19043e386a13fccf30b3e33d213ecedb1dda3bbc7708ee31daa2fb476640338a6a2ddc019427b907e228a13cc9d913a62e4a13bc5b50b6e031213ac5910c46020c3c142739f2210cc7c9427184d21e9c0db426d928e2e0a134c7a90f5605a2132cf251e4e26745c1425f95e6) (ReplayFast.packedGroup 6 0x4ec76344d982763b120a7cf41029d131604e84c48987012426144d787ee122a1fdc24b01360e0a160c87505810d261e083fa83ff07fc5c2433f92320cfa139c7290b020d220c8cf911f2609cc0c842d785ae2e0a177c90705dd0a3e143828e89ab0fb41f780c089a705a4267c52f114113361a18af6899724045948424898f3cfc0a74029808200a2262c09f0181130e1ac866f147d128633382bc875f21141d742ff85fe0c9a09cc1310272084c0bd8db483d73cac013c4a11e7607aa012c025004e077a23dc47b05110cee7708bed1dc504f619d813c897f27d4310402383b6008c0f044bd9c0a0a747068e22841f02741a241b5841e06d45c844bb8cda28f214ace29052a38147064435883e10140644191886a2e420c6c18d03222e4225cc49d1ef912de2c280c8896b036c51d44b3900e1df2256cb09141a12b2258c7e50b12182a256ca3f185a291223ac73516562bfa239c00306e2031a226c25903b5006612e80cb003102c6451806701620322219cb81013610ca0c9c9db1705062e6e48dcb0316064c063424d8c5e09321e8c625183e18a21e7cd3901e10df62e786a70a8a0df216ccb83089a0b62178c2f11f160cc423d83ce82b70bc423984751dde3bf477483d0820b056c6db8b7f1b4605ec0828dbf1ba50c9617883ce85ff11cc192413d88ea11cc09e415985e205620f5c47303d50a1e0ad82fe82330ffc08c413587fe04d207fc15b01fe0a1c71d413b87fe04ea188c3ff062112a60ad8104824f03fc0ad81268207056c081428382b603fc141428582b603fc142428d81fe056c14644a381fe056c1438e348273056c07f81388263056c07f813081e3056c07f80f0860f002c18342f985e20be2072c2f101c90bf617882fc84ff0bc413f428985e20a22194c47506510c9e23a8326829f11cc0a7415588e63d140aa44a188ea3dc224ec4751ee5126e4f082ba81d703ac1694019827e00640a2449987820e6224bc0c906b2214453a4495849e04fa249cab903e50b0642b82c085af0b6462482d6891b243c48880c489172cac212cb090849121e5c0824b03f912166a586371a91120668885bd1a2511fe1ac8a0d03ed11f65068359148511ee1178f9688f3210c06444639f22118c7c944778586300415f407180e208da1ceca0105d20e8404a834481f3201c39980f8860b21d443c80c4837b026c12581fc822f06f41ce400b82b60c14005817b1b69002e08b800a88eb3dac5098f6c82b735a406d8d6a81ff03fc29a815a88e73d244f18f4688d700b422b846981b204fa231caa1153e032206ac17301a9117e1dd83a28307164413a877d0a8a060a220c44114ed1176016802880ab0154029862080b3189c02c862088ab18c429783b518321832227c6330c6a2e4a226cc1b040d0946064853f04a1112e31785910c4d11261e08a0102d20fec1b5444788ce1142222c8a1114614d4555813e839f165c0e744438a6a00a20e0c59d0381017603d805c888302ac53744378c7618e45c944339702093c0cb4431970a10be22b82c2885b0b14215c3c103090446428811087a33bec7878f1d07a110a60b480c91082228a212ca0d15ed108e59583f087f30fe445144219f0e3e5220fce190f3a386a085cf091e323caa07cc5970ef903c607c80f10215105e7608ed4882b3e445508f9282f737240bd8dca86ef3c941bb8f268827031c1a7802f0715104608f8148881f37c46fc440d81b2076a205c4af093d101670c87a11c3508b6792822d1e4d02463c180910ef90b861038081046d0b0641c82e083670b1c16080c0836306c40d980c0880706940d380c087ff39fc4238e8087fb2cb42ce811b01221e0a1fdca010a7e05fa1e8c323067a0c9479f8327029e0f421edc78b07b50fe660888a087e31e341c843e98b0203121f3c2bd01890f96427897887b71e445c943d99e3a3cba02ec05d059d0ea65c282c507510f5602082dc80c3018402b862287a7199c06243d186563dcc1e78f7d1f123e5a1e7c2f90512071c17d811f03ca052202fc05f00d2188a1e6c03103950f2e3c780c8879309bc5c843c79bf238321e2c89d1892227a1dfcb8508ce07ca1dec78f0b2a1e0a1dcca3d014a29121dbc52701c1029e05380a10f09019e44d806711450ed629786310c210ece31785930c4d0ec65c18845163208da1d4c3a917090ebe2998aa911350eae4ed85330b121fd430543a988de07ca1b3c35906cd0e9604a809901810e4e55c82be872319f43c2438f8b3e18821c6cab9057d0e2e0a08bbd028d0d060b4879b06810e1e0d781ad06890e1629480e0870709ac12043818d4e1a94062437d8a56038217ac0cb01d20b4a04bc2f5012a025a1bdc0cb05a50de603980830c4d0dce2c2862f0c1d0dae064816910a2236a1b3ca451486210433780c886cb283c50880c486c720ec17043618b221e3c1afc787186a1e0a177ca0f05dd0d3604d834c86bb03040d080c286b32a0454180c885d7163417542ef907a0bba155c3e105550b7601680990051035606a814484c7093c13182dc86a7039c169434f82e605dc063434d84d6093c120409780fe018c04b434b84ba092411143498b960ae21a3c9dd17050d1616582cd01810d0e50a8a1701890d060db879502d10cfe50a885505c10cf67988f191e063c2209ecf6f1e9604f219dcf291e710ce67838f16866f))) (q (q (ReplayFast.packedGroup 6 0x6a411e440d895e10322bdc213052113de263857a82b30a240ac84f68acf214c42182de828705145d28142820b04142b144a79dd6159a0f2c24d04ee1842072cf7905123e1c0728f95038e079222dc45b094e0eb413080ee84e7165c13945ed907e237c45043f186c20fc406440df983e037a2d8c2930b610e2e1c5814701b628f2055c851015629e22f5ca8110a229e224bc0510096013c24b410b8216009a2f4c13b1f11128639084a08ad33b8477185050ad1179e29f83d08b93368c5bf8db702f617222f2ced50b99178e20182408bc3175404d812a8b5f155c1058e2286eb3c94793836d86da0dd45c840b39d9a0a4c2d740ab816602aa2efce3d0a310836239824d041917766e985628bb7100c2bb45d9894a127a2e8c3bb074e0e7a2e6cee90acd172e08983588b930a2c10945c7835a06bc060418d9e4a3c9c2c5837506da06322b9c9db0ae5171639981ce8b8302144a941df8a5e0d620eec1dd1776077a2ddc2131bf515ee0aa8027066110461098296854b16442bd41e58822056415281e48b6b276c0b480c9107e11122d9cee90ace3c222becb090af9086610c8005086916c678a8e11081e38f428c84d91c1a388c18b8ed91c723bb408e85611d820c6c2d7ced502b5155e6fd8e05097a38342ab45ad9e3207aa280ce3902390a0e6938d39090a0a0a240c7e50901096e12d85008b571314120457382d215ca2d4c52f1139169e4228b0905c113867858f1909c23c0a12bc4e904ae0502250c6830941038627580c50a8a0382134c8070306172c175418184d2060219bc335066d16964fd859d0c4d168e06882d28b4315fc2d044e78e66139a2c0cc350b0116862c084728b3706ac39a81fd04922e02273c59b09cd16665008472856f097412482b6876316241d8459582ae0b922c7c9ff13d607622c6c09f080513de07282a509ed162e1bb80c706e33c941b88f268b03012c027857888e7112c128422d9e4a3c9c1bb8473045915fe024804d0af1073e2bf81ce8afb211411b456d9086150a055c0ab0ad903ae06580ea8af7013c026824d0c56305422542199c32086470d457986b229e40fb88510cfa03222bbc0cb05a515d633e81f68ae70f14297816e8ae304541cc449985ee242424c456f82a60512288c1690a2115b646b8c1511b515ae2a283848ad323b40644245970209142aac267032d153e3b6876914dd13de0e381e508210bee17d81e4890316241d5855f027d0b6e12e824905b50cc62aa83308273153c2408138820f13dc2aa810685e31554178415b89ee15540ad433789ee0cda07fc4810a9e03fa18dc4f7063507b627b81ec824f120409342838902153c14142858902153c142428d89020a32251c4810a9e128a078c48101e1084e2a78212860f153c183400b8a9e002c6f68e02838f15540e341e58aaa07922b3c4f71df515962a78dea8ac7153c6f4456189ee3bf212ac25502ea05122afc9db0a6a182a1d8c9db07611576106862684e3216c53c418184e206040db455b8b72093430a43cb8f1a0f2a1d9c0cd05a50d362dc89fb076609420d8c1b1069915661058e048aaf38946f88296893b199c24e4215842a2e4229bc537076d0c06180811c88132c34204884514890cee19d8ecc8aab3f7459a8fde8aa7384c14a421d8c1e303c3094219843a08640634551819a0d4a2a7cddf1bc206ae0d58737170114864ed85208a9b1344205454989723e222a3c881110603122a1ca8114890cce19981188a8304fc29ec0db147d14e655582be8a5b03440614131890234e42428130879f12041e745039bf63834281452589b23b62291cb8313b61624136440b87be0bcc20545218a52228228fca7518a629da28ec0db01b228f228dcb8104922e040d481fc89f300b409f44e580622282192c11d1c4638e2094c19d0479047627c811c820f13e41848e13020e389c1888e3d063204a40f684d9063a3b6417f8eed06563bf42728324823313e408c451989f204a2187c4f9061d145e27c810688872c0422743319f0a04ec7c48331064a08bc7cb40418082110a28ac2490705144e5958683088114460bf853f06d5143e4ed85330c151436587890115ed142e162850988de07d2283c29b1e29103e7138295053a103a040c081127a24e405845059dc223cc77145038416388a280c4ab01dd13fe5378c6114e102b60568b82864f0c9c14544b784ba205411e40ad896e02b2104cb4f08e9080e1048203172113f6396872f01890af634182bc89f7190c07144f99c8e09747224103820636dc6df44f79dee0bdc77a43e786860f9a27ac671108a28ec6308a3c81d7067c1f780ea89e700c412c814689e3205440381d489df151406244ed947e312c52144eb8b96173c06244e982f205d45c844e78afe0ae2272cf0d1f2e3c747c48f2f098e12e20f8cb810136093c5c081f1032d0e0e0ce838289c716e43ee44e19e563cb414d8f150671137e5c0824b012607f2173c23305cd12b65c0824b013607f223ec5850c5e184223ccb0906b211f4256866d08f113761f683ef098907064fd81c0861b386410c8e1a86130c341848e191c3638445ee8e04893b2c2c51e43ff939224244e24329835209020f4c0d103d10c9e69c848101e105560aa8328826b0554193411d823a04d2081c1031bb10ca624e8328827712747bf410f82760ffc0878eca89b7) (ReplayFast.packedGroup 6 0x2dfc237829308ce283455c8497021e12fc22b890908be3e7c4808f371d9a3f240bd8e051b4612a4081800b05860d9475c838b1c5e276c1e784d3051e011c20285850bba0c2c6ff81c71c220c6420785df09b23b64776831b09ee316c3f28581146a199c28844f79be237e47068e230a023b0427b8333052e1722173c9db108a283459588070b720a942d082e709a5004e75c80128a230b6424640139e6e05ec6d184a90206002c12c801301aa162c6db8dbf0bba37fc7088309081e071c2ef831909b23b64776831b063a0f3c2e485030a023b0476a85cd0bf63c7479784c702aa0cc40138f2b1e323c2478144e785ee1cd455c851104921f3c3e084c502a60ab41208403019e12340fd85130b3112fe5958ab9021e1cd421240a78cfa029a1c5c2cd08ae1444124840302a618fc107824085df14ec1db410f96fe043c2338b84821f043c177838b02c90bbe08781651211004e00982ee8827315c29142ef80220054209410f85de043c1c541979dda0c6a087c2ef1f922dfc7028b851f3e11bc0cb848b141a08bc327859b102a043c2de805885df2dfc4848b8508de0bbc2458a0d0c9e1cf439c81bf0b3620542a385d713ea151425f44df9e060ce2141cd271a720a0c242811986660a7408c42f19d72139c2e285fb09c23c740138323067a3de417f84c709720bc21c5cb7f032e2e041248b8508ce08bc2378f9f1c0a240462d8a0d021e3f2428d85ef06b602740ae815309be276c4228aab0bee14d41c5410f9e2a3ddc718817b1b4612a46db8dbf0bba040c6ff8e11081e177c69c80f10b92140c28084db00160c240878ecd1db20c4c79b8f850ca73ae41498ec11dda0c6c0594197970209245c284570ca2117c0a981970b1a04822dfc52f0bed13de78a8eb909ee139c2df83208ca3115c28844f79d72139c2e285fb09c23c7419e84f6897f12fc46a806907a1144612485108c9f059424581ab024116c67668e051d7216c2301c845113512fe25f85910ee615e22edc4a3148917167668293066d144606c814485b3276c29481ca815b0b6405644df970a0b0c16582cd0bb60d1216cc83f05b1110612c8468814f29dc22080a70191117e16583e1058504de20184de824704dc0914439874e117a1b2c87b058505965c2851116fe0d940b28ab908ce284c1ad8439161101664fd8058887316e440382a50b8a276c4228b2b08ea09c42698b4516960b9e4f582e7060905961ad8439087e0fdc1fa846715720e942ca823f02ca035c0d7805b012e0e942ca8165073627741d2859502ca06142cf88070c9e063c47283490d060c12061c1a3018604a442284d105e615345848097093e0d1450684a509560b0c0c2826b08122aac50083bb14fe147411d84e90012001c27982790bed12d62de825d04390d965c28b7f06ca2e145bf843b05960e1c25a8b8510f62dfc23389db108a2ae432644b59702180c124863e86cb276c16185f70a5e14d422b8aab08ce211455c84b513b60b0c2fb85290a5e115c555884506c912d65c0851b0bde09242de881502a62c24152814706b212d2327ca0d1656169c2bc4365900e16e42e282a506ca0d642bc8acf1489193640385b9054a134e5068b2b0afe134c2bc464b8e3e201c2dc83b507e118fe31f837a8c9321d443c86168c8f21742cf835486b70fdc1fa8b81098a146a103c85d12c20d6a058c2e10162081a2cac02d0b2a1172322c16906d614fc0bf463f819605340a2426b954629f45224129970209ac0944511970a2ae45bf846f0b5e21dc4228b810a3617bc2eb8397013a027c40a89f5047e0a9458482c3086214445558a83141a2912061c0cb01850b9e50886830af207dc297851f05cd18f63f0860e8c7728041ff461f805e0b920a7cf2d029d18765558457148a28f405280b08c37001c5c945af961216ba30cc51f09450b6e16d81da8c2f03141b286671479006e00d823e8b031c7c1e5876682b738bc0ad42719656125c403857f08e505265948270823f047c0a444978b02125a300cb2b0afe201c2f585a1041a22dc3bc84fe8a2b131428a415b9b4612a40818df11bfa37e470982950bbe136476c800b06120c4418c81ed02b6041c76a837706e23b040c58600897b12f428044b193b614a4258461581e20a2a309ced90c233bb42b246039702092426281fc8c03140410982908bfb3ae427345bf8bf63c722d7ca0d04110a466f88df9052216ba2dbcf1f1e5d139e09982930b9904666f882850666156408c42818b7e139a10ace191c360a0410a456b9f222a147c945618782079a1eec8790b6e15aa187cb81035212b20f4c3dd034a07a2087c30f021d145e28b810e86230c3c18841c78a2e0c4209bc1c7026d047e0e3811e8637158418d45fb8ac23c3a2b2c5611e19040e08185648a3338fc28c45639baa158a2bec57d1705169e2d38b8288132aac204454d834615322fbcaab108a072a285c50b170917d650982c889870134261444787ae115c22343fb833a0fea250ca1109410ec61d88b8289f7275427d437d90f20df2270c4e11705140e281855689671a0c25945f3835e018c0ed44b38b3a12ca2b3c23305aa0762251c23306b2161410e41198946046228fc7ed0fc2076208ec16306b2159c06440ff81fe0472094cb81049204a202cc59d1666112c313805906b2147c53c867d10a609322f7cb810492)) (q (ReplayFast.packedGroup 6 0xa9c5558a3d148a02942b9427d894611fc0d08a3f11be022429080c4849f239426741a1908a128c23f80c90217023c51f40038006042c7e440a7900e029c06441738b0a1704307410b95d62e1422b83df054e0592001cb7f03422e1422b81f5000619342dc810b08ae0e4c506860082172dfc5c28b4f0a160a4c7668da30952040c0bd8db71b7e17746ff8173079e17246fd8e13052a002c1848eb906220c6422b864d188e068416181f500060f8c22f8b091e6e2d2c5a285b90a2a38bc2ef84d91db23bb418d810a834316e45bf8b85169e142c1498ecd1b4612a4081817b1b6e36fc2ee8dff02e60f3c2e48dfb1c260a5400583091d720c4418c8c47161203640d08e2f0bbe136476c8eed063621ec22b864d1e6e2d2c5a2810b93b6042c30585290c1e08cc4228b8504fa0f7c57582a712a62ae4042824e84fb0c0c245410b9d720a4c7668f9f170a16242c282910a023b0476a85cd0bf6093c55c82a707be132c78a8f1d06460cf424584c7125205541988f031e4e042a127c9db108a134a0d0cb85059a115c22f87cf049219442018481027e157c07d81db08020a9c0a9863f0b5505ce5bf8b8508ae28345a7845f1612311c1e281731c5e1f343e081a1146a093c16681b1057a09f4595887b08ae101c1558629092a035c487803101c109f615384b0849f093c5c2845708be0b0c0fa840709f206c400141a181362e1422b88450342026c1278845170a115c22f887b059a06c459584410ca2100c0188241113e054c46f88e5054e0fc4200855883430b0c08b840713ba0f3424a4173970a115c5bf8eb908be10d426c8f1502e62e145bf846b08ae117c0bd8da3095236dc6df85dd079e17240d0855682e7193428582931d9a3cdc7cf8da30952040c005817b1b6e36fc2ee8dff0612140428b8ec1063209f476a831b0b9a17ec78e8323067a131c0aa8331004e164c5bf817302ee162c7958f191e123c0a2c9c0d902850f165c284570c9a283428589011652216c31482a706ca2ae42c98149144a0d6447283c500ae235a21acb7f1b4612a4081817b1b6e36fc2ee8dff08d610d471785df081e384470281a1812e068221acda30952040c5bf817b1b6e36fc2ee8dff07f638147088d39081e03c421a85188b272404594885b130227ec2c989788c53284c1ef8af681673c540594559970a1944124845708be11ac04d84030c52090403181530ab1194e031862883d32e141eb81e9068a0efa0d0c2ab0341193e3cb83408c9b2e141eb84670591171675c85c486c7215c1b1464b84ba036409f46498e6a2bca243cb81034e121a304c1ab090d11ae12c846a8ab30aac153421388ae2e1207fc3cf050e36fc2ee828b04260a446f8828501fe156418046039552180a299c9db0a661822314c0d90899188e0b882bc89c7201c39a84e28b5f24242d7461783da0c72282c3f70a09184e4ed8aa9108a14cc0e545ef874a0e6a1e4c26707910ebe4ed83ae89eb2c6455484f48a5b067c29645d78c5230a431141a18182068429645cb93b614cc0e544e38fd6138a2e1caa90cca285c0cc45b18fd616e40e1459981da2e4a2bfc1ad05e915e67cf82888a8f232c46384b2835f06bc02d405f80be2262264c4c9172114ee53e8a7f0b95148e58c86168213201c0844511835a03a42d1450588de07ca215c90905ee10aa1a4c8e50691140e50d82c089ef2be46328af48567283415944358b92140a18acecd06320c547708ee30a0a3b6447684d9086a12fe7118518896729e461a8a748963000c5c2443b966612ca1f3c4d90c250e2e33a866107cd0d5e29786310c19004e2e184b08007004c55c810f16fe119c0b28003155621144ed82d90bee14bc40385b9054a0d64181c211091900de40384728007004c0b28b7f1572043c001402582d21482001c30308ce2ae439a8aeb15c22bbc48489011222243c2bf8497087612442448483100e000c1fa843f07ee2ae40c283a5140216540c1823f0892016c1c583048007000c4ed8b2b0b12192a001c5b9041a1664152834b0b3e15e41218357006e000c012443b9572119c422836513b61932012c025018d0e2e341822885cf0e9c1dd839e84af095c5c84113900e060a009cb851572043c39a8fc916fe05ec6d1846708de11842368b2b097e0bdc484890118b624444878f371f3e004c50682b316962d140898459155610ec42284e7030a0b9a089cab9021e2dfc25f84f71572043c5bf8013141a0acc25f8c5b120224247e48e05108a09ac1c58b451696119c5068b2b157215fc484890f12220bdc39a87cd0f9e1f04288843f030a28040c18579089214fc18283d1042229fc089451181360964161836505960b34201863f04820d140a98063059e0b9411480310d0603821c5ce2f08de0a4c233822f1eee3e7c78a8f371f0a0e2a27bc467141a2ae41598b451696244417344e7948a29fc1358eb90afe08bc7bb8f851c0a12a4081800b14020eec69c8215100e03c41858183051e15e422485dd0a7e044c3248dff07a237c470887cf1bf2103c71783110b610e2e75c8ecd02f6368c2548103001634e4078828f0bba37fc7088309081e071c2ef831909b23b6432985010a061722009cab9021e2dfc2338a0d05662d145a584bf08ae242422f8f9f12023c54488846f1d9a3f247028293071610fc1f184e71c5e004c173438b908a) (ReplayFast.packedGroup 6 0x187c063407990ee0ffa037ca13047e28f406783d280db37e4709840e80c316f41cc401f88ae035200ec01d003e0e6202ec03d07150156555819880a7211455485c3039614ac246402f970a115c22f4003941a000c1e785c88007014c5758fc912023c54488890f170a2d3c02f82c505263ae4766887b010a000c4228f7716122dfc79b8f9f188e2d2c5a28da30952040c005817b1b6e36fc2ee8dff061237ec709829506220c644ed824f00ba37c414882590a32136476c8eed06360154702802f052e0c0476082f1066638bc3e787cd0f820a941ee848d057a0e2c06d85b480bb21144ed887b049e0bdc165858904b201742c489db108a14a429088df03021d9c337855a80bb123406e8667068a0e940cc876715560604222829907960724172800500ba0d3a017c41f080a08642b98177005e2aac17240559d720b2c16682c50362015c7178f850a023b0402a4057812e03ac1a240539612311c0298b2b15ed01567e4822f099602ca029cb85169e017c0428003108a2c246238b4b168a2b740298aab087a28f45228b85014a036c5bf884510f602c44e980a105e60b2c16682c103b21ffc03683590a7605a41a4853f113e0e7c29385d5074a18ac06e85970189014e43d8b85058a018417982cd108a2dfc047826b058201bc4ee83a7176a0dfc17682a30b4e03ec032816909ca22840298ab908c211b42f581a10192015c46b82070982095a029c2a7092208fc06b8235059e167c403818f06be1a0c05c84eb018a014c02a862b016a0252037cb8516fe023c16082f305960b34037807905e60fdc248823f074a0e7c500826900fe016a03cc2a7157211b403c80c3170901e61348a0104b20e1c1cf863f074901be5c282c5058221ec16582cd00de0a9c0b2406d80da041c03e8078820f0b5c04380798f06025c1ae406d80da01e416b40a193ba02c204ac0a91725023e5c2846707d60a9a037c84500ca05a417983f7047e0e9406b839f14020d240bf80c908fe15140af8089018901960248a83021611fa030cb8508b20eb412d405f810a000c5848b4f170a311c5a58b4516fe017c030806515ce2b74575806f08b20eb413082c3090603ba032c9db1e06000c5bf806505862aac4228b0903fe28345228a3d014a08bc75c8f851f922d3c6238f77010a017c78a806105263b3479b8f9f02f6368c2548db71b7e1774092808f16fe2c24001808500be2d3c6238f771e2a01840328125170a0b0c2fb8aab108a07fc5068a3d01b608bc0f9846d1d723e1422c84531f920a4c7668f371f3e368c254810302f636dc6df85dd1bfe002c1dd81b51a7203c42e48dfb07f613cc71781750141023e0c282f7058208dc0588879020e0f3c145820b07f6056a037c2f3030a28045c28201108a09f404782f3030a28045c282c1108a175404d8099012a08fc1618aab147a291440381c30116077c03782eb09dd023e08b89dd05460b841718aab057e0b0c1c98489060628fc0fb80db011e02240a18449060a055c06b82dd047d0c0e54183590a7605a429f85d70c8e234a171c8450bfe072a13ec18305e606141e18845170a09ac0d082a1022e026404a823f03e605920efc3590a7614fc31241a1932a0db44ce861a83072e142308453057d04960ff8a0d170a07cc2368ab9058611642298aab1f9221145a78f371f3e311c5a58b4502f6368c595848b121e0bdc48884e7030901965098b4f188e2c24001808500c221145bf8b8500ca119c0b983ef083a0afc5558a3d148a15b40528a51149a295457b890f05ee24440c28a010336152c29f82dd020203240608815012e060a032c00314262c245a78c47010a122c17b80650309041e33383e881430dd408340659402201c2dc82a504e2077c1c6406196fe2e1423783d5085610b40f984d70229017e042800316122dfc5a78c4716962d1403083d500be132a030c901010a000c5848b7f170a2d3c6238b4b168a132c5738add0402216c0308901058221141358aab147a29142b680a510b624044fd8065092613fc0cd80890a7e151427581a1018901861618393091e0fd41fb84ff029217bc0c280a105da28040b1853f0335017e5c2846f03e6284c42282bf1556291451e80a51202141411f848f07ea12441d285ef030a09ac4ee82ed05462804092816301f61ffc167859f00c2017a0d0c2eb0191019605280db1202211424783f507ee124424185ef13ba0bb42fb85a7046e058c092853b01f601943ff82e30eaa1132042c5b9188e09f4042848a81db28f452280a502dd02165848003010a276c6238b4b168a2b9456d83570342276c422887b0646276c42285290a42182c30688e302d224a42278a9b060603b2191c48d0662276c47181690cc213b40cc8a9b112a0c8a198c8a305322aac19880db011604fc40382b68663276c1ab84a309d906865bf8b8506622ae423385eb03410cc60ef82be8647113c3064303814628fa0b9cb8507da07fa042c9db108a2d2c5a280470b0a16e40b9860f15ca2b6c0418641010a190c13586190b3109f64ed884516122bac13e85b902e509f65758add15ce000c5848b7f16962d1418185b913b609f455585f70ada14bc0d0427d85820c8c4ed8845170a2ae41c982a710f60b3411f80d7049e09f2191c9db0bd60d5c0d041df93b6211455585f703be2912181c845170a080423383eb10f6)))) (q (q (ReplayFast.packedGroup 6 0x2cac403844b001209c40668ab9155e039c5398211004619f41e88621006e05a406a859710820c140ad82c511b100666db8b7f1b46006207ec73515f5039e5098687083a29ca05fc0bf0c7214ea068cb7f170a08c411580e7077e119c10782c901d20342073c5d5100e03345068b2b046208ac0478a731572124c0bb868701a2083a066ca8101990346096812f05a503365418472811f283413840778a7e03f203acb8508ca0b140f9403981ce0dea019c63513d2189a011c54b1572040200cc17b01fd005e00b8b8507c20f8c2624017886208c400b87c90f9a1f041ee8b85041e0344169868701ba2e1422b8177054e109c5bf83531656023c3be878502e2059c0624017886200645c2820f002e0df406e848d170500662188019019a066a00cc213046210c4112814503360ecc5bf814d054d005e00b809b0fca17541128b830b12071200bc09b013a10c400b82310baa089439a8b8303a2006406881bc8033076c01180fb00ea071403b87eb00722e141078213003200cc0e141d1961a12bc27b41c58a1e157c1098468837b0d145c2419b813a0d145c2417795720b220b3c8570a9d023e1d985511656023a01fcb7f02ee00fa00dc1db0036127a084cc4b113903ce1ac8a0d147d02663bc81f6810f27ec084407389ca228c555813e809f1e14039877c808f2e145548a0d161619c44228a47008e278c487858904da072c2958531091a13f41ac80870ece1afc25040478fea013c0678046809f2aa45068b0b0ce221145238589009e2aa4422858901e6242417b8aa9108a059c43d839b0132011a079c53313b603ca027ca81121e13f41e58766808f011c484804f1702026c08b82cb031f100c2564047955228345858671108a291c02383590a62276c0e5404f87561fd42c48c250a65011e33887e31616161c02780470b0105d60d481bc81df094c077415b948a2aac15f4157989622820a0c2490bc5044e22b864c822311842368b9081fb23940bf40f5858a1582076c0c105560eca063c2f709162e0a05bc195102a070205ac4b1059102be0b48111019102a61248328811b276c58a8aa70fda0aea041cb8508ce0fac164407f970a0fbc0f940099566002203cc9f500f100264ff800880df031c451405f8982132200ec8790709000650983f709220fd424783a500de01fc000887b068a035c10380c5021a071407e8add00c60072000c06f000221dc037800107ee0fd41d28b090922123c2f782a301f6017c06b8305021a1ce4595801c80bf01bc1fb83f5074a0f7c4228b09091e17bc1a382e10732280450980c100be10b4041802d08ba152c0468a45147e2aac07b408d949e29240cd4083908a020a02fc06f07ee0fd41ef88451612123c2f7834705c2020c50983df1612211403783f707ea0e9424785ef068e0b840b580c107322804151807f0922043401681c516122bfc5a28b4b108a017c171825d0f6a1eb4555813f03be14f2041caa902ea072a03fc07f019e08fc1fb83f5074a120c248848f07be284c59580b5010501fe0678063047d01be1fb83f5074a0f7c2418491091e284c5788ae100de033c11f8063010501be1fb83f5074a0f7c24685c300fe03041a2802d08ba01bc1fb83f5074a01fc1a28909015e045a037c08d121e24441ef88451612120c2488a131556015403780db0899023612c808c81072114584826b0a8a08d4167859f10f2211408688070b9e1e0c1c7862b02b627fc05b80a90106019c55383db17261e8c0ee408d82820afc0ab8b7e80ff123c24883f707ea0e94246810d15c22bc4031801d859e1a0c403822880030fdc1fa83a50922123c509810d01fa0ab400e848f09220fdc1fa83a501da0f7c509848301ea043404683470afa03ec167859f108a2c2417082a10c3a035c5768add00fe280400187ad057e063c04883c115721a0c0508001018903f65848474803b123c24883f707ea0e9407683df1426120c07a810d011a0d1c2be80fb059e167c4228b0905c20a8430e8209003a03f45768add00fe000c3d687b1057e2ae43da809114020f04177836a81fb12441fb83f5074a04345848a1308e903d64228b0909ea2aa425d8a3d0142018c06d81db049602345c040ed87ee0fd41d28491091e03b41fb83f50182033c1d283df108a2c242418491091e284c488890915e21234215890f15c2045c17381e7068e0eb450083c308ba04342a5817f03a2225451e806f00ce03d407e84530406044a0e8c5c30bee0afc2ca8b7e81db07441fb83f501820d1c1d2884504c20f7c1a3884516120b841fb83f5142603b45bf42618c06226c55582bf0b2a2dfa0e8c08d1702092c0fe408d8736174c0464175955214c423c40ed81820e9422e854b068e21140ba81d100ce22540bf408d87360e8c5a7863a80cf019c0764085811a0212056cb8313b602b212dc3f90889095e1fc8444846f00f4311405588ae015205ec0bd0c9d081e507836283871fac32541b58b622e020d8c3f30a21068622f8b8483030f8c2964175858e0f52087cab9021d05ae487850282cb240c140415b93c60ba2092c6330c79042e541810b14ed041e33084ec81d72834585836681ab2c14221403f807e05aa063cc0f113d030e12e851f0a8102e655582c2816b1cd418740b38e4a2cac0be40a59e5a009a04acaaf1725023e34380f8810b036c04582da80fb) (q (ReplayFast.packedGroup 6 0x65c0ee810a822b184408a81dd86763b520e2c2c508de11420e1cb85068a08020d0cb81047a16340ea419f88ae070a0c6c8c11166228a061c0c30ac636dc0de418b8666062c20841898af60c940788187841604aa0bbcd39090a0a320b6c17b0bb9051e0bd841082732c240078474825b0d3c1b4836f09d104ae7028410824f383425f40ab8156158c6db8614824304845c141258b760792090c8451632104c1d8404f860e013a08ec04b024d04567778564821f3bbc2fd410b9dde0c6a083ceed0bf5040e26d8eda820313640e240f59c4a1462078ce250a01038e0818dfc8193040c6ff400b8206002a063c139052d030e1e7828e81670f3c14340ab81e20a3a02ec73900b902a60f38b84814f14245c240a385e6031a045c739046d02262a588150c490216488811c8073067c01c406590ea081a02fca0d0165013e184812d0a2d012e0788286807b381414e80e680771c7c02186a50cc608da009c18d030e06241ba400f8076123408785b903422b845778af115d6242462d891105ee2e14009823516fe020c007830500020b0c0bb82cb015600f4422810b04b20e1c10d8345074a201c0d7859f041900f65c282f71222242462d8aeb15e22bbc57081a1021e00ec2468b7f046a003c00082c908c20b0c22d8b85059609641c3840b01b2095410d805f074a0b9a007cb850106004c2dc803d07be003c1b280ab13b614a423e854d108a01ec053403d810600242dc830513b6023429480c3108a01ec2f6801b80ca0322009cb85019e16e416280f5044a2dfc284846f02da0afc0f985390026015424184890ada02ec06d825d003500ee17b890915d62bc45778ae10342043c01d804b100e1a0c0278785170a00f42dc8c5b16fe022404181fb069602145c280d907be0d944ed8169108a096a042c08509220e1c161408980aa2aac22b80a30ada276c2df80c88097201c3418785170a16e41318b7f0096015422c845301b6022c2f0827b02560b9c0d480a902420f22025cb8500020b24258403b81ba043c0d08aef1212316c488890f05ee012c01d8b7e80972e140878009100e13442dc8aef15d6316c17b81a30a9a041c046808501c60774152804a810b2bac087891115de00f43418b7f011a211400485b90342316c04180c303f2012c1ac848306ca01ea025c10f001216e45708aef15d6316c042804b02be022423f4085820e05a404689db049a0ac406483b506ae03ec49487e1010a13b42c785668187211413589db0b0a0dcc23e81250a6a0aa406189eb0451038e4ed8aab081217dc2b68233020214bc47089eb01c6032201dcb850a9a002404b8845068a00040a2826b058602e40e683bb07861164204851d094a29fc08a803b000e09e2090c4a5043e0782087cb851702043c06e8121041e146a090c10f16fe08fc0d08aef05862e0402a80db13b617dc29a8249035204840a3815303e508fe06e8b8107ea131428d410f821e2e120dccb81049206e2087c23f091a068411a835b0592043a11fc12916fd08d6555884505b1068611a85c303422bac488890f0702138a0d0cb810342146a11ac23510f60eba11acaef1222243c11a83810d7a2e1402a835b058508d6246890f0a8a09dc00e41a181ba13145c28457034108ae26085d882330a1408c422991c2190c16a400f9572079a006c00f001a171c329422585e610b208ac00105e615340e68115094a13a40a1c4f30bee050a02dc22900b5055e0b48157029901ce1fc8072843718fc15342138f6a000a104c16b018907660b480bd072102fe05f81d883df240459681ee80f3174c5a7807883cf115c15340eb9616283407580c91896130a0f2c17b16fd02c61dc80b0808f1c94023848a83bb0fac24f41cf8b9a129c19d833482db124423781f2823b1cf40e7411586fa170c062407b93b6093a002c87b058a05a40bf80050a7e0322002c00507ae21ec162804b06d6115c0bb400590f60b140b481e503ba00142768b091705001643d82c502d205fc00288c90c89001643d82c502d205fc29f82c510f605a40f38b7f08ce07940ee817f0a960b34064800510820b7c2a18aab05920fbc20d841902da13541a78b83023a266408a807b06a9079e43d8169146e28c403741e594c2296c46d41dd94aa293446d41079506041a0edcb0904d5024e50089f5074100b61fb85768053069c0d2809301820ad4016802882eb05d45c0412d80da177a01dc23b17220b2401d8142802f005c1d48b7e8203186428f8356802f005c5bf846f1709005e04e801681ff1f843f68b92804714a40f24017813e005c0968023044a08ac0ed8a13170a08fc07f8b2b15f622f408041db970a0b1429c41d783b2075a05dc9db108a0dcc1ab83b90191005e0118a13002e17543db80bb168a2e1404d82c5057e2aac5c1819306ae2c2442285da825b076c5c2812d08ca07ca0edc4dd170907461f9857e838b0c4c18b833b1db106f61e7828a833716744fd862c817b238c47080bd04360d020b3c41f080a05360b485a90851042612788e50a5e04220a2c345030904be6df85dc825b0b145c24101915e151c513806e81ff06ac39a823c81cf3844713408f9d9a0a4c2f2402381ce2e140118c510baa137404740e7970a008c6288b7f0462175404783bf05ea083a06ac4dd00e903463f68b450935008e5c280d109ba284c00b822b0baa) (ReplayFast.packedGroup 6 0x8bc0728ecd16fe0a4c0948319047a381440a804d0aa638342ef8525032e2e1415885bd013a0a9407f89fb03f207040cd8f9f013e36dc2a28f7702ba06fc07884cb07fa3b040478f050442041c7848005052a13747c240ff807a03945bf8b81049208f440a8b85056216f4152809d1c6237c4026817b0092283479b8f9f013e2e0c1498eb91a4e02cc6f882b5038e3b3418c80e30aa6177c292819716fe276c5848845057a368c098821f01f6137423382530292019a072cb851702092411e88150562283459585bd03260b145bf846f075214e426e82a500b2053446088bd0b4102ee78c84c703d605542f48286816f0f042b840ad845e0aa201ecb7f170200f4158809d013d00f6024803d00bf2c2c02f403d8236283402480bb165a04741498e311d720a740598e050016071c5bf8db70522032401e85df02023b3429281970e4a039479b8b0b1eee0a8c57b8f051f3e08240bb89fb024a12f40478f09016e16f405680ed08c60144002cb8504420a547c28005077d02ee08e8e3116fe012439280e51e6e2e147cf848501fe05242338253017601442b98b82823b2dfc1d480e581ca046e0948b7e81cb048402480e51f3e2e1479b8e311702121415884dd01fd02de39280b7032a151408d8683037503fe69c8eb91c0a349c059829d0016071c1498ecd06322dfc6db811d02ee0324092803d024e12f4292819701f73ddc7c2822f054103963928b8514262c2c0c980e50b7a2e14162845516fe2e14237853901760d9a072c3c1058a0e6417b83b0815b160c31783bd096e0872024c0490159031e6938f091e163c142e282bd0666368c06340df8e4a2cac06f8422817718bc2c18361102a065425a823c815b2e0c2c4805c809301245c28b7f03a2070c06b83eb03fe119c12980a910f62e0c42289db05b22c245c18845001e0792046cdf11a4e0892024cb8300922e14045c807057a276c42285b9141a2c2404680650012021409c8b2b0e6a08dc1ee82b7018a1a0c108808b150229f453f813f144602ec0e587e101fe14bc0db858f09f611fa037c845162229fc0ad4059950615d2019c735012a201c2dc89fb00b2021c1fe8251117e22c42a2884100662a9c037405d9706003c02e404d890a34e46938df9023a2dfa024cb810a360274024804d16fd01260568b2b009102b65c082491706003c02e80fb081a3ddc58489db0b4e2e141ad8e311a4e02cc6f880e3042e368c061806d0bbe3ae469c8485026200647818115056a071c0808ec10206078428d85bd1f3e15a405681e716fd02b6766808f04b63c2479b80ad1e2a043c0ee82ff098e3c645c082491c623e14117832b0a9203947cb833902b20cdc0a78f7903d6062c11682051c09096e43b83970172096a10bc2bd170501360e881c280930124026867d08fd027e5c2802f013d053e7c2822f0841039678c8277029e03920aec177028d052643d83be812b16e404a40ad93f602b4076c6310bcd025640382a4806716e42d286330b3a00cc59489fb001207ec21d834d0376085c1f28989012a052204fcb810492068422b82b1013e0aac076815d054d0b1e05982911b6d03962a48f97014a0392160cf19052616ca07acdf10af603d2053c0a7058a2e1215ac0e304d9089675c8ec10bfa121408c41779a4e05da0c3c1871705062e6f8837706e2062c0c3c24f061a08b207ac4bf030e03d2046cb45011907be58481ee82c70d0c11240ad82c602b2140cf7905020ad4134811f08f60952145c11f05020a2a09fc45701b2289409f853503950af64228aa90b950aee7bb8288856b08bc13e42859ef20a04117827d05090ac65c0824903f90aa62638155027617a4142c2691f2e0a1408f42a3965a1432150cecd1d72149404782968537095408f429984120f62123c2470aa90a5e760810f03ba0a220dcc03b1702026c01d81b8849b29fc53e81df0b22093214ac31f0b6e0a22148c17b025d04760bd811c850f0cbc143428f84aa047a13dcf7904f50a36766829306310a2e7cb828485130bfc263832b0a920a1e1348f97023e0a161448254827704ec196428182763e2a13ec4b9065909ee25c8f8a84ef3c7c79842739e3a0c82138cf1d1e61002e005830a84db002c18442699f920be2131cfc905f909567e482fa846f0e0412a41e7846e2e1202ec1e717050116022805c84c311dc5c2402d835a00b2045c0430115047608e85dc811f3ae4047425b939e05320cdc53f0c62066a093ce05053a049a129caab0591082675c8ecd05260f9a01dc25b170600ec129837d0411096e5c181390fca000a12ac7b10005023e760808e83bb3c5419e81071e39043e78a83211e3a3c0c08a4107820e07740874253922209ca127ce1b0f3a38620f7c34303dd02a65c2846707ae02a20f2c3430161009e0f2802681072aac041424d886e189a11fcb290a19073e0e78f0882db36fc0b64237858a083211ac5cd021d08ce4228522822b3b0408a42298b7615ea0ebc8a903ad0456081811481d72e141ef842e80a30124026805101d5005e71880171c5d07e643a81f8818303042354139941a04e4159422584be003c57f420b84160c9210fcdf10311086e14d8f151e31083e01e8df100d908365c2846f03e5081e1a2844682673b0c0994195902a201c0ca406580ca003c5c141f990760cfa0f3c9db0af9079678a84e083c3))) (q (q (ReplayFast.packedGroup 6 0x2c136829d1be2038a021c3251d720c64021400d895e003201dc01d00762e0200ec01d16fd010e20b82930c2e08241ec804280df3c5478182c104e1019e30a805080bf2e1422b80b4808f06ac3e4810c8083131c17f8040803b092c0dc872517062e1401d809b095a0fec0ea8487034a072440a834501be0d84422848b008e017c50682f712220e6c1a38169003a0c1433380550ade0afa022cb8508b2114c1ba8191008901362db821b04ed01062a4827d00810126024804c8087131c2d9806680830104021829a808b07ac13d8044809b17a4197803d009a048a033cf1903d60554033403f865e00fa022c13b0089019e2f4832f007a047c026c255045e0102022c03d00820a3a01fc03f009a047c12a8045045e3e52030c54900810146114820b025603c201bc5b9006d00ce09981ce804f009c283803280470a4c011404f96fe012c0b6404d9f32098a022cf9904fd010e7cb826280833e5c2bc403f9ef63e1a01ecf9f04d100ce0858272805707b4139402782160c7a011c5cd1e15007603980048033010c0224017809e0a32002c017007600145c081a91706006400b80050356283411f4019970200140ce8b8516fe00641498ecd1c623ae40598db70522032413681c70632083c2ef8525032e005c7028b83057a017c6d18f3702f606f42dd84bd1d82023c08781dd003a009c14185c4803b131c0aa8f9f015a0a047c281131eed006600b803b170a00145c081a917022dfc2378b83002e00140d58b0f0032115c2fa8b2b15ee0b140e2849900560f8426240199706005c5878b7f08de16244ed8005035621142458051141a244448782c50a7215b424e80230465005e5c18017000a06ac00c8b830b5e005a00ccb8103522424245401780323ae40598df1056a038c5c182bd1b46030c03683111bf200f45c282931e6e005c00281ab16fe36dc0bd81bd01ea040400e8b83057a00f400c8b8516fe2834068884513b600140d582c508de04e45958b4b0006029c10685390fc201bc24882d9031a06dc245848d11461a0c45d84fe803b3b3429281970272039400182131c5e087c04587e104ba04e47cf87b11696283406882bd108a276c5c2848b01f624440cf813f0a6a08440e5848d060a2a8c290801d11c222c40eb4019970a0014019803f045e0a4c69380b31be20ad475c80411c5e071c766831901c62dfc163806d0bbe14940cb84851a723cdc00b8db717060af46d18019015205ec08c808d1d82043c7bb85c503ba0bfc01384c701a900ce1c38032807f2dfc01e82c51706201c04a8a0d0b7211940c98845161202a401f853900ce22f40664041970a001401e8231034a069c1a281ab141a028c1cc8a0116fe119c2dc8807019a07a45c1803f908a2c240ad403d816637c415a8eb91c62071c0718b7f1b6e0a4403685df020237e40028b81033a069c0d281a91e6e005c149803d1d9a14940cb8b851f3e0d140bb817b043e00fc0028b81033a06ac00b8e310352069c7028b7f016637c40718db7052201b42ef803d05260ad475c81c702023b342928197034a2e141a281771f3e12146fc817b043e028c760808f03ba043c79b84c702aa060c69c8bd51e2a02a41308173009a3ddc22c81a1048a0e641378375077608540638f1903d60a1201fc0fb170607d415e84b0807b02cc6f882b51d7238c40e380e316fe36dc148806d0bbe04040028b81033a38146fc8e0d034e06940d48f37002e06ac0d983c1007a3e1411780a30742278c5c28f9f0a1611bc7bb817700c20e6429c8147044e03c4760810303c20a5c2fe8333007e059c10c88bd01d900f60028b81034a069c0d98b7f08e22e141d482bf007a137455581930082074c0e54033970a0fac0ff8b7e802f2e1400280750346021c00b8a0d0065021e5bf846700ea0fac002838703e501d600b85b9010e151404f8b82809303547c2401f81262bca00bc005170206a459681ab170624045848a0d15ed00165c28005002e16bc5c140178092001404e8b831612211405b803b002e2dfc7cf8f0305263ae40598da3018603241368df100da0c44766831903da05ec6fc80d11e2a3cdc6db81bd01ea08242928273003e3c54104827302f637c44228b0901a23cdc0548f7705fe08bc50682b304d62d2c00180e50fc238bc132818907b2023c2638f090b5a035200fcf85045e283459582b300b22d2c00180e504ba1f8471780750312007c760808f045a077478480ba80eb3ddc135828904ca0f6200bceb9016602746d180c3019209b46f8806d062237e41e082c5170621140248b091e0600140688735016e3c545bf8db702f606f407a810103da005c1578b7f08de0f04162804917062c24422800501a21cd405b85b9100e02a450680a3056609ac5a5807500de113c20c83510b3e157200bcf85045e283405182b31696000c15680a70fc2005c135826503120c7408a83d91f3e3cdc28582ba81cb1edc00140d1960a2a9c06840d582763e7c05482691eee3de414540b7800a01242dc80870a8a2e0c04fc16503dd02763098b828127318c57c407f97062c2414f403d88ca0b1406a807f016d00165c08b85000a092411e82b1102a16f41c48395072e2dfc0498a0d009a2cac2d0803d15560e4a026c4dd03fd00f64e7887702120a9402c8428800b00f45c082491c623ae40598df1056a071c07180491e6e) (ReplayFast.packedGroup 6 0x185430286070bf2105c20881570b4a009c11a824f082a01bc19984c70036055401f4023812a2e0c0028a0d1656276c00186050bee055c1308058802b00d45c14011800a004400a8022806b2e04022887b108a01ec58480950069011600289db108a21ec12c82571702034439a8b2b007a00cc0b58b4b122202f411b83dd100e01143c24047800a007c21640458d0605ac06240439702201c39a8b2b036a1a943538b83010a000200fc01f1709001e25f8299000d009e11a802680030004043403f8002012201ec001056500ce00084248063000412f402b80022bda013c0271705008e1a78032804336dc0278da316fe36dc0bd8066803b211429c8a4480373c542e280231e3201d2003cf77098e04d47c28f77045e0cac0308007000200f2007c1371701003600282f705e62e0c00684ad0e6a122a003c007023d00360d580a280130074002400784aa00065c2801f1706003c02180090b4e00ac43d800102120d62000cb7f070e21ec5c18845000a0004003802100ca04e45068b090b722cac00d8b83108a00145bf800d0421006e00d80d701f20d1434380468037031411b80e106fa14dc018805f00e600fc00d402b9706003c01080430012169c002800105e604e45a28b4b141a2c242dc880716fe2cac0c2820114020934108802a808700145c18b7f08de0b1400081f28013278c0108b8302722d145a585b9000a201c5bf82f3001203741ce824d108a0034108400997060bcc032802102722d145a585b9000a201c4e98009008602fc5008c150aba06142c8859710f60d640628237076d00265c18845000a000417989e3141a2c245bf8b2b00120e740d680470d0e03a40fb40099706001400080650042001c09c8b45141a2c242dc800f100e1cd45bf8b2b008a00ac43d80770012151406280f90b2e0ae433e8939015d0036006803e808f0b4c2d1853c805721144038201092602e402c84b30c8a22e40154009900e1cd4595800903b205fa022c59106f21e0a010c0211701003601d81b1001a081a015c87b060a165c0154043801204e44038b450499001e021800700722dfa003c04516fe001400f82f3030a0f0c1dd8021170200245c1884500862c240078a0d058603ac22c81a3039a08ac0ed803b04b207cc0c182c30172044410184090a3a001c53f81e304f201c2022c005012e0d12021cb8300020012020caa9033100fe5068b09148a020a015c2f3030a280431085d509d6045c43a80a080532c240b1401f800a00ac5c084ad003e270c4de8062803f2dfc01f801f00562e0400284ad034a069c1a2802103e22cac04d859b08662054506805d135a26d44e08047009a00a4067845d03f6152c0448161170609d40bf853900d205ba01fc9091705007e00f89091705007e0158b81000a12b40d281a7068a00840f88b2b0136166c219881504c22aac00f89ad1382011c02680cf170608e403f85a7108a2c24040861d012201ac1a1403581b60364079403384b2090c03e402b80f22e0a009cb851202001400e8df11212026c1258f371e2a003c17b808d085a0b9c75c8ecd0526016c08b81851e060eb469c83c30096038c136801300ae38c40e38b7f0706091c2438e0503ea07a42308db71f0a08541ba812f01ce0f1c2ef80428027242448082f7000a016c0c283c30136045c4ee842d05ce003c02980131656003c39a808b01ca283412f40139e6e3ddc78a80050136045c1d689dd0286004c7818ecd05263ae469c804b003a37c4071826d1b4602ac03683110632185c17f808d1c6207542ef803504120f6426380411b6e3cdc7bb8ecd05263ae469c804b000a00746f880e304da0234097806d06220c647818f151c62177c104802b05fe026c0ea824b070638141e38117075a27746d181430c2a00cc0bc81510026104402884c7042a117420b8333009a16cc2e28f19067207ac09e827b007e05cc7c240419b6a18540288417008216cc7c28f19008a098202bcb7f05ee0014484809b030a092c278838303ea2ae423380571402244439a837d02e212340fd8513006d015e328846b00ae054c0a0405b800a026c125800f059a0b2c201805b03fa022c07282b28117170c1be848c80b70b341658403000a092c04d804d0482016c5bf8a1d142612341be865108ae054c153405b859a0b2c20180050496026c1208815009a0bdc0078c5b16561cd404580e506fa123406e868300b60d12046c17b16fd01ce5068b090125018e0d481ab1656007a02ecb2b15e602343044047800a2d3c5c08b8316122cac02e8a1307ea05f404d804680bb2e0c5848c5f141a21dc039405787c210c2010c021170900b602b81f280432dfc0478b83000a007404d824b16fe13c40ba85b903520904137887b075e276c42282f300ba095c0a188e7029600b41a28063035e17cc0f1859f09561294010855d09d218dc1d383bb025a0b42047c2f31706001404d8439035202740c1808e813b0004115408f800a092c04d81a9048209bc133808f1721017600281750b72026c27880cb068a06bc2cf855d0be20172049c56d02be2aac07b408f847612ac1d680ee811b2cac324408b965603f2043cb09091a133201dc03b000901360c78b8080673c0c5c18f1507b201340c3832500660c9c0c54073886202e45c189c900e501d605284de80e72114058404184120f642b580408017)) (q (ReplayFast.packedGroup 4 0x2e1439a8b2b0002007c0018005141a2e1404b80dd068a051450085b9019a0072000c001019e1354016400d80b2003406e8211028a2a045008036801b001400f8a0d000e2e0417b8b2b00b200f45a58b45121e244439a8001001a061443d857318960092006c003141a001c5c08b2b140213ac2a281df01321882004c003000a001c5c08b850016025c487891100120e040da400b800e2e0439a8b2b006500260018005030200bc0604007800600141fd8b7e80072e0c0038003165600ca003c00503561cd42564003800a0bdc00180091be2381404d8b831e06242448080131e2a036c75c801515ca2dfc5c2800d1a72012c00580e301b2034c0658055008200446d1858b0156083c1e38311062a185c00382cd0596003c0724007800a174479b839b030a060c13083ad078608540034015800a2e0c001809b1656166c5068030801b10b4002400380062e140068046800700145c08043003e1cd45958015002e006c43c8a0d17062c244ed800300561ec430282f7091a17dc0c2801904c20afc50080371572125a00dc01710f200145c085b9044617e44038735165615742cb80291705005e0028b811c5e010c00a8e05007637c40828da30952038c10785df00463b3475c85250526005c5bf817b1b6e007c79b8d39012a201c2dc82230042) (ReplayFast.packedGroup 2 0x3100e02540004003800600140f8400197062dfc00180050016025c17b800717022e145958a0d00022ae4233849700b2002450080368013007c0028003170a06140a2843f00710006001801f000a0024506800717022e1400582f7012e244462d8b2b001a001400180971702)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000a00000804000a000000004000000089010000020240040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000a00000804000a000000004000000089010000020240040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000a00000804000a000000004000000089010000020240040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 45, 53, 76, 84, 87, 91, 122, 157, 159, 174, 183, 205, 207, 229, 231, 234, 243] 0x804a00000a00000804000a000000004000000089010000020240040000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j18.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x111197) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2744680d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x104147) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746689d)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x10f1d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722d44c839) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722dc53837) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc33857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x10d1ab) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x202304588a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc54839) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a232462889)) (.fork (leaf 0xde1b435863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c69857)) (.fork (leaf 0x19224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f42e83d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x1e62d459893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3446784f)) (.fork (leaf 0xf61cc31833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x340580a012223846010) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc33857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3946a8c5)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1722644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63746d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c69857)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2644a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021f43a85d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e478881)) (.fork (leaf 0x1762d4598a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c64859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc33857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f85d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e22c456831) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x10e1a1) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x11318f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c27847)) (.fork (leaf 0x1822e45a899) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d234464889)) (.fork (leaf 0xf61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4b81f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x11e23445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c175) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c23827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5a034)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a23346284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233448851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f45682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639471863)) (.fork (leaf 0x16e27c4b817) (leaf 0x115623444))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1a233c668cb)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x103133) (leaf 0x1da394718a5)) (.fork (leaf 0x13225c4a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744681d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x1722d452895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235469855)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14224446889) (leaf 0x132834))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb215c2a853)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c23646b899)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ee2e45b837) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1161ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c456891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b634c6585b)) (.fork (leaf 0x11018f) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x20230440841)) (.fork (leaf 0x1722dc4c839) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0xde1b43584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19226444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x110619268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca33462845)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c718a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5602c)) (.fork (leaf 0x1762dc59893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13625449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c234466891)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1de39c678c7)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x122814))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45b899) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3646b857)) (.fork (leaf 0x13224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43685d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x85)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61dc39863) (leaf 0x124818))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a228448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2ec5583b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba354668c5)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e859) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x10e1b1) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61d439853) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722d454839) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4781f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b837) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c861) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x6a054)) (.fork (leaf 0x1e62dc59833) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12589a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d197) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1da394718c5)) (.fork (leaf 0x114197) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2b44680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19e31c61847)) (.fork (leaf 0x1ce19c31847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2e45a895) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x109147) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba3546689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1111d3)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2d459893) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a224447889) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10f1ab) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x116a2b)) (.fork (leaf 0x10e195) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c456831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021c436851) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x114a27)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f636c698cb)) (.fork (leaf 0x10d18f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3686b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15226444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14620c11803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1c61cc35863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x1762dc598a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1b43582d) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1be35c678c7)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345686d)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0x10ea1b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x5)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16228448889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e234467891)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0x1021842f859) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1d439833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1141a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x11518f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c2b847)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3184b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x15222414809)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043e861) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc59893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe618c29833) (leaf 0x12581a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x112a23)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c718c3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13683c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ba36c668cb)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10b133) (leaf 0x1ea394718c5)) (.fork (leaf 0x1422644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63746d89b)) (.fork (leaf 0x10f18d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c69897)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2644a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3a473867)) (.fork (leaf 0x1762744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea35469855)) (.fork (leaf 0x1021f43d85d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2d459833) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x109145) (leaf 0x1f63d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2ec5983b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc59897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39837) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622b45582d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19631461883)) (.fork (leaf 0x10aa13) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x110a1f)) (.fork (leaf 0x1622b448831) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61dc3a873) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4778d1)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f636c6989b)) (.fork (leaf 0x11218f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xba15426845)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1922a444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12222408809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x103163) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5702e)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f89d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10615d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622b454831) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ba3344684d)) (.fork (leaf 0xde19c2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4b857)) (.fork (leaf 0x15224444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134838))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d81b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1021f43683d) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39833) (leaf 0x124898))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20238440861)) (.fork (leaf 0x1f62f45d83b) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc39857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394668c5)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e821) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x10d1d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61d439833) (leaf 0x123896))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45a899) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc53897) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c66891)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee19c31827) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x130830))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43a839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e639c71863)) (.fork (leaf 0x110197) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1b235c6a8d3)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3fe07f8184864b2cdc24582ee8643229444b431b92d62d3218ccfb703fa3ee209fc13f02861bf218bc9b9061d073e0e78b36861f1884186c9d713490c2e46d88dd169906160c281e88613209c44a430783fa1412182c4c716810c0659b8179090a08c2160c2df05810bb6176881285ef0e9c1d181c685eb2a44177c1c9166d0bb63cc82d78f2e0b3a16ac8cf17ea234a167c8df11b207a2166c16b13e2070a165c57b11be2262164c42509d6130a162c95d05890b1e1a7835103790b164af81e885830b640de4087810e1d2a154c43315ba0aa215fc133026a071a15ec4ed09850aa64188a5d14310a9e47e890103850a961a5834903790a8e26a874a85430214083429986820cfc0de42959fb23fa2120c2411c650a4e1208e3085230904717428f848238b2146c2411c55045e08b8d488513045c6a34287822e3512142c1171a850a0e08b8d40840f081c69d4281840e34e213fc2071a6d09de1038d3484e7081c699420d841a3472138c20d1a3509be1068d1884db083468b426b841a3452134c00b1a19099e11d8cb684c708ec65a4261847632ca12fc23b196109761168c94846708cc642425b8466320a11ac23518ed08f611a8c748453319c11e822918b1095611e8c5484a32cc42c8424f965e0af20b1cb2b02c509361a381bc84971a043418b4c849320bc52e8a1a848f20bc52e885a848b07b42e789070b85090e72288491c8d090671380011c5108de3c087830f0a1e1c0f488f511ee2d32118c1c5166d05ee59786c302f508be0928029025508ae042807e842f176459c420d9a2207bc68942079a5e1b0c69842019a3e2e1469041179a7a07cc69f411399fa33ec5c08cd28163044c673400b801633dc6738117001608e411d8cf70162329c65b8cc9001608ec1168cf7016233e466f8ce119a6331465a82411949045e65d8b7f197902c66738c9d16e6327a005c243016208ec65c8239195608dc64d82331916045c103820d042e08ac100800b1fce3f9460d400b801630a2100c201186d08ae1178c40842f08ac627420d842e317a103c20718dd045e1188c7c816308ec11c822d046608d46668ccf197632f465b8ca71952327464b8c8518ee045c114820d18ae31646298c470162311208bcc67022e3182121c23b047208b46718ce519a608fc6648cb71952090664a8c8d16da323a11fccd319762dec65e423d847a310c0f58c44847b0834623423b995a07c46574239845a08dc64c422d847208ec1168229041a31a46358c6318ae31646298c47015e311211dc23518f108e61198c86846f08dc11a823118f508de1198c88846b31c40018c72846731fc0f68c808463081c1168c6c840f085c1038c5c842f08ac10b8c4c845708bc1158c3e845f08bc1188fe51fc63062118c00b184d08be1008c34845b081c1148c5a840f085c1038c4a842f08ac10b8c3c845708ac1168fe31fc2305a116c00b184908ae1008c328453081c1068c48840f085c1038c3a842f085c1148fe11fbe3052114c00b1845085e1008c30841b081c61c820d042e3f747ed8c10842f002c60f420d840230b2103c207041a3f7c7ee8c12841b002c6104207985e08065978c2a80172cac60e400980122ef400541ff80122eec00541fd80122ee400541fb80122edc00541f580122ebc005400780122e540054005800a2d7400341f3800a2d6c00341f1800a2d640034003800a2d5c003400180022d5400141ef80022d4c00141ed80022d4400141eb80022d3c00141e996622cb45a441c7965e2cac5a341c3965a2cc45a241bd96562cbc5a141a980162c9c00441a79646002a0d2cb1f0015066654e800a832b2a6c00541939532002a0c8ca970015063e4f4800a831b2794005418b90b2001a0c4c857000d061e42a8006830b214c003418390a2001a0c0c84f000d05f6425800682d7207c00141659036000a0b0c8190005056e406800a82b3202c00541578daa001a0aac6d3000d054e368800682931b3c00341478d9a001a0a2c6c9000d050e3638006827f1b1400341238d4a000a090c6a10005047634e80028237185c00341158c26001a07fc611000d03ee307800681eb183400340f18c16001a077c609000d03ae303800681d3181400340dd8b7e000a06dc5bd000503662dd800281af16cc00140d38b52001a067c5a7000d03362d180068197168400340c78b3e001a061c59d000d02f62b08002816b157c00140b38aba000a058c55b000502be2ac8002815b001c2ab80048157001c2aa80048153001c2a98004814f001c2a88004814b001c2a780048127001c2a68004811f000c2a38000811b000c2a280008103000c2a1800080fb000c29f800080f713f400440798842002203bc2cb000901d6163800480e30b14002406f85220002036c283001101ae0c5800480d3061400240678306001202bc15b000101560ac800080a70554000405182a60002027c0b3000901360578004808f02ac0024043814e001201cc0a5000900de03e8000806b01ec000402f80f20002016c071000900ae0368004805301a40024027805e0002012c02d0001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa1e7318e6a850b0a1414382431c990a1e2548e5a850b398c734427f84fe0a141218e4a850b12a472c427f9cc6399a120c24104fe12dc70b427f895a389213bc29304ee12dc70a4277895a388a136c29104da12dc709426d895a388212fc28f04be12dc708425f895a387a12dc25b050e08d4693827e84b7352c6a8425584aa0a1413b826d1a4909566a58d4e847b097c243849b04b608f412a84ae88a71aec59c444f9f0e2a447c442ed8f021e143c38783089e20ec0f4858d119e10ec2294007800e1f5c176415d83de05d40ae454f8002210441041818eb61d5c525409b8002060203fc1ed0172026c03f438383de0e0a20cc1ed013e01fa203ca5914b61064203433583da021419a807e865307b4194434d96820d3415e4247800a091a164c2c91681098e1318b3e8a9b0e645cd839a8a9718ec39582448a930e745b883968a8f268c5e989aa8a8b2ce43a98bc90ea102de0f880b68997132c5a044c389862d02266c4cd1681150e3a78b388a831d3459c453f8ea62ce229ec007102514ee3838b348a73000441041fb83f62a7a29bc1fd160114ce002885a83ff07fc29945358f9e2cea298c7cb167514be0f88618852f000414b452d81462cc42fd452b800616c20fac1f513d514a60f7815c8a4f07cc36b452383da01fa018c1eb0061072e0e58b36837306e459a41b383662cd2039c00300e506d60da8b34836f06dc59a446788ce2cfa230c461167d11962328b3e88c7118c59f452183de1a9a145c007051514763818b348a371bf459a45198e0a2cd228bc6ff166914560ff8b1a8013002459245118fa22cea287c74b167113162628b408a1307b42e145058fa62cea281c7cd167514063e48b3a84df002429b42619506108c50b404b8096160c59a423584de08d46828cfd19f604ea11ac50304c2140411a8cd9197e097c243849b04b608f4257825518a22d84629450384c2334c66b82350a0332ec0608cbc87c73b9c1f18ee8836306c459a44ff936a18ac4d144fd85c20b9c0de44fb81aa03440de44f9966e05d411844f7967e119c2328b1317422682277cb3702e2074c0e744db92e225dc5a644d9967e119c5d08464895f12bc63244a189423eb226bc4a11f5509861308cf08937126c6484487890e328226ac1db166d132659c85d5098f2ce43c2874e863f3a5c18f8e988983373c3c48dd0897f3b9c4b08ee8897b08ec209866f024d12e617189a2896f383411d8e0a896b37746e78b911ba112ce74b88e11d3112c60838b77020911ee31c87c888bf12141314391859e11ec0f441cd839a2cda13ec23b166e123c031823084d305dc59b426388ce2e7422f425d891611aa11fc575112908ee13e8b36847307ac2b4422d87223b4a106cb390ea62f6c3a742078d621d2a100c6bf0f061dda08bc9071206070a088c12916e204ba06fc3a507422d2a058c9a518022682005c2010962045c10382331a5a0834131825d001608b411c823b1a1a33ec6878cbb047e02c465d8cfb191a037a058cc95195202c465d8cfb02223272058ccb7194a32d46658cdf016233ca12ec25d198a09a40898cda84c709a4089826319be33d40058d0e8963352c6aa42019ad2359c2588d5704023562258c2331a520a0414482719a96354a119c2710962098467a823304c63382258cd0b04c233bc6738d0919fa2e0c67d42618466337466d823f046b08a4660423384520974663422984c212c42598233046a12bc11444b38936324a258c487194512be630806518c512b670c80071c3512a672980051ca9129e78e84131e3512967bf8a851ef912867d484231f4d12767e481ff1f95099e7e880091fa5098e12e8ccb04ce121c11c8ca684bb098c24e849b04b912762438ca489373234647808a892b1ae43a54493966e121424682f702e6074c0e6448d966e075c02c82ee890f32740518c9e89033a447528ea71d2e3a647458ba31d0507264dc85731129071659b81c500d2072223ec1e903e2071a0c0c2b505c20a5a0bec18102fa285223dc82d113911e621184cc88d31e143c182ce88a723ac5a6444f919623542c6843b03d223945a6443b91c610ea223c5d10ea9110e3a88b38887f1ae43a8443b91d207a221cca1b17e2287221bc4330f320c2a21ac749167110ce3cd879f059d10b61968327038d0d0e04c81c6849b0d0c126442b89922d0203ac39300ea0e62211cadf1671108633a81e880cb019459b441f886210bc0de441d88de11cc5a5441b91e623e40f444198d1a1a3c5a6440794be296c52c8a5d03d21a1c3448b4c87f33d7c5308f6087ef26a45ea89aa87eb2cfc2338b9f08c10fb64e689d516990fae389871916990f0624183c087cf1f8c3e543e392da25a40f443dd966e0bd424683db970e072a1ecc79316990f5e6c28d9a878f275c4d643c185760c721dbc5eb0ef10ece59f842509060e021d7cb3f084a0e3e2428380871b2cdc0e78b8905dd0e165278bf514a50cae1958b3487071abc353438188be2cfa1b6cf9103f63e4a074c0e901ea19c21b5cee707523ba21b2c275025d0d8619984c886bb3aec767435b9e4e07d479443559f660d521acc42509850d5e5d384ca82cb21040b28a5086330c647de435586323eea1a8ca5b14b22d321a7c7830ef90ce64578896830b061459a432b82a6051c37e413f827e2cd2194c61b0b8506160aa81490df9) (ReplayFast.packedGroup 6 0x2ce2005c6dd0ad21be46b586f70daa002a37cc25b00151bde34c8d568dc33ccc4f98f348dbb347c2298d208daf3f1c13346d5846a08ca369c6330be21422368ca7714ea07a2367c3e907e22d2a366c2b307461522365ccfd027633ea364cb390b8e131a363c3df07a9017e02f86c5807600c2302c9bb07be26a20c5c1e90c0a20bc0c5889c842f085c2eb83788d771aa45e285fa865317c419445fb96721e0c2fd46a996721e0c35b84428307225c0c18894828f143c0a385428d4f00fc018467f9082070a33ec67f0cfa2d32337c2cf0cde07a2352c6c3039519a675b8ecd1dbe19a2351c2cf03d220bc44e46898d1222720f3cd7f03ce3602350cd6d0aa51a7e59c87e70f02151234ecec71db63bc21dbcb390a822f5c2a14255859e11a41db42298be21dca089c2290226095214ac0890b8508f614a804b04791a6e6bf870f1b0100ae085802b020d1a666bf81db1b010ee677383b91dd11a5e59a86b30e1e146234acda71b5d05163bc81450ee51a4e04a80b68d232824287468f8b1a233a346ce35106a38da345cf0f07e63c42334c5a70b7216a478385ab052219a2340c7810d011a265e0889a8d0f1adc52f8a148c2f1e0c30b41498292110a341c83912b51a063c38b4c8cf301842ee4677859e07a433ac83911a919be4178898819f145c06785188cd717d43b946698b5e3cec3308f470cc73d5c7b343bf877e071a330c563094e0c6426b827106aa0a2232fc78503d119566d78dc28ca71c5c28d4651912e2fb444c464f967e12141c0464d8baa2502325c7850bde1de2324c56f0471190e41980d3912a034c44e46418afa2a0c44a463f8be6142231bc50f01f6110a317c5e30c0918b623a8b350d722a1c50e4629841e084c1184627818a03240de46239522118a30ec9b1137a0d4230dca910916232a2a7c82b0a9d18660fc81f70b79185e35f877a8b7727cc2304151859e1e3c2dd414f82a2053c5a546158a022f7c29a4613969a0d4453d8a1a8c23101405f83d48c1f1b6c36c81c28c1b15d411c460b82ee14a22e0c4fb0b81182656e883314310e0e36c8382869f1afc1a7460783d20b3c41d88d48c0b287c50e882f0c031adc0f44187943a061c50b45ff935e26dc1a845fd88d20b3c2fdc6b70a8117e64f789f1038517b641385388bd317ac3c285e18efa2f743bc41e393de17820eec1dd03c60bda2f1ca5d14be07a21edcb3707b60bba2f0c8290a9d177e14e82968bbb00ec06480308bb70ae414b45d9968213b426185d383f207dc0de45cd8ff21f5c29a45c983a6075c17b45c584b214d22e1c1d303ae071a2e0c40507a900f601e80308b7f18c428445bd85d20bac0de45bb86161e2c16745b99dea0daa084c10f16d60422146c28d1db916de7618edc8b6b3b0c76b459b9d3a3aca2ccc2431d0d16567398e86895b39cc74644a9895a12a22b0cdd51bd5157e6ea8df08abb11f46df455b9b5636fa2accdab1b890cb61968d9a84d709ac6bb45579aba35da2aac26b1ae1154e6ae8d70896f0a342b08ed8851b0a342af8ec4851b09fc2ae8eb484ff097c2ad8e9e84bf090c25b8e888487090c12f827f051a38f2121c2431ce9097e2a8825f0ab2380a2a8c4af0aae37b2257c4a50aaa375a252c47d0aa6370223ec47d0aa236b223ec32d095e3672196c283094a361a141c26b050635ca115c1ed00260a64115426b84e609ac6af4327865a239c476832708f9159e4f1859a8a4b2a4c2cc44a195f6180224ecb170bfd126e58b8594882f2c5438e42c3882e0b0a0bfc52502fd08a6114856684ab08a46758255093a340a139c22904e6126c676436d86da12822b1c563094116ce7ae8f6c8b633d747b545af9eb63daa2d6cf3d1e9916ae79e8f4a8b533c2c14945a79dca3bea2d2cee31df5168e7728ef88b433b8c77c459f9d763b422cece931d51164674a8ea88b0f3a4c75545859d2a3aaa2c1c28f1cfd09066fb82408aff37e412045779b9a37822b8cdcb1bc115b66e68de28ad7368c6db400b8016364a2b4c00b1b21159e67582728453159c1148cc28acf32fc66c42679f82099a144cfbf04cd0a067e08fc484e33efc7e24233846635ea12dc2331af1002e119800b1af908d612d8d608467159c1388289050208d41198d2a8acf096c6b2456584b6358a133cfc304cd0c667da831889433e8c25044d79f3e135a1b6cf7b06d9158e7bc836c890f3ddc24344a79eea121a149cf1905250a4678b829086b73c541ad84a71e410d6e1ad8f2c8ac33b042afceb10abb3a6c2adce85096f090c738428f9c860a3a143ce41050d0a1671f8284895338ec13f4243851a12dc2548e3904863922254c4a91cad12de7318e648483382412042779c0e09da136ce0504d912b6700825e851b156414684ad1bfe12dc70744ad895a38722accde90aaf374c2aacdbd0aa736a42a8cd99095f360c252cd6f050709ac6ad42739a020952135c49d094a0a0c1398d2319fe09aa252cd4b1a991276674849b997e335211ecc5304790a56628823c84cf0a54133849d1f9d099e1338fd6852b0a5424d849d1f99126e1338fd486db0db47c784a51f090db61b68f98890f121c7c684a51f05121e1b68f9685270a4c2538f2485270d6c79842918522129c791429186b63cba147c28f0522090c72842918952397a147ce631cd90a1e143828f0486393a147c4a91cb9))) (q (q (ReplayFast.packedGroup 6 0x3a942d78eb9101a16a2121c83f048521a641f82768aff20fc2bf4867907e090212fc83f04bd166641f859884ff20fc13f4403865e0e4c1cb840301bd21960e382f7053e0de2431c2ad052d21861cc83970826212446a485f80d2019c0db45b39e9e0d6c7ab85b30b520fe47b340d581aa0174018429586f60ddc14f829490bb1344269881483ff134c0ff421d8082042210cc21d043208c242dc9d70c7226cc4d246959bba12d4260869490b32ce4234854490af0b3c1c8857b0ca11c5e6bf87171b01215674b88ed1d31214e5428a1490a3292c6058a4c8a7726cc1fb45198a762f0428c484f9366212a426c00503d1212e4e989a888373a5c20d8e98908702842028392907f37f412c8dfa846708cc6b68d7490733abc7568336905b1ae4419882b942a20866058a168f7f26cc4dd87bf00ee0dca150c1bd0c4e0a82157c2af052d207e1f78049096120763e7822a8c6b28645f78a1c8c6318c431a81c2902b07640ea8b4a901b3b2c7b38edf1eae3bd440587cc901335642ab8b351b12362c34c8d6b0aa51f4608b87d08fe72bd400447ef828e07a2243cef11de612fc76985b48637259418d41e59ec6121a0efc1df03ca0bda39cc7fd0a0115de56a85368adb15dc2b68dcf1ba2371c5c88dba8d1b140c3ec45fd8bd20b5416781510d7e1dec51c8a33119516b61a88b4d15aa28622d5c5fd167115962b285ac85270a4c2d64285852616aa136c26d0509096e12d8d8c846708cc6c745ad8e7216b21adc7391e910a3e1ad8eed1e090a1e143868d051e3a023a4c2871cf91cee1438e7a86b70d6c39d42919e120a4212cc259166a1fbc59c46bb8b7a2032349c0a51011008601086928d5b270c40a405f8176017a330c6bb1671153e4f7854e871f0e3c59f45cd8b9a2cea319c72b0b9e16fa01ec2df007908ae006822a8c1701743f9442785b2109c3a445c7922618ca216c8e7085a23b433044298852182a284c7230b8e179c28446158c2a2cea290c7290d5a1b64290481b8e5617942e385be83c7240c0f145578952155a3fdc7230ff5206621384290379205e5a0841f098920562eb880e902715e444d4811883e0a5a407c83315ba2502406c9b31351202e78382909013178c35b8a18900f1ac4290480594ba20f452748018d722ce221acb39086a143a3fdc5cf04f91fe620483d4825b04ac5b2812c8feb15942d547f381761b123f8c283065a0f5c34c8d6a8fdb04ac5b3812e8fd31cec781835a897326cc25c47119afe0fac6c046d79e7e3d0c7ac85b30ac60c6436b835509ae1c4425347e78a062f9c29847e19d2e2e8c74c44cb968213145d484ca8ceb274c33a47d996262cea312c6250b961c8c13e443597c210d23eacdbb0982370c6ec4707966a15f438346e199a61b82349c2bf0d251f4e4878913038509f648985f50a1109a6134827c896b377c25a8dbb1b85176e21385da8fa326d44d1472f9b9e1cbc6e84523813a148a3e7c0b9017606f23e6c7391e8d1f2e15d85488f9302843d647c78fbe29fc28a47c5972e0dda3e1c63d0c76070a3e0c12516ee049a3dfc9bb13660dda3decb3b0c7a1e6a3dbc7db0a1d1ed62298a148f5f21242a447ad87322e641cb47a786f62dac1ba43e79676183c1f3479b810201f43cd8b3a8f471ff43b947a182ee2cda3cec0a107311e5659a84750f291e6e3ed860f0a611e5e50c8bd9143d1e5602481b08f27000c0f44791908a14e23c7cb3703962d940e6476d8c5626e44d147698ea618da3b1c27504611d7e22981b48ea71f6c3f081b28ce70284093422f8ce608bc03a81c68ea312cc750463f913a034c0c481e88c6718cc31f46738266025c09544218ce610823a7c1b100d606ca3a6c9b913491d2e09b813916951d2619882b90bbd1d0604f83348e7f0f7c1f983f68dc31b2c13946dd8c6a1b6c2c7860c84c3209c130437186e22e941b9468b93ae18e44d0466183e607a2227c44f1eb216cc38886608cd3113c34586e11d4e3ae47508668846b1b746b68b37166a356434c82351aea36222d4c44f0cc1159634585a886b71a2c1ad44a98dba1592121c68d095108f636e868d047a090c74642858d1a0a12143c68d050d160e346858284b71b7412d473d8dba08d2135c23d0dba09aa119c6dd0465097e36e868d047a097a2ccc23d0dba1a342cc455d8dba08f42ae44a58dba08f425244b7847a1a3436e84b684ff08f436e868d04fe3aca2aac23d0dba15522a8c6dd047a1542257c23d0dba12bc6f5432d8dba08f419642838dba08f414142738dba08f413941138dba08f4089447d8dba08f423e8dc48ad7002c2b5428d8dba1a3411e828c8ac7113c2b1436d889e0db2243c44f090d129e22784a68b5b1b842d645ab8dc216aa148c68b05210a4e3458f0d05251cee3708f388e731b8479d473785720e4a398cda51b5d1cbe3d0879d03d11cb615d83928e4f2ce438f878504191c960f485e310762942086ca910701042e0868b5f02151c76242817704611c6605f812a864f3a5c1938e988e2b2cfc24583808e270eb41da8b4a8cf733f433d8cfa8d3b3afc1b5869c8e230fe47b347078fd6145a368cf5f0da23d82382c23d0dba35b4196470393a626b2380cb3f08ea119237fc17903991bf618c84d706aa1b5a37dc77517c21dca114c7fd0e6a08a237cc385108e0d445478a4a8dab1c9c59c45698fb6) (ReplayFast.packedGroup 6 0x42a4f3c0a1025923d625684b312e120761ad86d6852b0fbc14a457f8026005440e42878afe0a1a433c867050d160e2bf85828633219c2c1428186320a02138c31904e1167e47a859e93cb23d476648f991ea3b2a12dc25b11f108ce11988f890d337d443448f79b1623da318c631167510ce1db843290c31eb4430497d92fa2cea23dc47b167500b6542802c86c30d845a049e3911a2cfa4f0c475150a20cc44a469381521a4a010c01f0041080e36a82028c3f187c59d4723920e1c8a390c9f10e410ca62e5832883bb03040ee471d8e3a2cda399c73313e21b041c1416388a6058a4bac80b12e901ce3e686d68083010409a81d700b201ca4efc7d7061527764d987028e331d2c38c49d18d821e8e2fb87a28557297c35e8888852f0aac14b44af857e04a216ec2590a6100fe16e803e848712bc12149cb9bca24ea4e4cdd90abd265e16285e3132e07a24a9cedf12a5271e05e81c2938b17bc4ad49bf8b423b7c3fa8ef5137b202c4d3cf4f1e7e0fe4331499d87ae15624cdcef1128b202c4a24997907a20c4299499590fe0bda0dbc1b716be06d211ac23511ed22d645a883e9013202447b48fd9d4623f230fc61f0ffa25f24c9c4c11bb1263659b8d6d0d32097a159c2b30a911ab65d686ac925b103c4bb473983661d7c496422f814218cc0328393045e21240f982cf11a118c638f86310e71261e2f4861703d109b6259826c8c03021429144398c0210e2055c0a104ea1f02053c0ad014e02ac3924107805e041a23dc7fd08f524be0ea892e84a30194128492d84b210d2390c721125920e674b8e9910aa20e24c2cf5705221f324b4cd59166a2cdc6b6869912d11d463a888fc93073a2c4b84961880a258249ece83096624f24bfcdf310d125f638f87dd0a691cde27481bd054a1cda4bdcd8911ed25de1a5896092eb1f343f486d6914f0d2c45347238b9e1c8a4b8cea111f925b64d987c31345092e12585e292d3154c1eb43cb88260f2c1fb49658096012444a47238e461b4a122c7230489258604e83928ca3270c328495d8d7e297c35b87830a4d255627d852292a73bd43fa880b0cc5252e1eb8db0849f2124127494585261fa42d9494387ae156a1a1c2f7068525062ad8560927f178c528426d9da6371c34a8df310d21cec6e18dd90b223a3c6f78ea504da23d473b859f127b3a2c33448eb9b6236ec3ea8dc311d50d0e1ce839905620d0a49dcdef04d924e676f85a70b721fd440585af0f9a3d5c7b384a70df924de76f87e90b4e16e440582930b6515462a88242926b034404e81248cc716bc3e686630b5119461678650926715e444b45db8692176a498cec91db60dac778492f84a606ca496c6c1100d231604b812c8177017405d803c8867150c2a0825911890b5e21982d68137026c0de463381421f022f9c1c30be618ca493c5950b35125659c8add0929248e6e787891ba1247e1a283e10c210af61a282bc92370fb44d449198e960442488cbdd1221245e4eb89a8840f175c56e8206921b0394486491593ba0022488c0a701562412486c0e3036107967b38f5303ca1bf2485c831116d24162f18a55070a20ec480c6bf03d119463288579072123fe0f881e891cb16642cd48c588a606da45ec5f1069d22d630b8254907f23445e188d486531c8c194483991ce07a2389c0970e260e6226bc7850f061a0447281e881370a9404d435589ae0d5226ac4d503f516ce46285b28fe322f445a87f0848320e446282408daf231436b444f918a113a334c839118a19a2382c8bd116a1c122d4c8c50b51166e41c859a847b22f445a883f0479167e41c859e86bb20e41ae426b916a09aa2ccc8b5117a16622aec8b5117a1572252c8b5117a129225bc839117a22d441f84b68aab22d42aa4551916a22f42a844af916a22f4257432d916a22f41964113916a044a1ebc8bd07ad11f645e88b508f915ae45e856a801722f40058da31b710a3641c88bd116a20fc1464319918a0c621aac8c506a923f641c8eb691f322f46d048f7917a367a47ac8391d7123ce06385790cad23b64ed858d0ced10de2c788ca85af10dc16b830a8cbf2d042668b8d0989108630f84210cad09fe3c1865e807f00fc06a425f917a20e445a825f0b361f8413f46fd918a0db437e48eb9bb6369c2ad48e9917a22d42aa83d70dee0cb22c4c5890c91157e2af826c919b275c29d402d884620cc50f4029805200b41c6416f881a09ba0afc16f02be14a23f0c7e11d0523167d78af91f61077e6e484b483bb08ec29a415783ba077c06f414982ae052245ecd950daa365a45ccb3f08ea1182447c9c3111d22de52e8a1e8ac315841214283916a339c36582828dc32a14231453983861f4c29c4273916a09cc37048b59976030465e436189da0d82458c9b3022e151a454c73b1d1d229e04f83928cf71ca439581c284e709cc089867b19cd228e2b989b9113522860f681c2912717dc4ad488f8ae6226a446c47508c522265288bf714a522060258049113521fe09a821c90e70e9c04b854c90e30284406486f9d4a120474b8e9910aa39dc473872f10db09b46ec8dee885b3a5c2168e988f171e2c293486b86661fba406c393174a0e523f7c2f70d9a0e6404b81c684ef131c3f7404d86e601341bd426d907e09b2120c83f0ada37241208ddd0b0637cc2ce827706ba1cec2d08e8f0fea)) (q (ReplayFast.packedGroup 6 0x36cc6e38ddd001615c473785830b3a2cd434c82730aae25ec6d787d510d21cec7478ea50b3e339c36587f11bca158c49d8e7911c623d414089e51d9212fc2d18ee11ada3bd4146899a8487122c2598e83167213046ac873d046636946d98dc71bba002c2b88869050e16747698485166a1a6467386cb0fe2156c2af87491ada379474782430b323a9473c859b0b3e3a2c4b88936837f2ce447585d7059e181c47988ce825306fc0944a7799a60a0a4fdcf3f1da63b7c2d389fa94eb3a942cf4a718ac2130459c44819cf21204745859f14e224e2536cb390aba29b2538c4b312e10c3e089827319ce0c3c6694a6d898215824a2ce6f096639dc752859f12790a067698e6f128a23d414085a494cb3cfc73788f511c627944988edf0b4e16e44fc49459cde23d447189e512623b7c2dc894484db3a0c6dd8e6f04d9295e5428475149b20cc44a4a2d9066227a493c5e30c11238e74184b3124d135e47184d693bf0b6c48f49c59276254e6d787d48ac736ec2b148fd8b42254a475ca4d167119a61428edb0b5e23f22cac6b7142913fe061889a896b1a4c16744339092211c42142c593862a4416d843481e32cfc1178b35166e03c4162845b14e10b1622d8a6d1522122c24282c51da636ec79f8f7107f212cc7a78e83166a1a646ac873d0466002c77e8b391b4a130459d8db30ae214ec27f8dc71f3a275c6698ddd19ce09cc14186cb0aae23dc1eb88eb0ab621a42af82870e9216747478ea50b3e19a47458d6d0aa239e2078cb3f166e26cc419822f166a2ce456e80f108660d1452b8a2d05d20bac2ec4433966a122c59d84b3090a3d3c74186991522356439e8233001614ec4eb8ce7022637942ab897b1ada25a46da8db10ada372425a897f050e16746d285591b4a2cd459d853b13ae099c6f286cb19ce3b4c77e8f7107f212cc34c8d5909823e7427f8cd31bb2129449d85610e9239e474784811d16167c79f866881e32ce459f8b37045e27142458e8309662cd45338e6f0982356439e8233001636ec2b88da51b66371c6ee85830b3a1a6454889b3090a20cc56e8b3b086a334c139855712f636bc3ea88690e763a3c752859f0e3e29941a28ed31ee2122423f80bf080a1b1c22a83c31bca24ec73b8e8b12e2279476f85a70b72165438f8add136617543c2836903fe203c21984cd01e207040df8af909ba1de43a587fd022116562ca863913ae1ff44d687f3160a29d446f88d9059e261c3548ae713bd29d644082d5141a163430345958d96334c7ce8b351ab2339c3f8855b0ac216542cd893105220a4c4d34a71886210bc30587cf083e07e43a04a6f93ae1ff42f48a6a94db0d1421784310c4e101436343c78c720f1a52bcadd136620cc3268a5694d70b3c5318606886b1c7c56e88330bae1f7433084350e4e19441678a05113624442bc8276945b11845168a850d0e0b3a531c58d05a9271659f8a91166e2ce41178efd1b4a2cec29d89d719ce13fc669848b1d0612cc2608dbb1ab21cf41198db31b8e37740058571166a1a64089855712f636bc3ea8869050e167436587f10ab6157c3a48e8f1d4a167c2428f9d152229947698f711bca158473c8e8b12e2279476f85a70b72202c14985b30fd224c42cd8d6d0b3113fe29d89d5139a1c7c56e8b35136620cc27f85d70fba198458285430e4e10d4167868114c6114c4408a7914b207ec0ed81b4858b274c4238af713da235435f88df059e0b144e24a6595ba26cc41989d3108e19345324a6994f2296450f4a6785b622e2532c9ed11aa1afc1674a6395ba2a1423a86870ca128b623088b91459295e19d83df0c22116c276833b07be1014308879d0c320d9c26747f9817e1fe2529c7491d1d01fe0fc807e949b175c3ee814683ff095c0ff422b885e10c420f87cf013a08aa51ec431083e148e15285228137107c04d464d92be19323f9cb0b13b21fca3becbcd0ef928e62fc85ed038527e614289f89467178c2fc8a52945b2a1444e4a29950a11d40e449bd8fea26f2511c35d11f226fa50bc6b10c691e76276879c922f070c2fc86b1142d18863108916926f27944988936943b1c7c13f85449427175c3ee8434942315644c94a0d8d5217ec12c808b09610b260fb82c8940707e416448298c7a18ec3e185f910521e424ffc71f04fe1d52144c2851de227e2138c271051127f63af850e9223244405349fb8fea16e44de49f98522269a453c4ed114d27de73b89f58faa24ea4f5cbb30989081e59c87290fba081a1b4c4d306d127a60898552930b3a3c4a0cea511f121561a28854829f33f40a78cfa91fb16a477889851ecd215627484c28f5325c447e88550b2a1cbc2b04563967236942608940879739bc47a428193ca3b7a133c9d30a7508be4f48f4f1f3a2cfc6f28b3b1ee2144c77e8a9108ba1f646ac873d0466002c59a83f916722b7438f84c113d6334c4d982730aae2cdc24586991d0625ec0f189a31b6a030431c87c30ada339c0f787210d821b2c30587f11ada1ea46d8847d1b9212d44c9897f12760a1c3a48e8f0b0a27b476982a509660f2c752859f1b4a132425285611cf23a2c4b889e51dbe169c2dc880b0aca16bc2b1828104ce0d542538f671eae0d6c3f489310b3616646dd827509da08ba4f6caf7108e21424f5c4ff167524e64f2893893d32cfc2428b3686d30da41b784d10e96) (ReplayFast.packedGroup 6 0x107c3a04ae986160fb416a49f99dbe25c44fc46ab8d5618d223ccaf908f127e679f89f895cb2ce433d8abd0a1d2b8e54681fa90b7216c59d43e383e60f8a4fcced30b721a744fc49c79676183c42d41e59e7e0792090c121138d0efe41a837287733ba41dc83be83cb3d0c7a783f903c92b8614e837295a72b4c59c4adf8846110a02dc05b05dd0abe14d82ae95b72efc44c4ad38ba2131a4e8c3db039a016c4e84ad18c72275c05845038a062f8c2804acf874e0dda17fc2ff08c52b3659f843104c5204640881bc80ff021403f4acb93e6098a564c08506f11fce3fe8a8f0fe52b1e340871f0bc12b167b38f570f9a202c561c36b1de9125624a8b389583005c00882a509da0e4a55fca8508c12af6211865e9577104c20289a4957313f41d94791904e1e4255bc849108e0e5a095c13907fe04aa55ac08b06ed264e4c9893a9567104c4e983989563022c2b4850e80d7019c03581ce955f1f3c0de805d02212ab659b84850d9a1234555cb370b86071c0b9878e90bf217c17b4109857e0422554c1d30b860afc553c08902152a962e48294931f13f44c7410389160b4c38041018202040c0d94aa38c8607a2550c09d0afd18063e7860b0c0206f2113c23b0925088e43a89a480430084111822716952a7e59d87d70fee14d254ec1cb0d860f6c3fe86fa81f72cdc24580fa9537121438041498c6e05240f447ed8fda2d02532c7d90cbd207e59b848b00c625121f4c2590fb61f7440f8b34846f29944778236829702241f4814b0209010e027804307311f163e2837491e712a459b8d6d1aea23ca54ccdaf1b921a5254bc01f0032025c54ac2f707310cc619882b90a9102de1d38097026602da37ac45304b2012c37a81b09527025c2a6804f024d264e13984a91aea25ec6d8847d13262ce2497c92f1669129e7b38271894e09c2545c57d15061c223fcc3df0ff1165659c81490b292a2659f8485084a136249ecb3f08fe11bc23142c59d061d2416248c591be204a0dbc133118904a60db8b3481ef070409440f381e603dc0d8478d9da624f21fdc40b07f6205206ac1bd0b7a035237ecce70d9615521b6c78d02a10d5673788e284e30db437e8355162609c2333c33309d213320f3c8410bd907866bf8d81166e079c0f041258146199c0924a7d865e170244ac2f70f4d1bae1cc8413119503ee0eb805b07b503d607a80fb0a791ba637586e9112929be27482bb125a13f2532c68111e208da49bca8314991fb6275830481230afc0e380910fd9099e47d8266863b08ec49b42b185620c72204c413081202c2163c3e1058e1fe2509c27b04dd24565798914942310c43f849d182e2071a4cdc5c303a1263e02f81bc8e232ce456e8710892b173c24a49858d361c5c0f4494584ea13e2429c9b307ed20b656e87108d671acc50e45218d821482036c1770e3a01b40e54711950620b20b7c4f302dd1a1667e8cfb0d0a1c42191c05b06460c720f0c1e1038d208641088528ff709d418045f38c761fea153c2a70be524de361823091e71a84475c6f712f518ce03182750c651dd63ba8be70eed1ad635a8a5f143521be541886e919f13945a540739d923cfc4988edb0fd23bdc405828500e521be6008117047d092e52c8a5b049521a656e891690b71f6c33d853084bb11d412e46a18aae1a8447b44af838a12ba319c40f0c651fc6245838087ab10041ea47539b4a36bc5088b388b331f7431585308ac7284c59c44819bb221a20dfcb37037e122c59f422f822609cc673861f19a506fe59a8b370d3235640df8b410fb22cfc289822f18020c3c2ab897b1b761cf41198db51b8e1a54005856d1bca25fc14388fb1da63e7477e84851e9e3dc474184b30b3a0fe479f8de51b76356439e82331b6a371c34a897f1d062ce46d28daf0faa24ec3a4848112d2158a21aca5517ba2942117c1bf045e2d020dfc1bf167d0f5e57b89d085db1cec4c242c59d1e0a02141c0a50d6e27fa140ced3128904c63a58b4b04ca04c2121c7f70ef506fe5a080f1037e11541218909080a02fc363424396722cd40df8b37090a11d44198a8515ba1a1c7b88f9d15222cec5a080f109163bf4600859b086a334c14041bf9f3a2cec59b8b4101e206fc59c8add1066122c4848a9111f6241c4c78283017e1014121845b0d8d090e24584b31d062ce42608dbb1ab21cf41198da51b66371c6ee800b0ae22cd434c8ce70226155c4bd8daf0faa21a4143859d1b863dc4242846114ce0b147378cd30e763794747886f0b3e090a141c71f0ffa1fcc2f48a6b0d0e1a4c53f85f90b1e17f2121cb391b4a2cd434c8d5904e6155c4bd8daf0faa39bc769828307ae379449d85631cee29920dfcf3f1ee2122c60088fb1dfa2ce424283f9098236ec6ac873d046636946d98dc71bba002c2b88f4f166a1a64548875309162ce456e871f166a2a4402481bf0ffa1fcc42d85e913ae2c1453582ed14be1afc35b86a90b32149a0dfc48b09663a0c59c84c11b76356439e82331b4a36cc6e38ddd001615c459a86991ada35d44bd8daf0faa21a4143859d11f63b4c6008efd15ba12141fc871f1e9e2a4467382430226334c6f289690fba175c315893b0ac61c9c0df8749131612023a9ce6f086a160c66982730aae25ec6d7826d1bc9166e38f8a6e8b33076c3a9428189663a0c59c84c11b76356439e82331b4a)))) (q (q (ReplayFast.packedGroup 6 0x2c6c5698b7f14d52dee4eb85e90b362a445fa8b7a95832b0459c429b85360072560c2350ea625a459b800d1746276e5cd8715056a0054102486393ae210446542b5967e122c59842ad881e028415a8ac080ef0ab443180770a91154e13985528ce317dc4ed867097471f641174b9f967e11d457a42838fba175c56e828281f303e408843d989d2037c2a441a985b20b7c102415191ba236c0d483d902a12e6e0078017040901363c1846900992e6617482eb0409210e1a28842972f18ac4be4763967e11d423242038e62090206acb3f07021f64289806f8c56274c3a64057859e013649986a280232cdc0bc8762801b015c25d84a300de080c11a8b3b0ea625a40898ce704e6334c59a8b370c1600ec00881eb001a26e459f80d508ae18840268207022d04061eb87d2809b1e9c59a801d0b92040402649cb925e2c524a9c11701e10076011801d112924ee4178a5d16c522f645e859a918b231446f8579169d013659a804d06e6170c07e81b28fab1f4c5bc4203967e10bc11a820480df01bc2128b3e80df01bc11a820516722cd411a8b370c16017400680571bca24ec3ea82750406116c59f4205840a272a038c07100ee0e723eac7d51b4a36ba102c5d312a5080e0e282310c5205ec101817f04092d2e7698a2294c3045c29d490992fe379241bc7d513951d4e3a9893b1bc90af628982bc8a8f0f3c30844338ffe1a02183c909068a151a10ec345086505565a58a61060d050e0a181550709053606f82f704a6053410e48239682144c2e982bc8a7320dc4118538972b371c6ee4b939d0612cc4c14b918d6e1c9247fc71711fd288e737873b14452e3e4da8b8b8bae195a5c4caf9130d293e5278b3e93f33afc7698e6f096639dc7528e8b11f227e2511cf3f1d0612cc747859d1445293e24582d307e110f64f98a91087a2952222c9f30d8611145274b878bc610d21acc35916812e165a084e906ad08a657c86c3043e08a2597c17103a62cba5c1c45303611f8e3f18b390cf61ae45c0c5cb0a1d2dfe5b289d096fb0af45a04b7b84c6119c54289b9059e1a8c46980c3112d011602281d703652de64dc884a8d431a8459a4b7793622d325bac0cd11a92dce59f82e307652dc63ee872696df07a413f85ef0efd05163fe85f702892db659b8063166e05dc247823096d72cd42be851a96d317e431a429785360a5a387c1db0e1e2cd25b3c82f03d11246248826e96cb0194548823096c7287c5ed8a1a96c3269460289a28e131ae43844b5f883e2d025aeca850c5d288e7528a2296b70bdc3e24b599522119a5abc5d103d11c1e59a860f15061ae4383451790fa21ec28b42d182ae0b4202dcb3703ae016a491c5cb0b8d1a862be85168abf1c146d2855b04e61a843a98b391246157a5aac2d3166e122c1c04af3908e2bcc5478a5496a72a0c50a449596721f6c24a481d90161fa4149881c96a3274c4654acf81122b3a5a7cbef112d2a9655281b296931ae43f2430f84e60c3c4dc8cd28f533a2c4b887a91d312d1e6d28b390ab22d1611789688b630b6c34544a79eae16c425349ab97be146a0f2cf5703c90646465819111a50f161e289bb13552d0e59b805d0ff52cf63ec8b3b0c7218524b9c97303d10e7e19982f7073d25b608b896c86b313a41ac46a785be1a9a543c77b01de1dca49bc575126d208654388208a5f1754297495f8bde257c4ad4b338b361ff430b4b31967e13f41c04b2f966e07345b481ce91ff1a6c47f81e092a72ce46d28952965b2cfc289843105b61182539cadd0f0e25cc53985369657287c542846296532a145488466964f10742334b258c960b3a591ca8507e91a465038690964313a419986cc963f01640884b1d85d6182a58dc42309992a265428a889633022c1064b1797de226a58ac47f09122d2a393cb390ba21c9a588c4230c692c3e7b88af5134d2c365138f4e8d1f237c3474b0993662932583c33b0a262af2562c71104ba2cd24decad303d1239e79f8ee10b4e2b0c4de45a99d8e3b842d387f50b5e2b142d447a992e21ea44738e96863717bc18d895a96070dac7784b0185c62bba306c6db0c1927ae5a089eb08552bfe4e1857d150628b257ecaf909d21b041c24afb89da028413a8075024e010c0e34ad78c562c2c4ea874c8fcb2cd430785168e2b2cfc17387148a2b270c56b8a7f0fca145257acb3f090a10942334af187e21c4459a4aef86761fe2576c2db07e12bae13a806303a12a9e15f8aa7038d1bfe59b84850dfd2b6e56d889c919f13744674a9b83ee07e427e4a0d8afa1f8c32b49d1859e0b5212dc25b1afe08cc39e8d591aae2e2c6c0491d866e2472168c9d1166d0b1e16882c693271984506482991f620a2196c32d132501b60368b368fe31fc459f4283815a0a0a50eca1d16710db65a0833b0a26130a0d4c1a906d9299e54d8b3e8ff71fec59b41e793de079a508c9ef0f2127765088b3e928b251459b485385c6214a446c8fb13b916662cc8b3a87e3223459f425d85a609720ffc3f103fd280e5018b4085930b245a0485590aa2d023f3ca67167d0d5e5a083570985140e2818b3a80ff0d0403f40b7811202da081c103167d1df63be877a824b08ec09246798fce2cea172c2e50cf1017e173805e87730ee47734019803a00640f043d18046007c0f043cf967e0bac17483d1079e0f4c5a085d90c32) (q (ReplayFast.packedGroup 6 0x36946d7416b943e36d443381df12fd058611a8b37061e22f459f80bb02c2339c08988f282c32d045898bd5167e23cc139876d19a60cdc4c0816102d6275c5a0807f083e1ae45418abd105619744f5416b8dba1f6c59f88630e66228420f416191e609cc669816b02c122f65a089df167d197636e858d0cba28342e885cb150617e431748638e3e1ff428287fd0e3e11044eb823504c62a4453588bd069e183c33288628edb044c1398ce719a626e45d843c79366045c1e3430f861e334c13988f31bca0c3c6698273095208cc50f8db510ce25fc6d28a988d2b379413984a9046623cc50f886712fe1a54524447d99ce1b2c23e46098d72178c4198add1441058654186b9049215f43ee81610c121ad416785d108410d4e4878a10861f37945a0830f0c3e339c08984a90466287c6da886712fe369454c430f969223cc3b68b3f06a60c3a3b6c76d167e16c4289891e9693339c08988f293bf144c4ef435387c20d4c16d85130c2127ae43c82d491d32cd43ed8b488d2b35b459b8ce70d9623a2117cde51ada096c6dd89eb045e219c4798694968b35b412d8235143e3794433897f168a2922593c405015519566d28654962f1d742a14b038ada2c0a586c97f10cd2c0e5d188668d2b1a544bf4a71822612a2524cdb51b62077a523c9b5022e1882521cdbb09822e5250fc00b1b6a15b234acdb51b8e1a52135cce70d9609aa4f5cdbb001615c42b684c11b4e36ca214c4291669010e04b8043024d26ae2528a7092733a0c7458750925726e43158b608a33146459a488786162d3454688d48923221c1fb441584f61054248450d8fee2b1a137c27b09ca143413748b7859e2c5c02b489580ba08c23d7c2f70f5d224e7a78b0d145e235240cc489082209ba400c48904dd1e5e3ff8150890f16dc243454787be151a3b4c30b07da2352355c23b0c2919be19988948cd73b4c34e4609937215f444f45118a222f5428245e99d7e16dc581456989663a0c737873b1d1e3a942cf8ed3058a39dc745897112722c4c59d451d96721d7c3b444fb96ea232a278c8cb11aa0194234823104761df2270c9f304c5110638f87fd0bd110665a083450a2613321bacb37102a1e3a1a3cb390a82143c3ef82d68027005c00780131682107c411433d8116173c1f78ae080232cdc031848f0021093617485bd0c4e021420c424395ee224a096ca830cdd013e17182db059e0dd459b84850d56090c16a806505d62e84027844105c60b6c16786ab0486013c31a82d517420cf4126858b015e07a43038347105e20ec299892b075204b2126c2e3059e0b5412186ab009e0932220c5bd103207bc0bb871d039608ec1f2844100ca1c7411d8b37090a05dc0e581ef174229145948249143607a441380c30196070c59d89450e6a1dcc05185f5080a0cbc2a685c9166a15a428d44418c0e235406180cb109221044238a491676070c4a284050e6a0cbc5d285c9166a2a0c214c9ab0a390f9616782d50b1602bc3038b290cdd0dd65218a4711a90d1e58b8338849b07b416d8635166e0b3c5d0834706ea000c0618b3b049a04b417b801b166a2a0c1658733176d0dd659b8ba103d209245428af5168109363048b38825b108c096802f13d504b61bb837507ca20d444d40d1905e14cc1d4404f85c62cdc24282cf0d56090c16a806505d20bac5d084531766013c42488bf108e291c524860714d6162c2028bb90b7a13ec12681ed12c2027449a812d0a9a1abc22084f109c2099403c8bbb1669013e5d9845305c62cdc24282cf0d56090c16a806511aa291452188b70b16013c06881ed166e287c0e186b1167103462de81ef0852251438e8a1f0daa08ec33581c2809f16342c580031486291459b848500ca2e84202880103da03441a3809d126a04b42a6826504f62cec03c804f164e1ccc3cb4b27966a2aac03a83b108822c9a400c40508a62cdc24280650b7a05dc21489450e3a072c36a823b0ee6028c197854d0b92200459a48b783d22ecc1678b3705c61aac41788b7150a2e8457a8b40977710742334bb985c6101416782d5166e12140328429128a1c7436a823b0ee6028c5a0834509d20e4a357c6af0f2d287e5088161143e2a245a047978f2e2ede41381c297672f6c59c46ab947e28dc46a4243945e289c46a415182a2090c185444f94be1aaa1decf3f1e861b5c589844e87770ef41dd88149763275c4d4446b85b6144c2354955802a004c4aa402380c60c9200dc023003e006c2428aaa975f2cfc28987e6975b1ac43044bab80fe107a040cb35010201f454185750fc91fae57c8356887f2ce43f5843e974f12ec25187c4922b2cfc16983b290072a3c4018b0b1229129e3e684a683cb3d3c2d781e484f309e41374afd8bc617e457e4ba5873615240518af90ee52e8e54c897e906f09d441b4b9b87b620da5bfc42b176a0c12597cb3f149e2ed408149698826275c3e0486b8d8608c2404c423099515be2b78896868713b419983428b232cbc59b4045808a2cd21f1c3e3077116162c285910fc23a3a3a9c4e910d500360068ce7022620244b4875296f7369454c4b1b84fe1782560c469167100360068cd304e620244b48752801b2b0411a8b3b0ffa1d4c4b4800d0daa2ce45d1833316f602940568b1b15f22e344c34b1b963619825bdc33316721f744eb87fd0daa2dec5c6820f0426) (ReplayFast.packedGroup 6 0x1b2c1ae88a111ea097c4a08ec70bd2168c7708ac305221fa4149835b0779016e59f805b16da13f2157c4b908120cdc47d84e90e59016e42a85f903d627bc4f8807b16822cfc59d87c30a161f6428389f3166e018c38e81bd112a2cdc15b8b3f0906006c02d8465004611bc0cf81d503360cfc15783d9038e24ac5b089bb10dd225641c8b3890df02242584855804e03744f789f100f62d0459d87c30fb2028c4d0841312ae13a415d880c8ea7009c20782bb168213a405185f710191b26274840f05762032189c3af168101b615d84e9066620343d6840d062601b406f407b96762cfc36482e905d62d042898027014627bc4f9875309d210641a28b39166e1214202826f0866153403d886f16821d4c1a2802701461b2459f82eb13e60ba428988550daa10142a68b3709d210cc24280d70bb61e3c59a85c890df17e441c8af508e60eb23dbcbcb11691d4e5a0833b16822cfc36487b716721b540138b370ea617bc1718a3f146e17d42fc84850a26290451d89ef13e62a2405f89d309e2232c027844b00ca02bc30b84cd024a23a411d84d109a60fec1c64839966a2a0c43747b7966e1d4c59f86c905c628fc51b8b41090a144c52089f30f6e130c2258b390e3e274c27847b796820cea3a9cb3f0d922d044f984eb0c320db2364cb3f1682144c4f9864f166d176e2668b3908461ae43db45498572208a29bc4231055124e29b896b12ce07a2013c027167509e62088278804f2cdc5208a3b004e08ec13a86fb167110ce0bb844d12ee06f21d6cb370f1e0dd41d583ad0b85040e28987d90161009e51b89f1147628fc59f802713de1f0c4f28b41148227cc081801b091a135c2748333170a124c2df85070a1613442a48b3f168213a459c871f170a1f641b689a106662cdc3e98433143e01942c58775071a09fc3c48005016e170a2a4c7530a920ffc226837488672d4446b801115821dd2081cb35004e27bc4f887c313e6040c6b680271aae1cf43fe8ce702261c145f38b3513de27c43e18f71167e3e745a089f309d20dac1998b8506da3cfc2df87d91dfa2ce46d284231bca1ef426086b90fb623e454c8daf088625fc2fc86a90d921d743c4849513d61f8c41c8dbb1d7e3b4c5908cd31b861b2c05b855b10da07842b085851cf20d74450823d0b4225044b887f51dbe19ac77a897482072e143ec8b390e3e1852013c9ef13e21f0c4f28b3f168228fc5208a3b146e302c4f986d5166e29243b98777004e17e459c820108660ccc27481eb04762cdc36a8b3f084e098c28987d9093e1ef459a801b091a089c08185db006a00bc55980b116b5176e0de871d00ca2d4446584130ea510ce2ed8af5150a225423487850476006c24684d711ae10cc2c586a2912b2cd4437c57511d1176e11d85130fb21ef459a801b091a135c4d28433935e10ca26bc41313a61d4a26ac4d704fd10ce11d8469136e2354219802314f213521e2caf504c62a1423482cb906626cc44e41cd906621ba013c0271671016602c8b36805300a40ab8059839a0bbc0b9805905ed00a659b83310a9206f42268894804f28ec36a8a4114921dcc11d877713de27c43e189e5167e0914013871d00ca09a451f8a3708d22342013cb41066613a40f6823b0ffa2cdc36a89ef13e21f0c59f8a3f146e009c5a0833309d207b411d8b3f147e28dc60582b908d200a427e88d111aa104c4e98a97073a2ab40688b35085209fa014cb3f084e0ae45a0833309d227bc4f887c3147e302c4f985db106a00a42348a830d720b2c415827f0e8e034413e854880532cd41c082270a261f644f58548804f06f402e81c504620e3422683c5166e017427e8027022211a401488d505ee274c2a443c5875e141c285849f02ae15244e9891304fa0f1455a442995061ae42bd80cb085129265a08b3704ea05e459f8b4303ee07e44f28a3f146e08c4008806511962d4420980a10e6d287e0508b3704ea1e6c59a87fb0022124c0328ab3119528464e9891312b527ae4e989131341279659f8485166d266e77a8971101619ac4c2c7cd0fd20ef24c0c2d313a613ea3c5ca5f0e161e2a4a9c57d1372225a187c4851335041e6e18480811f01f40478b390cf612540468952806f00dc0834161966e05841878b3f1626293c2458b351aae1cf435c8a831302044c6738985061e2cfc5a08161162602ec169848b00fe107c1c049859ada098c6ba89f312f6110412489848227044c47b8d6d13d126061878b1302c2293c6ab873d1bca1c146d288f8923f355c4f440c5818a107a47cc56b16051e7e30487050ada290c5864799811a2bf208dc799022a046c3cf8b4d07da07d2026c785009923ce75388f8917b3a9c4f2459f9d4e167a3a4cea513c916163a4858491431d24748473b8e761612433c73b1d21096e12d8db290c7096c6da400b84b6002a119c2331b651c161198db48c1308cc00545598e0a15622adc7050ab5155e3828db084e709cc2ab44a984e612a2089c1130aad0cbe5418608849b0cbc12645398a72070a357c6af0c690876276821c8fc701f43f143c596260f123e3cab9167d09be208826e889f27c4227402380462cda15ec2bd16811db65cb8b3a8a8f0cbc2a3473595b21f1a32ecaed167d0d2e5a084ed03f20d2c5bf401b80362cda2dfcb7f168105ae2f887350b7d05860b08d6d04b505860b08de502d6))) (q (q (ReplayFast.packedGroup 6 0x3bf401380a31f3a2d0451f8a3b146e27bc4f985070fb2142c59d8de5045e1f0c38f879b166a356411a87630d321cf43828e6f148612cc19987b712fe167467388a913d229d44a58dc310da39dc74589710e9203540158103082613a42a680750866023a111c3af1681035679f87631cde36ec7b88ebf1d8e3b842d38ac30fea202c3e683bd0fd219ac2f480d511c6334c3658a6c802b27c44f78b37002a1f0c59d4015802e00542fc81eb0022016c01380a3167e2d0451f8a3713e61214111823f146e28ec51f802700f6004402d81c90bf2290460589f313a62d4446a80bd0c9e1f6459d89a10a0619e438f89470ffe1d643ef857702a108fe39b84e90572104c2088397119602f432785070fb2140c11d815700b1088e1a48b40839328dc51f8b410bf200444f8805b004e2cfc4f78b3b0f862cdc3b7848504ea0ebc3ec88390a06006c24680bd09ae232a02dc01100f6009c59f8a3f147627c451b89ef181627cc0e4845d0fb2116459d87c316721c7c54f805b13a617d45b088cb11aa13dc2fc89b708d2251c05e85770a061ffc185405b9682072459f83330a16141c22e8027014613a402d841315660e4c226819880b72d0427481c90fb200444f789f1167e2cec3e1833316721c7c22c845d00b6009c51f8a3713e6232c27b866501ba24742fc8921143e12742968b4109d2009c59f8a41147627bc0f885e7150e17e411d8aad10710726111844b168213ac0e48a3f002228dc4e98b3f166e12145208b3916761c7c2784223804e07242fa85f903d600444e98b3f166e12145a08a3f148228dc4f983570daa2ce4111829902ee07dc278422393e6004459b8b3f00f607244e980270bde17d42fc8a3f146e232c0328b3916760d5c36a80b511aa2d0451d84cd08462bd45428b9d07ca1fec30b86a90d0e1e9411141c9966e016c0088e8300f63bf401380a3167e3e745a08a3f13e228dc4f78c0b13e613a41998b85099a1b542118b3b0392035c2f385fb0bb62cd400d85ab047e2184068879309ad08fe167860711aa000c4ac87ae839335b46d2825b16721b5479f836b1da63afc7b88b3f167637943e181c9001a08d457a8a99121223e45ce858514a639bc1ae84b31cee16844a08e8b0fea3b7c4cd408f8f1e0eb41da85c280b72d0402d84e91681016e1998b3f004e028c5a089f300b6104c4e98ab307260d9c224844d099a141c285819880b72cfc02d8b9d0022009c5a08a3f146e27cc04788cb167e2d0405a8b3702062bd2047c5f901b2040c59d808f04c5066659b81570f1d016e008807b004e028c59f8b41147e28dc4f989b3005613a4199805b126e2cd40cc841315660e4c1d283a106ce112422686670a0e142c1ba4199967e232c05a80af166e040c52b8af480b7028c4f889f30bf2045c06c89a313521f645598367099900ae47d89d3109e232c06c80b50bf100465a0802701461b2401588fb00222cfc59d83b312ae214a015c02b002227cc5c2402b96722d040088915055e00ac3a98ce714e236941198a43004e2d0405186c90bea27c403d8e6f00b61b542fc8011148228ec4f78b3b1bca1f0c4bf81c91ab2003473b88a1047e334c3658198855f009c5a080a30d9217d42fc89ef10722cea11fcb3b137224ac2b98b0b160a08fc3d98b370ef62bd411b8a85112d08fe59d87dd167e141459b875915ea110c5048a2883333afc0158dbb0ea6339c5388609098215c473782331486160c6f2897f0e760d7403d8b3b1dfa3dc47ce855b0332158447a84ad1d8e23cc2f485b71dc21fa477b85a710160a4c1ad83bc83932cec35c87db0c1e14143ac8442833337942608dbb1319016e75f802700562d0405186c90bea17e46dd80110ea6339c538807b1dfa3dc47ce8a0714023cfc0cc8a01140e1b540138b4101461b242fa85f9167e27c44f781c905a608fc59c8b3b0aea26bc4db8ad50f7a1f6c3e1860f11322c2c282805b0e1107264f980110c9e2cda0cccb351ab2003448a81131cde07243828e7719a62ce46d28a430d962cec6f284c10f3e25fc2ad873b114215841ae88f5095a3b1c4798ee11586169c40582850f9a0ef43f4898d0bd1016e0cc815b169900ae5a08011167e27cc1d98a9b1709004600888550bf227bc4f8807b16822cec3e180270146016c03682b700561c7c59c402b868201b43ec8b3f0c2a14d459a825900362d844dd89b9017202142bf802b055e2a9a15bc341167e2cec3e187d9014608ec3b38b37056e1ef459c42b7966a008c4958b61137602e4042857f15520abe24f87be80db13a415d892c80b72d0401380a30d9201b402d823b13de27c403d8b3b0f861f643a98ce71f3a27cc157871f16710abe5b08dbb1bca2cec5388609167e120c77e8f710c2a2cdc6b68235166a356434c89e90e0a1c0479f894b0ada39bc0ef8319125626cc4bf8cd31d7e1cec365835d065a29b473b88f5095a228476388f31dc22b0c2d3880b050a1f341de87e90bd21a646dd8b391b4a130412f406d80b608ec6dd89ef13e201ec5a08b3f16761f0c6f287d90a0e1d4c6738a710c12120c77e802701463dc47ce8a4114760b4c27e8e6f055e3afc0368b3b0e3e2ce2036c615150e1e8459b8d6d046a1e3c59a8d590d3227a438281d303b2075c4a5856d00da0ee459c8da503be0c6449584c10c2e20dc4a1897f19a6106c2c28e770ac2) (ReplayFast.packedGroup 6 0x84403583930d4e104c1e6874c80872d0459f804280d708ec03281cf071a0bbc3618a9113d9010e02181150fba01ac09b85990302022c15184530dda03f20c0c06b03a6075c02188650f1202da08ac181084604520d2c2510ace1b9208ac7dd137218ac08a85d10f0622da08ac1470cae045445b41818fba03b44dc8373106a11a444d40fd81fa1e520acc1d303ae15bc57d41378b920a52053c525017a0942035c4190b3202f411d806505de2a441c681cf08ea010c3ee806b08460edc2e587450bf2029c54880bd0bf2134c23f848908ea037c0c088410c1e097412940a7842e20d40ac8a1880d7166405e823b00ca0bbc548838d039e1b0c23a804306e60ddc5708835026e17442e587450e8e17e441580a70d261bc40f4800316b601ac094413784760194177847f0912069428380df04a61e241458136834b02f411d8065039e11d43ee81a508ea0e0a0d2c50f15aa06944f985bb0bf2132c16f81ed0625069611d806505de11fc2448475087e0ea441a823b00ca0bbc54881cf0d860e3423a8253034a097221fc0df03fd10663ee80ec82b3056431587ff0302187445d89df13490ede15184530dda04a2189c055037906963ff831302b2029c13f81810c26031c06688bb03490e0e22986b902510976022885e84af1d6c13f883b10a107d64f88806834b26c40fa412f93e20e0a021c7dd034a172409785750846010c10684430b961ac42cc80bd0fa6153c0e141bb8c56121421284d709ed0696021823b00ca0e341778a91039e1b0c4f640439682010c59f40ed937218ac11d80650116195c07080ed0cb60442021c0430fba06ec2e481a48377010c2cc823b00ca0bbc548838d039e1b0c4dc80bd0c561f7410684f50ba2172c45b85f90d6e297c1c2844314a22be421188bb083226920d2c9b9041a022c2e883770846110c35b88b68087010c59f416d952610441ff8814808701943ee823b168205b45da89f31bca3b4c6e8836b1d7e35b46d2820d04b6022c2e881a503ae074c0ea85c910ca2d6c09784230932134c2688835087e1a4c7ce8235168a2a646d7897f168e21b42c2835d0b4206ec58a87fd07fe010a0ddc36b1d7e2cbc20d8f3f08ea3b4c7418a5312823b7c77a828503290696032823b0b3215fc3ee820d01162d040b6842f176a10c44f9847505de116c7b881a5047601940e786c3064a0bbc54880a71d061f7410685cb0ba2022c6b68da504b63cfc23a8de5017a3b4c6e8836b1d7e18ac1d3859f085a0dc441a8f9d0b56110c56a8ad903761bc44e384eb16c6127c52c87f707d906ee11a8b45153236bc2ce897f168e0d7443685a114a6250476f8ef5050a269c4058a7d1df906961bb85ab15bd065632e83b682db01942cc80bd0afe11d46f28ed31ba20dac75f8d6d0fba3694106825b011617442e585f91e7e0974032823b0b3202f4315857f0fba08342e5808b0ba211d41d285c9039e0bbc3618a91091211fc2cf8ae106e220d40ca80030b1a0bdc035816d00921f3c0dd8257123106562fc80a7146607a42f18af9034a1adc3498a510a4e286c20c8ad515b222ec0ad819516ee269212ec12f06ee20d414f8423088610fc349811d046a2d1454c8daf12fe2d1c436858506ba16842d585c3017a070c26884d30bf216dc12e88c91166125c04b88608b6f21047ce81d508360fe47a784751da60dac75f80651d06294c4a08edf1dea0a142d785b715222c545c3849f012e04f425e45b787f23d3c2358efd10161f347ab8f671ee209c22d5c4530dda04a22cfc423088610fc22981288aff08ec3ee838d0b9204bc14f85c30aea21cc20883ff10ba2d022bacb1906ed15be208854d87fe217227ac20d0ba2022c4dc89f30476019445b80a50d6e110c211837306ee20d42e4889b039e0bd445286c309e913ae0f485e30d6a1bcc29343b789d62c3a097c7dd0f4e085c2118542812b0254099812e847f2ce456e820d076e08fc2a040f181e2098a27ac425127d13c609d8b8e89d73bf440544a79dbe168c77a87f51016129a034c5b700d23bdc14884b9850a129a24fc84109f5127673784ad11ea23cc2d440758826274c0508074890f2cfc245838089071f745c5445d96e22ce21cdc1c30fa621142f64395872a2ea41cd400f801e174c0ae445981862262034c4870bd1019e03480670369112638882e5166910263bc831d0eed0f964bf8de487b32a1c2968772876b144c15b43b188ea11aa1d6ced312610eae53a83490b3d0e5e15d84f5081e21c21bac94111e60d263f08e8a86271ae456c8a8110550b463bc831d0ee90ae659a8a830d410ade59f85bd075d04d609a8b1e85670b3c2b7839084e709cc47b8d6d0aa50abe59c84c110d908fe12c8b828447108c21541c995f213ac52a40d581aa2cda06dc97b0dee044a06cc35b0dad03561d383a305a101ee4a186f70ab5016e13a867280b3170c159802b8b860eac1d88814804f004459c40159672004659d8b37004e004402d807b002a2cfc59b8485004e004406e80d903da016c03d80a3168227cc3ed8b35071e182c28387d90a16268419989eb0826153439b83a1074a05dc1ba401581ba036406d80a3168200543ec8312802b2cfc24289a1066627ac1d784130a0e142c2a6853502ae08ec02c4011966e016c1118d6d167e121400a81c9098236ec2fc81eb13e2004403d805b1d06)) (q (ReplayFast.packedGroup 6 0x175c11d8065007e104c4c58991012e3bf479f880f0d5a06344a6879d0f3e290c3fb897f0966231c46188ab11763a0c57f859d1ab227a44a589f5024e3d3c1fc8351058a10d44f980f0824f13a4556403f80862cfc5a087b3162618ac01c89b5022a08ec03280e3007e1ecc3908116807f26a42028935007e0a0c39081270862107c35d85dc824f078c0e182450a12049435183d3157d038e4198add167e175c3ee85731452049c08880e501c620b40d884530a1d010e3fe8b41167e010c3158039136a04542eb8169106614540b68207022d05b64d6880f034e1fdc14188ab15b629e41f684db12e505a605e8598808711d43ee80390bae01244da862b1576045411d806515ba00fc021809715fe27f42e1800504ed00fe289803e82cf0cdc4d483451681049e31587dd09e104560638114807f101401f8935083e1f9a08ac0c3090503e64bf8de4812f08ec04b87c0807300e404cc333168100e63fe80390476019404c40ed96820d2c20f8a648133039c07c405191421272023c9f31171010e45589a4807308ec3ee8065167e2d044dc8043008e172401c84230ffa198456980510b8600140f480cd0af203b41bc8835113500e601c8b131bca010c73780470b922cfc7ce87b306d63afc34c8d6d00161f741bb837b011603b441a80af018615f46ac823510c615b418c80990fba011c2e4837701161d74106409994861ff44bf8ce70e7627a41ae894b13ea39dc45083750b4601ac39081151ee222bc4648adb1d062ca44f9809913f1045608a875704190456035808b04ae083204cc625073501ae5a084e9084a1332023c043137208ec3ee806505de0e340e78a910d86011c211866115a622dc02b80af0b02030c2be8a85022a1ce2023c065047600e459f832509663a0c0e786c305de2a441c680431cde3e746f28f7116260dac75f86991ada002c02380650476073c589821306c1011e6dd84c10ffa27b42b88ce71da60c64538859d1aea0d744bd85a110c6290c4bf88a913f227d46d28dae80872d0459f823b0fba019403584230086075c0e987fd00a2170c4328005011603b40618276808735b400580391682369412d856d1e7e2c4c52784b3167e2e7c74184751f3a37947b8836b1d7e1a6411d8065039e0bd4361804300721ecc5898b3f16822e7c11d8065039e1b0c0fa82f500d6108c23a87dd09de13b40b180990986049c02389f30ba2162c39285e302cd010e52187fd13da25fc6738ed3050e29c42ce8d7506ba25ec2d08daf13ea294c02141678d6e18d2035c06b0b920a52035c03916262cfc5a08b9f08ea37946b6823b0fba01940e782f50d8601ac11d8065039e2c4c109836080d71ff44f68ed302ce022c0768581018615f412b806a82cf0dac75f8a4f1d0612cc6738a710d3235d44bd879f0b3a0d742d08863148625fc79f8b3f08ea2d045cf8f9d1ee20dc457082f908c210c42e08efd0fea269c4058ef51dbe250452989f51b4a36ba0b1cb3f03ee07e4251813d858222e209bc2d908b61762093c2a308a61ae40944099967e11d404582a30705011e2768b9f149e011c2e885cb0bf2070c4208a510bc6000c24f82f710ca02645594047967e11d415186b90ebe0122021c9411dbe3bd414289a710163bf416d8baf165a10bc53e40399682010c061823b0fba019401c804708461ff4569866103d200142e18051167d011e3ee80390b92010c0618acf06ee170c045800504fe083201cc0471522010c06180af04761f74032838d039e1b0c01c8423022a095c106403980722cfa08ac5d10b96178c2fc8b910c6903f6770806880d71d7c29f4039847601940e786c3071a011c5488043007215f44dc80c3015e1f7419287350ffa1fdc3ff825704a2164c20b806b17b62b5418580fd14f2282c08a8b37166a076c38d411587da1c9c293860681fb2b6c41a837301160832035c7dd00d6022c106406b8fba0dc441a820d0ba2172c2fc86930e49011e59f87dd0476019417780430186011c211806b0b86001433089bc80d7011c11d806505de1ff4028c4d303aa076407e885d119e142c40c40478fba08ec03282ef0b92010c061837701162b3c2e1800504fe083201ccb3f00a2172402180c304761f740328b4100720a7c2e1804715221214244806b10ba1ff407e404780a200e414f85c303e217240e981d70086030c05787dd00ca0c7402385e3022a108c2ba87fd0eb609441c2849b13e21b8c2cc86ef0dbd04560288039053e170c0f880430186178c41a80af022a172c2fc889116c504563ee85430f1202da07ec097027a0ffc093406b80ce15d2023cb4108ea18ac212846b09ae1d3201cc0510b922d0402180c3015e1f74032837b06f2085c21184d309a20a8c2a186b1007211d40e981d7047612143fe827f000a2aac0b687d3037500e601c8a9100cd00e63ee84230a8611d4061862b00ca0c743ad878504fe178c00285c3070a00e402389f3097a11ac3a640678eae095a028cb3f16820144045823b00ca0bbc548838d039e1b0c02180c30fba095c1064051847601941778a91071a073c36184750086030c2c080af0b321bbc03381b500a2058c0b3817f02f601ac2e885cb0ee228ca035c23b00ca073c1c684750086160419285990dde06d4028806702c6059c0bf817b09da05a4161862b0fba0edc1bb8ae1069616fc1d1824f037a) (ReplayFast.packedGroup 6 0xce38f8333137202641868b050b1e2b5c27687dd006627cc4f785f9157a130c32f85cb0fc62b94348820d166a281416b816315b500ce04c8d6d066626e46d2825b1f3a3dc42c6830d1dfa10fc74183f91e7e2cfc259836b1d7e3d3c3ee806501e200cc11a8a9901da379447c897f0b3a0d74070800d14a625042d181370fea25c44d38e8b101639dc77a8e6f1dbe3b4c491841681c30ccc7ce8efd09da0dac1118357085e10c407089b90c4216342c7892305561f544a881210d62111c402838281c33b4c511833301c21802076c0390fba1412073c99d055d038603f82c0806726e4199857d150624ec21081f301521ad42118abd106a03b43d385c905ee0f6c019845b00620384073837081e316343ee8065166a03c42be8a8307ba24ec210813f030a1ad41958165041a172c38340998e3e026419987dd1ee2339c5388efd087e13b41b58ebf007235b46ba80db0e0a06ec4f989f10986197c7ce8de50a0a36940b188f9017a2a643ea8909169506ee6738a710c1235b46ba80db0e0a15b404c86991ee210fc6d28a991b5e06ec13a89b9167e13b4199831303da172c2ed8a0d085e10c409d4313950615f44dc83130d72028413a8099093e2c144dc8ad7087e1f7459f84ed066600e4282860f03ce2104130898b0b7e0d2c2778406862710f41908339036906ee6ac89e9133a0c4c14384f116f2244c0dd44f19d7e12cc741859d06ba3e7477e8f3f06d63b4c2d087f5134e202c77a8edf1282294c1578de4827704ec55744ef83ee0b0224fc0650e9a25a204cc3330fba2cfc6738a71137213b46ab803f022602f46b6870513d2026436a872b09de16fc166849e89df1eec3dc89a281331f7401f8b350db202f43ea8ed315061ae40d88f711dfa10fc7418f3f09da12cc199836b1d7e3e746f28da5153236bc47c897f0b3a288c1ae80990b421fd44d3880b1dea3b7c4a08a53055e267422e869b0bc607a44f9882f16c510fe59f84ef0a260b8c21f44ef918e13bc589874c89df26e43ee8b3f09da0ccc03288c91182122c319858f0b1a0f6c07885c9043205b431287ac89c307a44c382df0d250dd6317893b1712088a0c1c4410fba2cd401f857d15061ae405e81b10bc6060c50d893b104e09fc1ba870681d709fc0f485e10ba203ac50641838d721f742fc84e10b9619040c18a0713fd10f62158bef087903c63ee8b350afa2a0c35c8b6b03621c3c210882f14ba24ec0788a1488431f745ab842089d72ca456d44e38fba2cd42be8a830d7206c409644bd951a28942f1877d118a2704340449f966a1c1c35c8260892f2bdc30b448380ca1b0c0e7446b8bf20a9e57b82a70735117e548848b11a9113e370865d00ad111e52f86bd089e0b7c1c2443f86761fe2161c90f03cd0aae4878790854f1b041c241bb8c562de4487870700722cfc38f8af7168226e4032841705560a9c0dd42ab918a0aac16189f308b6102c4ae843f11b2201412b86c10a7110fe38f8b6f04ea111a161c9b9118a0ccc4e9871f0fba2af4354845d087e015a155c9b9118a2d0415589f3108e0b0c54881b4858718ac5bc890f16820ccc01c87dd0e3e01943148511024209d4161823085570ccc38f89b9157e10ac02682aa888f1b0c118443f965219da21ec0cd102510ae0668932883320145b742a78c562de4487870716822cfc15387d303de13f403f42ab8fba2af455f8443041a1adc2e886a2837718ac5bc890f0e0e01bc5828ad70fba2cfc5a089b900ca2324459848b054e1b843e985f9112e227435882ab01861a8c13a886b1112296450781ba882f18ac5bc890f0e0e01bc5828b410666274c4238ad70fba2cfc4dc8b2f080e105c548845b1302235455e88d9110621e416b859516ae083220bcb41167e1f7431589b915ae211c4e9806f160a2de44878707165e101c56682c1168201fa203c4750c46011c27d88d51106221443c8b630bc6101c2e88656881701940ed83da87cf01fc4c740a9814a02a431743d3815214b41a743cd8d7e1dfa1dbc5570dee252a1d1c43d08c50e3642e881509be10aa0b4c1690ac10e0e31b81e8834f069c59f4181915e23240c043758be2178202dc41304ea016a1b9c0bb17550c4e260848085bf2be411142c395ee087c40282230cc22dba01cc71f0071093612685dd0573189c3a0841e854f22cc597825682df142c0b7429585c6121a13bcad5092509764548a53035239ba12bc9b9015e2d3c451424f906621a2122c727084618ba0c0ce9903010846271840b1425079673b817a83af163c15341bb8236111a0dac45d170d06c606580c30a35069e2458af0831b19b467341819d06260a0bfc80b0fd21f340f2417b91420dd20b8c5cb0bf105b62fc8727170d05a66d28942826f3afc2d440998fba2af42ed86370b96178c2fc8b3f04c6026416f813681332cfc55e862d08c100e601c87dd01321ecc01fc03f1669050659f88c91182122c565843481e327cc55e409980722cd43ee86b90afa2a0c28d80cb02b618ac4dc8735150615f435c87dd0ffe0264415889f15aa0c2a04cc6b9104e20bc1f3827f0b9614fa04bc7710ed6214202dc05b0a16141c199879d074a0e840ab82ef039e2c540b8814115f5010e59f842508bd00fe35c82b880731ff404c8d6d0d32339c5388d7512f6218c0218b3f1f3a2d046f28f71160a2c2c5898039136a))))) (q (q (q (ReplayFast.packedGroup 6 0x1774411800101d6070c077854a81db107c2de85dc81d71f9c5be8619028e2afc32840e381c2019459340e1805e03842c78bc3040e2982070c71f005e270c03280ab082626a4483890304ea1c1c071820714c103764f88bac81332c4c3ee868d0a6a02f439487d08107144c5a0404d809a27c436f402f805e2d02026c0bd04a2178c24d86350dc61ac436f402f8c5600ba019c0650d86072a017c0390fba1c7c0178b130a6900be01780330e3e0ccc01c87dd009a163c5e1858d0882178c04182cf03d220bc41d80d101ba026429a8505167e1c7c053845f15b607bc09186b107ae1b842de86350792088c01a8398813300cc02684410b1a020c0f4883b059e00bc59f82db01310376019804d0882163404181e9107600e4017858f0fba1c7c3cc8535014f26641948a3881332f0c38f80391372117c4f18182810700e4019804d0e3e19941a7404d814e02643ee80330e3e00e428280bd04a2126c37180a70a6a00bc59f804d01060ccc4cc899101ba1c9c4dc8405059e07a42f1805710760344541845f0dbe113c04681ef02460a9c2de809d073103760f387070a12138a053c02f167e277a041c0a5092e25740a9820d0b960f4c30180a70a090136019802f0e3e00e43ee80830a6a141404c80bd0e3e094424d86e3017a2be430b89b91332079c06e804d150d03763cc805715061b7a04cc9b90879020e0178b3f13bd016e28481c2809b1424090402f8e3e00e43ee802f162614d2017c9b900661c7c01c8b3f00b6163c5e1858d005e27cc2fc85f10bc211a413f883b08be098c2338a85009900be02d80331372188438f858f02023b4c2c680391dfa020c04c805b0b1a00cc22085e313721c7c01c8b3f028200bc2cd8665069d020e0418e6f1b7613046b6800b0ae23dc42208f9d06d63afc01c88c901ba1c7c332834e81bb015c5418d59046a1cf43828a4301d9020e488827f0cca1782017c3330b1a038421884410bc6163c38f8039152222bc45f818307e211d417c82fb05fa0b040f680830846088c01783708107198431a86af03d21d7c00280d10b86020c1bc4099806636ec260805b1ada002c2b889b90c421c7c2c781011da6163422085e31ee200e47ce8efd06660dac75f8af90c2e09544c38905107624ec0688a911192026454186e10932356411a873d0e0a290c06e82f90f4d03767378583144625fc6f2405b8e3e1f744dc833301ba27cc0b1813f099a108c22e866103d20b3c41780eb066603744f987dd0e3e26e40b1813f099a108c330805a81d713ac0754163818e15e42c581710cad04fe019871f00722be430b80dd13e6026402d80eb93721c7c3ee845d03d20b3c02b883b04ae28045028b8102d9016e06e8c0b13e200e419980330fba1c7c02d89b9008e0be428280bd0bf209442e5849b0dc61b7c35c80eb0546236441d80d10f4d037601c833300661f7438f805b167e26e406e813f018e03342bc88c50cae0fbc02480bb08ea022c0ff8163083e2a842518ba706e20e841d2883505f2227c2318a831395058e23a81ff0b9601241f783330fba133413188b908fe122417c821701be141449786b904c2183a09fc039066600cc02d86991b7613046738a710c1215c47ce8efd06d63afc09f8333006600e459f80dd01c2016c34c8dbb0982339c53886090ae23e7477e84b306d63afc54888c91ada3dc47418d7512f61c14521816315ee3b4c0b2869919ce29c46ba897b086218242b88f3f1f3a0dac23a83f1058203e4143859d06ba16843fa81951dea3b7c4a0825d1541059673780ec82c726e446189a9117e22bc19980330fba00e438f8b3f01ba038402d861702c62a44218833300ca0fc417c82fb0582027422e81e90bc6091c22280d112922d940e5839906f609ec2a6416384ae094424d86e30e4e178c351838515061b0436f8504827f244409f8af71da63dc40b1803900661c7c7b883330fba016c34c8ce714e23cfc7ce89b91dfa12cc1b58ebf165e3a0c6f285051ada35d44bd87050f3e290c2ce897f06ba16843fa89a710163bd476f894114a627d44a589e91ab21b9c4ae80ea82c739bc6f283191ada35d44bd8705148625fc51188c1036904fe3ee8727120903c64a5879f04d903b62c18a230caa1202070c71f099a108c22e86610c5e07a4594891081bb2cfc4dc87dd01ba10bc21884ab01da031c2bc88c50cae1f3c05d80e081db2be43ee80ed007200cc19987dd0e3e016c57c8b3f01ba10c47b884990d32339c5388f9d13722b5c77e836b1d7e019454888c3119235b43a689a91aea2c144bd870514863794282879f12fe02f41288597094203c457c83f105f20bec160837b03da17241c586a507b103c65118ed30c96244c25e82a681db1c9c48240e1811628f206ec4e500720ccc01987dd00b62cfc4dc806501ba031c2bc88c50cae11d41f781ff04c622e423f82f9042e0dfc1c480df04ca1f0206ec0330e3e00e457c87dd01321c9c482409995f2185c4dc8a91115e2ca413184eb0d46013412b8827150e178436085e70385016e4dc871f0fba2cd401f857d15061ae439980bd16d606c412887d50b2e128404c89f30bf2172c02d85da81332a0c4dc871f127603ac30b834f01520f4c386870b15ce2b6406e891a80b72be430b80eb105e236444f4033967e00cc289854680672cfc0328033162601bc3a6831700b5) (q (ReplayFast.packedGroup 6 0x17e40f682290a5213f20a3cce70d96156c6f289c90ac2161473c835d02f6168476f87f51dea202c7b889a680a3060c032884715ee03f42f1805113e624141c28af3115e2a3418e86bf03d224ec1238a7f12c6253c56340518306019457b8f711ada01c47ce82c30e3e3bf475f83f91e9e098c2338a851e7e01442c7863907ae17dc3e981c308121b4c0a384cb0e8a03da028ccd3095209cc3828a430c1213046dd85710d32154c4a58dc309020a1c737873b06ba339c36581410aba379473b856100a1057638f812f866603dc26241159dea202c4d38f9c81fb1c7c2f7878505a1035e57b80f7098a27cc155893b0736016c0f4827d01ae080207bc42310561aa431b8b6681d736ec4a18d6d0aa901c619d806500e213b459382bd0026088c2c7842f049a045203ec013085e0ae2038c0711ee226445858b05133212cc1ef833b0306334c254860900ca36ec260857101d62a44245847f09123a0c03e8ce704d602fc06d870514860f9405a8ed306d6184455089df08b639bc1ab88a90b061cec175881709ba369453a84d3123236bc2d08837032903ae07e8183096603dc2c780ea81ef35b475f833b01de3a0c6738cd3095209ac06d870514860f946f2879f0b3a0d7434c86fd1296057205ac48b15221c7c4238af713da117c27d86bf11ba19dc32587f7063501f62c7812e80e3151c03e836b1ee212cc19d8ebf0306334c25486091b7613042b880711522122c74181c900e2122423f871f07be0cec03280f7017a02d42c780bf0c22116c22a850103fe08ec48c84dd09a2133a07bc07109163a0c548807d06d63b4c7b884b306763afc0c18cd3095204bc673826b13be036c7378de50d2a1c142ce8a4306ba0f942d088a901ed072659a8d570fb61ae413980810e0a04bc5218ce707ca277c0a082871cde294c0f2859d14ea168c0ca4115966a2a0c35c882b06da209c4f9867b022906567ce89f8825f1c7c2c684410ffa166c59985e30d6e0d3c57c85f104462da2038c71f00fa0cec03280fd01c204bc05e80b50b1e02fc16e8405154209bc20f850309b208ec239846f038a2464257899509ba134403887a6825f01f41b58ed31ee212cc1ef833b1d7e060c66984a900ca038432e8e6f018a3a0c0758ce704d6036c6f286950e0a1674521835d07ca168445480f681fb1c7c1ef833b166a1f6c54186b90362184455082eb083e202431b85e30d721f6c38f880916a620bc13f844281ef3e744fc8da5138903ae03280e10b1a11040758aa1083d03ae1c084d910120ba4542862f0bf20db40f6822901d606f2062c2e3052a03141ea407d8676060c4e988470586065407e8a9108fe122422f8207025e01f40f5858f01ee20e2097ca9113a6211c22f8207058619ec097848908fe2a44423833b00ca038407b82c30cf6274c423845f11b62a4419d86391006173410b82bd13e6107c0e481ed0446086a097c2bd13e60454211836081fb04bc07e8065164d03de05f807f04ea107c40b87eb09a61344428874b09060fec07b421b942e070a10bc5ff0e6a0d42103c8db11b2211c4e984fb05861c7c57b89ed04fe1afc36086770f86192c3fb87ff00b602f429887df06a2065e13b830a80b71f4c02d40fd99a612a4304812f04d6339c06d87050ada1b2c05f8183032a3a0c79f8f9d05863dc42598ebf07f23d3c6dd8a430e3e0f946b682870dfa16741db835d032e01f405e80b50b1620e416e86990cba21fc7378de50f360f8c45489f51ab2250473b855d14da168c3d4835501f9065e75f84b3030606547418cd3095204bc1358ce701b61c1452186090ada0f94143859d06ba1b2c6b686fd076e2bdc38f82c3108e01940ae8b350fb62a0c35c873303621f0c0e185f504fa284416882010e8e03fc41540fd9d8e03f20aec4c11b763a0c79f8f9d1ee23afc1fc8f4f0d3219747378de5115227d44a08e771d1625c47638ee10b4e01a41aa85611b4a250a097c1950586211c19d80650b1e163431c867b036a04bc1ed80e102ba10bc21880ed0c4e1d02097cb350d5613e411886c3025e1f4c0e181ed103616f42f1838113e6111416f811482bb0f7c1c084d905d2066c0cb819f02ba0a820ddc21b043e08c20dac8030c7204043fe85f715ee1c0c59989b7135e06965468ac6832b0cec077418788821c7c3fe8374830b206c2e381e901160efc35a4183967e0ccc1ac41718fae1fdc3c0853c82db14841cd41659b4a23920b1c63b13d5054e254897b1ada35d20a4ca8515e9051e2fa827d0e8610220a0ccd30d9636ec2af413f815e26cc52b4123819a116208acb350fb62a0c35c81b10c6a061c0a440ef85c61fe2075c529032e072a071c635030e0522070c2eb0bb9029e0328a91046102660178b3f00862bd454289b90e3e1f74199806b08461c9c041c66100ad0136199802f0fba2cfc0218af513722a142158027048a01aa017c62b005d00e65738576805f00bc04180390b1e01344e181150882178c06e828303d220ec05383c6809b020c01c84410b1e00bc4e18115148e178c06e4039805e270c08a882d15ba00e422e804c80731c7c01c87dd0a09013605e81a50099020e0178039167e0384041809881c32d0401780e30b1e03840f1867a81c300bc59f80e301c220b459a858f00ca004c075842f0c4e03b40fc809f066903ae3ee8add0bae2df430c8207041a) (ReplayFast.packedGroup 6 0x180422d83da819700f405a8add106626cc47d864d0bc6078c063c06504ce03740eb8b26816b00f40c18cd3095218246dd84c10ae202d408580c7019a032c061858d19fa36046b68ce704d61bf44bd8705076e290c6e183e5050e26cc25984c11b7620cc6698f9d113628b44ef8a831dfa2cd46ac8f71149e15747418de5139215842ce8a531cf224e453a874913f505762fc832e8217060c01e80b502ba3a0c7ce84b319a612a43048dbb098215c41fc8f4f00ca3cfc4168b351ab21a641398705148605c46738a770d960edc1f28de5050e27d40c38aa1166a0ccc07083df017e107c40b835709a613441b781bf09ca042c3a5846f09b1061e2ce8a531dfa29d47b8878d02d239e20b8c1e30882163c39185e3038617e45d6415d90661c4459a89b31166220446088c70e3e053c29d89251252091c13f8a4f113a2a1411f414f866611241ef80c4816b060c01e80b482571c440958b34816b099c4e980b5019a030c42388331366227c44d845f1506197459a412b95ee1c7c032848b116604ac07e8996816b099c19d89d3108e20cc56e8065136623ec2f9864d0bc620b406e8b35105228e4070888d015e2c1458589e1016a119c20f808512a9051e06680c3149e226a095c49712ba08ec0ed832480e32b145918b08807b01c459a87db15061ae40d88081007a0ccc27682231056209c33d812b13e6038a095c4ed06ad038e11180e2817b2cd43ed86970e1e1ad436c851b0fa61242038c03d00e23bf475f818319a612a434c80bd1da6051c095858d04d625ec382812e828f060c038803d017a04ac769836b1d7e3a0c669869909da0d5c4f98f9d0666088c77e8f3f096612a46b68d7512f61c146f28da511f216741ae85a10fea2a644bf8daf0e3e01446ac8553133a0abc52989411dbe3bd44058f71134d04be6f2807f09da0dac7ce83571b4a107c54c88f9017625fc7b88a22825701941b084d309160ccc1ed80fb03a60d0c1fe840d071902f601e806513a6211c05e80cd0b1a117c1ed807f04ea2514097842f083e1f3c362845703fe0ccc2768279014204aa097c4ed06ad02f601e8065017a10bc2188147030602f44f9858f025e2a44161863901ad051e03f87cf083e1b1422b845b03fe09d410c81bb07b60ccc13c812b82560e32097c1830b1e02f44f9803d00ca102c161867b15ee25743fe827504621b0c20c41158bc60a9a06bcaf713da2414360805a817b00f4276835680a31f6c54186b901c500f601e80d7030601c4028848b007a032c0638ebf09663a0c66984a91b021634135897b0e0a33f46738d6d0dfa0edc0ef8609098236ec2b883e5050e16741ae8efd017a3b4c6f2836b0b4227d40e440d788522cd201ec0510916334c2548609098236ec2b880711dfa3afc0c18065007a01440388efd030602f4199848b091211fc54883f901ae10bc218845b0c01035e79f8f9d0d323a0c38f84c11d7e3d3c66984a906ae132c57c84dd09a62ccc0a78da519ce09ac119897b148637940758daf07ca1e7c2b089f50b0a39e4529835d1ee21e3201ecb351aae1f6c54186b90e6609cc0408f710e0a035c5218ed306d60574217843115421f3c1f2841f050e00f47ce8a22817b1a640388051091612cc7418a910e3e3bf40c183f91e9e334c25489d3108e0b0c57b89ed1f3a117c5998d6d0d821afc673826b0dfa1f0c16786cb12f6252c325805b1bca1c140ef89f5047602f4057879f12fe294c241858514ea076c0788d591e7e0652078c7db15061c22028ccd3095218242608dbb0ae201c477e8ebf0306019408a80711dfa3afc0c18cd309521a6402880c70196162c2c68cfd02e235b4673826b0dfa25ec4a58de50e0a077c4fa879f07ca16141ae80f10e3e3bf41fc8f4f19a601944e9884705862bdc7ce812f13e610bc2188f3f032a3564399816d0fa61f0c0f689eb0bea0fdc4c78b05161610244d78787110d04be7b886991b763afc1fc8f4f04c6119c7378e7703ca3cfc4508137093a060453689ed1ab2068c01940f19da60dac2d084c11b760722028c6990e3e13040388efd03060fe47a78cd3095201446ac87db15061ae47b880f115061f6c38f806515ee03f42f1812f13e624ec4808384825f1ae4541812e81e30ccc7ce812f13e610bc2188f3f030e09ac5508601131e25ec6b68de505821c1437e80f080a33e740a38f3f086210bc4f9805106663b4c66984a904e61c1452186990c1213046dd857100e23bf40c183f91e9e081c1b58cd3095209cc3828a430c1213046dd85710e3e3afc22087fd030e35b42f18bef0dc2154c7b884e1129620ec46c80d11222370c4648481050e288c1f782c105f22b22103cce70d962a84300898f07ca155c6f282c1050e3dc41364115966a355c3ed8a830d721ccc13981b101023dc43828a4301ae3b4c1b5833302ba27cc2178431030e3cfc6738aa10f9e05041f2841f050e00f42c28e6f06ba07942d08edf0fea045206bc71f05861f0c19980d683930dac7698ebf1f3a3cfc3fa8da51286158473c817b1dbe3bd44058f71134d06567b886991b763afc5368e79114205ec24e8137149e24e20a3c05110120dac7698cd3095209cc3828a430c1213046dd857100e23bf475f81831f3a0d5c79f8da51b5e370c2408287028e2be438f858f08821ff44c385e3105e3dc4131838108ce288c5428b5d0f6a))) (q (q (ReplayFast.packedGroup 6 0x36946d78d6d1b861bf44a189c90b0a0d746f285611cf224e40bd8ec71f3a010c7b88b3f13be042a057c067009e1f6c01e86d515ba23ec0578b3f00ce277c13340af950626cc41980d30c9a1aa41c84067809e1ae43ed8e8319a612a4673826b01b61c1452186090ada00f448482871ee23b4c0338d57015e0dac09280af06d63afc6dd86cb19ce334c254826b01b6019c6ab85571b863b4c7418705148618242b68909050e13047b88b3f13be3bf40218da50ab63e744e484b30b0a294c53a89410b423b7c77a880b0526269a092ce6f150612cc39d88a9036229d42d0814102123e744fc410995060ccc35c87db167e1b5407b806a815f013c35c87db007a1b540848067009e2cfc01e86d513be078c0574109936620cc42c8688815f1ccc3e18add0d721f6c264869f092a15140e18787015e162c3f28a1d0bc629ec540883110760fb40588b0b0d0213544b7853280cf3b4c0278e8319a612a4673826b01b61c1452186090ada00f4484828709821b2c7b88b3f0d32019c05f89df080a0d1473784b30e7622a453a81251d7e0dac36389410b422e6476f8da51cee3bd46f280eb0ac21ea4471869d0b6a0a441478293021216cc7ce40679da6013c7418cd30952339c13580db0e0a290c304856d007a24241438efd096616740338ebf06d60d742d081cd1da6334c2548ce704d6036c3828a430c1215b401e8909050e3a0c77e84b30b3a013c0338ebf06ba0dac2d08b3f1ee202ec0218f9d1e7e1fd44d3880b1dea3b7c4a08a5304ba081421788b8839b39bc45489411dbe3bd44058293039a2cfc6738cd3095209ac06d8f7115ea12140d18e6f096601946d28daf03a625c47458b9b1ced07367698ebf06d63dc47ce8a2282132cfc57a8b21003606bc0d68108824b1ae43ed86d5136620cc42c86888187030c3514067936620cc39980670d120734455853a8247107c09e4067967e010c0f1873308ea1ae43ed86d5092a15140e1860f0b1628741548b5900ce1442027ce8319a612a4673826b01b61c1452186090ada00f44848287098236ec3658f71167e1b540328b351ab2003434c858514a6080c4e984b314ea048c75f8941040e02fc7ce8d6d03a239e474589711d8e3b8456185a704562bdc59f83af090a0f2407e8125009d08ae66986cb19ce074475f8e8313be0dac73783550bd236941488de5052616cc25b828e824b125c0928200840f3a0c01e8ce719a612a413580db0e0a290c484800d14a612cc0918ebf128218242b682870b0a29d459a86991ab213046dd86cb1ee23bf47ce8d6d03a239e474589711d8e3b8456185a710160a4c10385b30fd217a4114835482473a0c01e8ce719a612a413580db0e0a290c484800d14a618242b682870b0a080c2598a75166a1a646ac84c11b761b2c56e89b311f6099c25f88330c9a048c6b681d11cf23a2c4b888bd0b4608ac4ef8b3e845739bc1aa8ec91dc23bd40068cd30d9636ec6738d59166a1a640e88e791d1625c47648f9d1ee23cfc6d28de5051a0a22101ce83007a339c66984a904d6036c3828a431212003452986090ada0a1c2c28b351ab213046dd86cb1ee22cfc0328ed3096629d411580bf01c2277c20283451cde39dc7458971117a3b7c2d385b9048600f42598e83001a2cfc11589df1cde39dc74589711da6339c66984a904d6036c3828a431212294c45e8edf0b7218242b682870b0a29d42d38b350d3235642608dbb0d963dc47ce82031ada07441aa83ad05220a4c4d342439d7e1a741b586c705220ba41498da51bca156c2b083550b6a0a3c12181b7090a13a459084330b861e3a121c5b31f3908ae741803d19ce334c254826b01b61c145218909001a294c304856d050e16142598a751da63dc477e822b1dfa00f459a89b307f23e7409f8f4f1d06339c66984a904d6036c3828a431212003452986090ada0a1c2c284b314ea35642608dbb0d963dc46d2855b1bca158473c8f3f0f1908ae75f836b1282168476f8ef510160a4c1148e6f1cee3a2c4b881d284532cfc59a84751f3a2c3a09fc83315ba052409f86b11055086e59f804908ea0f845968baf006e03b2091c9b310661b5402183af02920f0c091896513260e42103cf7100860d542f48f3f1309080e59f8345017e2bd4242821100d611bc1b4413f90662cfc0218af5029204fc44e88ab14c1075e4db873483a73e7433587e906b60ef20e8cda50aa107263828b7b121106fe2b08354826711dc0ff41119642044409982bf02e705cc187401f95ba3a5c00f82f11325069e488827f0ffa1c7c22085e1170e17c433f401f864e007c74b842d05e617543c2823e832b2cfc16981a6810f107c21880b9010e148a0c4c7590ea9061e4a58d6d0aa9060e59f8a4f09160b4c59a87db0d721b840d8415985b63bf20a3c36b1ee23e74101411b817608aa08bc7fd0fe61c7c59f884715ee17dc08089870486258c0c481170b6219d458281a4822f0e8c230410b9dfa239a05ac48503a101f621283b0807b2cfc032803d016a01f406680c30b1a20cc4d9889b01762c9c05584130a760d3420f807e819720cc4d9814680fb00f405a80cb00ca0ccc4168b35021613b4070807d06d9042e08581e3136620cc56e88cd0b1e2b444948907059a045c33d8b05161629a435880dd068e150408d85e2821702ac209853b069a0d84217843102b2) (ReplayFast.packedGroup 6 0x602010ccd3095200646b68d751786163c2c686091b7613042b887fd007a1b54032869912f61c140e48b7b050e008401a80190b1a2cfc3fe803d0daa109457a8a850882009c317893b130e0ccc23c40358fe6110405584410bc62cfc23a8133022e031c16d80e1175e086c49e8623008e107c2558253170e00d405740c786d60ccc7698b3f08ea3e742208ebf0982334c2548d750d3225ec3828b7b0c1236ec2b881c9050e3a0c7b88efd018e1f6c35c8733006616741ae85a11e7e1fd44d3880b1dea3b7c4a0825d0c46011c0d340c79dfa0dac7698ebf0982334c2548d750d3225ec3828b7b0c1236ec2b881c9050e3a0c006858514a60d742d084b312823b7c77a880b052608a2055c0ab0bee040457b81b5092e23b42f089870d062c1454680c681573afc737873b06ba3a0c4548f9d167e3dc436a8ed306660dac2d080cb150a288c4fc8efd001a03845cc87db0d72081407b842f021a02ac26640cb9da63afc737873b06ba0dac2d08e8311523e7459f8f71144627e477e80e1173208142178460818f258c34040af9092100a055caf9166500ce1f786d5085a106c56787830846110a010c0190b1a05c200cc0190c6600646738cd3095209ac06d87051b4a2a644848de511f236bc36580651d0600846ab8559055e161401980af1d7e0d74063803300ca00f400c8cd30952339c13580db0e0a37946d288f91532242401080af01562cd435c81f703f22cfc36a80bb05820dcc1f785d30532177c55e829d15620e1c1bc40c79cde12cc73b81e51d1625c47638f9d1ee22c9c77e88e681573afc59a8b3f1da62c9c055836b1dfa00dc061c3330d7207dc0fc86d501760b041b983ef0ba6177c55e829d06fa2ac41bc40af807a006436a8021166a1ae43ed84950a8a078c307875d0a2100ce00c8b3f04ea01941804021807a006459f8033004202bc00c8b3f00ca1fea057c2c3108e274c13a80650426082410a8af70c52029c0e787c110a2122427d86c10d7e1f0c3038333016e0ffc02d85c310ba07ac14d85d2804300f46738cd3095209ac06d87050032369454c890903f207dc02780331d7e379447c8b8d00ca3b4c59380ab06d63bf41ff8411006e0ccc13a8b3f02f22bd436680b508e611bc1878157004100de7b88f9d144500860448020806700f400c81f903ee013c56e81e3136620cc019803711f619342f180c6806f00dc1fc8f4f19a612a4673826b01b61c1401e80191bca369447c8a99121207e40fb804f1cde1cec34c8daf1ee201945938efd1f3a35b437e899d055e3cfc2b4404f967e02ec0914037807a00640fb81f9056e26cc09f4033819a13fa00ccb3f007a013c00c80d319a612a4673826b01b61c1452186090ada00f44848287003239bc39d804f0d962cfc02f8037015e3afc1ae80c301fe032c0328b3f09163e747378e7711423afc1fc8f4f1e7e1a642608dbb1ee21b5424e8d6d03a235643ed8733119227b4161831d00661f0c0d1850508ce04840f68b5e81ff0064737803d19ce334c254826b01b61c145218909015e3afc0278b3f00be030c0f286090ada0a1c39d835d006e3cfc7b88ed306660dac2d08edf01de3bd477e880b050a269c7ce40d3966a1f6c35c8a830362034c59a810881a7032c6ab8b350e22334c2548ce704d6036c3828a430c1215b448482871cde1cec75f835d028239dc7a788a10d963e741fc8ebf098236ec7b88da51bca156c2b08f3f0939032e5808efc81872cfc4ed842f040902be0278b3f019604ac66984a919ce09ac06d8705148618242b6803d12120a1c00c8e6f0e76013c59f8711001a39dc45083ab006e3e746ac8699098236ec3658f71029e3bf44fd80671ada0742033ce6f079612b445e4037809e2cfc79f869919a612a4673826b01b61c1452186090ada00f44848287003239bc39d848b098236ec3658f710daa2dcc21283b302922bd477e89db1cee369445083ab1bca03ac2b083cb095a22f40338ebf1d8e3b8456185a710160a143e68f9d077a1fa42f4898d1ab21f6c0d781a3035a008c3c7823b02ee144427e86ef03da00dc30789bb0611019e4d988331166227200ccb3f009e122c66984a919ce09ac06d8705148618242b6803d12120a1c2608dbb0d963dc436a831f0176060c0ca8a4f159a0b1c75f8b351aae0a6479f8efd1b4a0fbc3ed86b90aae15642ad89c90b0a0d746f285611ada39e40bd80431e9e0fe47ce813712e208f400c83d1150603dc567866f053e0782027c03d0daa013c3ed86b900ce274c0578a830e66211c57b83530f8603fc6738cd3095209ac06d86cb018635b437e83b7015e3afc7418705148624240698e6f115212cc4a086090ada0a1c39d8a75021639dc74589711d8e3b842d386991f3a0fe47a784c11b763dc46d28f3f1286049403440ff810206c43e981c306661cfc2fa8a1104fa08041d4808b01fe14dc1bb41259bca06fa085c6991b76370c26089c91b4a250a061c03d009e2a0c35c87db02162cfc01e80d3009e2bd40d781ad084a2a0c35c87db0daa13a4199806b0bb6108c04586a9088618dc25884691376030c44b410b83620422069c0af00ce013c35c87db007a034c57b88470e661b541998a8301020d4c0d880f70f86070c2fa827d1422022c1d487c481a702bc75f8cd30952339c13580db0e0a290c304856d12120a1c2608dbb0d32)) (q (ReplayFast.packedGroup 6 0x534529814f1cf215840ac8dbb1b4a129466987dd0bae2c5c4be41599bca13042b08ce71ab227a46d28942829f12cc5c98ed314ea1d240698edf1016169425c414d9ab2339c0898da51b5e37945a3886c8283044c4a58d6d13d104fe5a0813f167e2d044ef82e3096637946ac873d0c12339c08987050ada39bc18c8e830b3a0f3c521897f115229d46dd851309823cfc7b88b350d323e74769836b0b4236946d789f51cee2e4c0698285134e0a4449883550ac2250c6b689e8827f2cfc28980bf080a0d1436340ad8e6202b209ec7ff061504de0bb844b089a25840de413389e62002095c1fb0d01049e56e890b0bc610e2092cf9d1d7e0dac08480ca82470fe479f8e6f1e9e3b4c74184b3028d045e30681e70385042e35f878a815b3b4c0ef856d12fe0a1c2ce835d1152250476f85a5015a09044b88efd1d160f3c4fb41099b4a039a080c33310e6049a06ac4ed0666122c13a87c902de035207fc9cf135e2692069ced301a503b657389790aed038620984010161035e15d848f029a0c8c17b40d38b72033476f40d19da616841b540cd8e920d2445e40cb8b0a031c1ae84a6819302c431e8a60815b3b4c76385b90cd102963ed80a5015a1aca063ce8314a6009a046ce8311523afc76980271cee3b7c7458ef5103a1a742598970809f2adc375404b99a609cc2a9894b13ea13046dd801d127100f673c8e8b0ea100c659a80491549009e2598940804300645a0401d82d239e200ccb3f003a00f400c848b00ca18a200cc01d0a8e2cfc01e801d03f200c420f84a31f3a12ec4f98065003216342c78bc31ada02340138ebf19a612a46d282331bca35d401088f91d0612cc2ce835d153224247b886d51dfa18e402580190c723bf4018803d003a27cc032858d0b1e2f0c6b6808d004e3afc66984a91b4a08cc6f28d75004223e454c8909018e07dc0fc804e818f0dac01b8ed30586084c10780a701ad012e59a8d570fb62a0c49d804b031a02ec2888e6f0db222a44a080af0fa60e6c30281848097163436a805115aa2b646b685530c723afc2548da5046635d401088f9096616741ae858f0096294c4a080af0586084c1078b6501ad02be79f8ed306d626fa025cda51b5e0abc3f9899d0d0a1562018c065007a006400e858d0b1e2f0c6b6808d004e334c2548da5046637946ba802111f22a6448481f703f22cfc36a803100ca00f400c801d0b1a163c5e18d6d011a009c66984a91b4a08cc6f28d75004223e454c890903ee07e47b88b3f015e031c30c833b07be1842018cb350fb61ae454180cb0c322c1c19d8381088620ac31b8835105e07a4195804b10ee117c4248811019200c2065cb3515061ae43ed8f710daa031c1998abd088620ac31b882f11160cac0f440c789663afc7418e6f1152250479f859d06ba0fe47a786d51dfa3e7409b89711d1639dc00687db0d722a0c19980f70cbd02be09e8b3e804f0fe47a78cd3095236941198de51aea008447c8a9912123a0c0fb81f91ee22cfc36a84b30b3a009c416804f1669009e73788a9015e2cd406380ed004d031e36a80af166a20cc56e83f91e9e3dc459f80c7004e18640708abf0ba620ac00086b1038617942a540c790662b7459f85e301ba298430c810d157e1a1c53540279dfa099c7ce8026815f2b743ed86b9092a18dc0ae408d967e121400e803d00ca18a201aca6103c6023412740279e7e20b40068280804323ac139401d8032163401e80210daa0064013801d0ffa2bdc4c384410bc617dc2f083d71192163c0d3810113e617e40b5882f16461d143a38a1480670e0437089f31275009e00c858d00320084220801d0ffa00f42f18b3f09161b5403288c9116623042c7843513e617e438a838103da17c41708315062206f42f0805504fe08c4068811f0729008600c803d003a2bd454283b30ffa1b5445988c10b1a0c5418880210bee009c2f0893b04fd008636a84e906660e7440683a90146091c58d401d80321ff401e86d50b1a163c5e187f3003a17dc0808af7108e17844ad89870f021e1c4b181b5160a221a00ec0190b1e00d40108b350e6602ac75f858d1f3a11042608cd30952355c1398705007a2dec3048dbb0ae207241438d6d0aa61ae43ed8e831ee21b54769833306d6032c39980ab06663afc22085e30982334c25482730e0a2dec3048dbb0ae2072414385530d721f6c7418b3f0daa00cc2ce835d1506031c057815901560fbc1998f9d07f23d3c7418b3f098236ec7b886d5015e3cfc07b81a905f209743c6801d159e39e40f08de502d1032e7378a830e7622a41ae85a1019a3bf41ef89f901ee011c56780ca819b0dac75f803681971a6c42681e0818f0fbc199830301ee0dc43d3808b041a09fc234883b01a102be311846113e6069a055c72303c6070a01ac4c119a612a40108d5704e61c1401e8b7b0c1236ec2b881c9050e006459a86b90fb62f0c2c68e83167e1ff47b886d5075e010c57a825d1cde2a142c384b314ea00d459f8485084a1b5456e83c5088500d601a844115ee125c33b8a450f4500d666984a903923a0c12e84b31d7e250421286b90fb62f0c2c686d51da613a4199836b1dbe168477a8f9d099a3cfc21184430c6e0a1413f84690da220bc0be8b53107e02ac40582911dfa19ac5cc80348157224c3314047898236ec4a58dc3139236944a140359cee) (ReplayFast.packedGroup 6 0x36941198e6f0fb237942608235153236bc4bf807110ce39dc5a3886c80e30fe47a78f3f16822cfc2898efd00560dac7698ebf1bca39bc6ac873d0c123694119856d063208d454c897f0e760d742d087f50b5e3e740388edf1dea202c3e68f571ece3dc4138408782ea2baa038c4b3128100ae0178b3f166a2d04015847500e2021c01d80dd03c6275c31c8b3500922b7441989b30a760c3416a890716162c1444188df110a236412782d70d0e07a411c85d50f7608fa06ecb3f0056277c5a04087967e00bc0738b4080e300ac59a8b2f1681013e6ac873d1f3a2d0400681c90ad100ee02680208057040c0178b35010e01c406e802b01ba3dc45828b0b136601c4017863913ae059c0f18b41010e13b4081883315ba0fe479f8f4f167e2cd46f283cf1dfa08d407089f308ae1a4c06882d5059e0b5c2ea80ed03d600ec33d823e805700ac30580ec80572c1458589b30c72275c0b38b4109da20cc56e8b3f166a0e0438f8461157e0434244847305961a1c4b2882b14d60b5c22981f10baa083412c87dd03720084050802b009d03b65a08b3f085e107c2e98aa081c312cc7418e6f1ab21cf430487050ada0c642ce8f9d1682130c6d2800d153225fc16240dd936601c4017863913ae078c043810310662b7459f8b35168202c400983cf01c227cc21786930c4e03740768451023a07ac2ee803b0cf6070428e411d967e10bc20f85d30e8103b60f189b313ae18e44d6890701620f3c4198add0dc2293441589170d6202cc31840e183c626cc4eb8639135a241c05883cf168220cc56e8abf021a245c10e843681bb048c5488a6a80e32cfc2458b41010e13b44d9810310662b74017871f00e22c2c582809f13e629a406e8b3f0206021c5a084ed013e10c427e83150622229a06ec12316561e142f58a5b0cfa14bc26d87d70991027e2458b4107022a6c1ab40718e3e2d0427689b30c7220cc59f81d7153e11ec0708307023a02c407f89d9042e037445881eb016601c4584889b083e29e411b809f169a03b41cc411d967e112406283de810f040c4198add005e2cfc59a8b4108821ff43918141167e122c01787230ffa1c7c22089b30c72040c4198add166a2d0409182e305ce053c5858b05025e0fd44f98431083e1a4c152831513ae0b3c188889b013a0e4c255813f0e3e2b74390811d0f56021a09fca610166162409f414f85c626cc31c830c8283275c3f9814f160a04bc0a08b5913e61a4c16782d5009a00820a7c7f313ae1ff438f844103ae187c01082d50bfa12d20a0c7f313ae1ff438f883315ba166c347869302e217f209fc5110dea249a097c71f136620cc56e8a8514ae0b2c3438643031607a42fc88f111de02cc28887d7169a2b9c539412390662b7437080330d0e2a8a081c02f167e039c5a040f38e3e1ff42e240e78fb2144c56840d1809a0082017c13f1dfa356439e8ce702261c147a78609167e3e745a08de51da61304081802f1d7e0dac79f83f91ee203447b88d590e7a339c0898705166a3e7452786331cde1e7c521897f0e760d7405781e513ea36946d740d1824605846d28daf153225fc06589f5001a04ba017cb3f166a040c0688475027e3dc40ca8e831e7e058477e8f9d096616746b68de51ab21cf467381130e0a369454c897f1b5e3a0c56e83f909821b2c7a78b350d3227a44ce886d14a6053c73c85611356250c6698dbb005e0a0c2b1845d08a60b3c079890d05aa104c4f340d1827e3bf46738de501a23dc46b683f91e7e3a0c6ac873d0c12044c382856d1cde0c64259859d1e9e2cd434c8f9d13d2252c0ef897f0ad2369407340d19e7e37946ac873d0c12339c08987050ada39bc18c8633148625fc39d8103027e3bf459a86991f3a05044fa8e7711420eac06887f51ee2269c40580d3079635b46f284c10ac218cc6dd8b3519ce1a646ac89e91b4a250a081c10306d63afc1fc8f3f0fb2130409f8efd1ab21cf43048ce702261c142b68f4f166a1a647ce8de51da605040ef897f050e05340ae8b3502063e7409f8efd16821f646ac869919ce0504260814d165e05620aecf710195056679f836b1da63afc6f28d590e7a339c089870503be25fc304856d050e16141ae85a10fea0fe4737815907f23d3c79f836b1da63afc6ac873d19ce044c38281df0c1215b46f2897f050e39bc39d835d0b421fd42d7863313ea079476f8ef510161f347ab8f671ee209c20acce771726228434e80d302fd040e1fc8f3f0fb2130409f8efd1ab21cf467381130e0a1b2c7a78b350d323e746f2815916822cd45978de51ab21cf467381130e0a18cc521897f0f3e2cd41fc8f3f098204fc77e86cb1e9e1a647ce8e6f0e763dc4081862b19a6155c4fa8e7711420eac06887f50b5e09c47b38f570f9a202c06983cb0ac23694075410387f23d3c79f813f1dfa37946ac873d19ce044c3828633148625fc7378b350d321b2c5a0814113ea1e7c39d8e7711420eac06887f50b5e36ec59f8f9d04e23d9c7ab87cd1016034c1e5871f0fb22a7c0eb88331bca078c08189cd13aa22b41a88d6d01ba29b44b6888f19a5056674184b31ee205643158cd31ada2d142ab832d08fa16740ef848114a6053c73c8da5135505667b884b31d061f6456e83f91e7e1c7c2608efd1ab21cf43048ce702261c142b686cb1e9e3e746f2814103be25fc1438d6d0b3a)))) (q (q (q (ReplayFast.packedGroup 6 0x142c131401396822cfc0158009090a10940098262802b2cfc59a8475002a18e40798b35009211d40d9874f008a121403e801509d21a2c5688337006215343f7401380562cd40048b3f168210945338de509823564242807d0e3e11d400a800d0d3236ec05d8da5128615845978e831f3a339c089894b13ea39e449c8f711da61cf438281df12fe05842c288a10756033476f85a51dfa01cc0248f3f01a6202c3e687f5077a1fa434e801f05b2141c285892f066626cc009401596262bd2009c6cb098236ec34c8de5002a18ac6698012802b13a459f8485157610cc3c781d90e260162009cd6d11c900366738d6d13d1002659f8b41005610946ac873d0c1237947698e6f001200bc79f80131dfa003401c80130c72002459f8b4100561094017814913662bd400a8009167e2d040158425005e13a404f401593ae0c340b38a6513ae005401a802d145e289c21b400d9d7e0dac5c2800d03ee07e46d28e77046615b418c87c71d062e4c259859d06ba16843fa8f7103a6202c06988a912fe08d454c4013968200ac59f8009005e0d140098a03076900e601780091cde2cfc5a0802b084a356439e8609166a37947698ce70c66044c7418705096615b418c859d1e7e00e477e804b005600bc5a08009029218cc4d982cb0c86237438f883315ba03840a480150076049c5b184c9145e289c52d87d707da232a025cebf06d62e141ae800d1b4a168473b8a990fea2e4c4bf88a901a6202c7b881d280732d0421284e910862c742a4402f80722d040158b3f001200bc4eb833300d6108c0a48441002a00ec05489d080733cfc01c836b1da600bc2598e6f1d0637946ac873d19ce044c3828a4312fe22a475f89411dbe3bd40338e7717261a7414886091b7613042b883190b3a29d42d0828500962cfc202800916820ccc05f86c705d22cd401584e9090a084407681b700b22c7409b878e80973bf47b881d2807300ac5a08009029226cc3218833113a0384419871f002a049c5b18a2b1462296c3cb8a86805f2cfc015800916822cd421284e900c6017c207841500da2e1419980ed164221cc03587cb00b213441d0835f013605dc029802f061d005e43a887b16c5002600b807516821f6459f80390a0e142c5a0807f04ea18e41998b3f005613a424280090051005e6f28d590e7a2d040258b3f1b4a08cc6738113153225fc1b58ed31d7e39bc304856d063201d474184b30b3a0d742d085131dfa1f647ce84c1029a3dc404640098022038459f80170e3e2a7c5158a2f14b2289c52d83ed0ed21ffc004407580720e5c0154071906a026a00bcb41084a005c00781f708a62c443f6404b80722d0459f85130a0e142c3ec802b166a039c0258275018204d40bc8b3f084a13a4242807f1642044402e807103de07dc0af84d7019101c60de808f0661012e050817909d22cfc2428333016201d40478ab2807337947378d590e7a18246dd84c10ae20c645a08b3f0a263bf47ce8ed306d600e475f804b1d0612cc2ce835d0b4208d43828a4312fe22a44a08edf1dea202c1498f3f0f9a019c73b8b930d3a1fa47b883bc80cf27d46d28dae80972d0459f87d900562cd403386390c3e03cc0254067968200ac01c8f3f1d7e0ccc1b58de51cde356439e86091b7613042b88319167e144c77e87d909d22cd434c8f9d1da6339c36587cb0226089c382876d1486334c53b897f0aae042400e873b03ca0d7476f85a11dea1fd440587cd1ee20ef43f4869d079615846d280ea80970ccc2748063081e2c8436487cb152e046408f8173132900e66ac8b3f00562cd434c8ed300e21b2c7b8883315ba0dac2598de51cde1cf43048dbb098215c418c8e830b3a2d040738ce702261c14521897f115229d42d085131dfa1f647ce801114d200e43158cd314ee35b42ab8109003a29b4025835500ce3b7c039403993661cd438f8a9f134602c449289d5139a0fb410b8681007101c65a08b3f0a1600ac15d8b41066610942748b3500c6017c207892d16421f2c54b85c306ce0d8c1d083a5060a026c0bb8053016a00be0948265083900ae0158b3f166a00bc038804f96820ccc05d837311720b642ec402b968200ac017804f1bca356439e8da50466290c4bf816106d63afc1fc8f3f1e9e3e7476980871dfa3dc406589f5046a36ba081c4111425021e59f89de809f2cbc59a402f968201c401d802b005e021c0278ebf1cde3d3c4eb82d50a8e3bf446f88d90e5e356439e8da5046612cc74183f91e7e18246f28ed3046a051a027c08709663a0c6f28e6f1ab21cf43048dbb098215c418c859d005e1ff438f844116822cd4038803b06660fe479f8f4f13ae1fcc16a88df11c2236423482cf0bc6261c2f081f30d6e2be405180e10bfa18d411a82231ee2013c20280411529013e77e804e81c32c140eb4087967e2d040708087166903b623981fe810f13b419987c9055a172404340e180e22d040158b3f166a3afc7b880c51dfa39bc6f282351ab21cf430484c11b7615c418c8f9d0e0a290c4bf873b06ba02bc0f289f501bb36946d740c586660b941ef80c480e32d04017802b0fb22cfc285807101ba275c1f78b3f166a11d419980490c721c7c30f80f3008a1e54018874f0366114c211885d029621940e3808b000a150413f846914c503765a08b35165e01c2043c48b010e0f9a038cd590e7a) (ReplayFast.packedGroup 6 0x3cfc5a08b3f0a263bf4006836b1da63afc2598de5001200546738a710fb235b46ba80db0e0a290c4bf8e6f1d0622a44a08edf1dea202c3e6822f0e760d742d087f51f3a36bc4fa8e7717261a743f48f710779004e242817703310036416800880031c7c5a08b3f002600341b98b3f001a2d040048013066613b400086b909862af40fb81f9058211844108835006a2cfc006800100121ae43ed801316820ccc27684c303ee07e41608abd08862124018403581762042018c7610eca0434428400d8012003459f8b4100620004009802b01760ccc24582d300c6103c4ee8b5508c610bc08d841f08e211b43e784ab0946021404e84150f8a0e941d081308063002400687330ffa1c7c3ed85110db602aa006c00107f2002435c8f3f002605847a787db1682379459f8ed319ce277c05d8a711dfa0034276863304ea3dc4018882d001100c619983ef06e6013c55e8da50bb2130c266871f1aae08cc16c8077053a030c26984d11562110c089846106f204cc54b8a991b5e11b40ab80df03c225fc3a58225051604944f380e514ed003659f80131682277c77e8ce714e20fe479f81611e9e3e746f28ed31ada35d406d8705148625fc0068ebf06d600c45a0800d06663afc6f28ce714e22cfc00989df1ada35d406d8705148625fc2608dbb1dfa00040b08f9d09160b4c031840f006a00dc255811a806f0b4c3f84035952e36946d78f71165e27d46ab858513d20d74057817b1cf215844a182ff05620782018cf71019627d46d28dae801b20b400440018012005400680a104ea2d042768013167e02ec3ec80090d721f6c38f87330f7a0ccc03f802f00021f0c0e185350eba110c29f8423067900be5a085d3037a16fc0ba842304421e24221400d99ce29c45a08b3f0a263bf4283850b176a1f641fc80090d723cfc00981611e9e1f6c7ce8de51da636ec260871f005a3afc6b6836b066635d406d8705148625fc6d28daf13ea16141ae85a10fea16bc7b880cb04e2122c1698b2f1ece355c7ab800d0f9a202c77a8edf02f639e45418561128635fc38b815701ee119418187a6805b1ae438f87bd0fb62b740f187330f86271c30a85cf0312152a00fc6cb19ce1bf403d401380121ae4016801f00261b7401786d50e5619ec1b085f904c100be016802f00122d0400f803113e61ae4541824913ae038431c87db0ffa1fcc06882d511be11a4028820d15aa03a4185810b03d100c6004802f00262d0401683330d72007c3ed8abd0886275c23480d105a900be009801f1682002459f86b91506122c017842f00620d8426980d48063174c0308628805f2d0419984ed06ae2af438a81f703f201c4415402d803e004c73780091bca3b4c673863314e218244168ebf06d6151c6d28efd046615b418c803712fe2a6406d8d6d1ae9007e0048015003e12cc7418b41167e144c77e8e6f1e9e00247ce8de51da6339c53886091e7e20b41fc8ebf1ee20dac6d282330ada0c642ce835d0b421fd42d782711ece3d5c3e6880b1dea3b7c4a088a912fe2a6406d8d6d1ae9007e00980090c66005638f8014802700245a0801f002600ae54186b90e3e1ff459e844113ae1fcc070803b05aa17f446f88dd059e18bc0858ad515d1004e004801f0882004c6ab873d1ada35d4541802b04e625ec669869b1372015a015cb3f1682007c3fe80090e3e2cf401580131aae00b477e8f711d7e379473784c11b761cf4304857106323e743828a4312fe1cec1ae80af03ca27d46d28dae805b0ccc077402b8012007c36e87fd0e3e1f6c28889b30e461b640e188250dd22164344401f9bca39bc2608dbb0026355c39e86090ae20c647ce8ed319ce044c3828a4312fe1cec00f802b1d7e0dac1ae85a1005a339c0098d57003e00ac6f28e6f098236ec39e86090ae20c640898705148625fc39d8ebf06ba2d041998f9d167e03bc77e8f71015e07944fa8da51b5d00b674188a91ee227e44fa8da51b5d00ae4168008803f379473784c11b76004c6ab873d0c1215c418c8ce702261c14521897f0e76007c75f835d1da60dac2d08b41167e144c77e8f3f0fea3d3c1fc85af1f3a3dc41388f671eae1f344058ef51dbe07944fa8da51b5d007e416800880272d04009803b00122a0c00f87fd08821c7c3ed86390a22038429a86e70dde2c2c4ae82cf025a225c29589af049619645718ac6803f004c59f8699098236ec7378f4f1f3a37946738a710c1215c418c84b3003e3afc6b68f3f1aea0fe44bd8f710e0a290c4bf873b06ba00ac7b88b4106660dac7ce80bf080a03143638e83015900ae77e80af03ca03744fa401f905a0022009c71f001200545a087d9167e144c1178d6d1dfa1a647378f9d1bca3b4c6738a711aea25ec3828a4312fe1cec0098ebf06d60d742d084b3003e2d0459f85130fb200241178e6f1bca339c53886991ada35d44bd8705148625fc39d80131d7e0d74769836b0b421b2c77e8f4f1f3a3cfc54183f90fea3dc42d782711ece3d5c3e6880b1dea3b7c0f289f5030e334c315874d115a254a00fce831152250476f8ef510160a4c7b880d90fd21a745c98e7713ea36946d740158ffa2cf2009c711001300ac009817900122cfc5a0842509d209d405080bb0666109c03f85d3037a08843f6871f001e1e2421184530886150404583e880272d0459f802b001212142128013002a)) (q (ReplayFast.packedGroup 6 0x2bdc03180fd0016356439e87050ada290c5978e6f0b063cfc38f84c11b760fe47b8869901c2119c59881ed1bca25fc39d8005092e04bc75f835d1b4a36bc01c8e771142003c4f4855319ce334c33886470c8a22da002c0b903da00040178b3f1ada2f545858b131f3a001c11a8021002a122c57b806301fa0d4c11d87b30ffa123401181c50e42076c04881c312ba001400b4003800200bc59f8d6d17aa2c2c5898b411f3a001c11a8021002a122c57b806301fa2cbc38f80e10022052449d800303de09a424b81e9092e004457b89d3108e0b3c46b8a8d148a1df437d86810bea26bc1cd889701661922001cb13168200bc59f81491ada2f545858f9d000e08d401080150022000449d801b09162bdc03180fd0e3e1f1c0f68003167e2c4c5a08149002224ec5ea800104761ecc011872103b60e6c4ae80168007125c0f48003081e13a415d809d073d005e32481e8802b000457b871f1ab21cf43828a43001615b40178b3f1ee21a640708efd1d0612cc4e98267108e0b5446581911d7e186c0148ce713d2252c00a82870b3a0d7401980e105ae000457b871f0022289c52280170eee054442589470aed00ce01280331cde002401c8e7717263b1c473403993ea3792019c88310f2098c4f98b62804b296c512815080432d04589802a801f3e7477e8da51286158424e8ebf11f6213a003c02f167e2d045898bd500021f6c1a980d10c1a19ec0198007006600041a98bd5005e2cfc5a08b1301a2183433d8a830d721f6c11d87b3001e122c38880ed0042076c0ec81d5034606740d08a8b01e2119c231857b13e610c427e8a9b010a0d0407184df09ce126440a86cf06ee01e4082402180462cfa007c7b300020d4c5ea8b4116260344306867b15061ae43ed8b0b01c2274c16a8037151603c443e83f712261f4c2fc802103e9001e288860f03da001c24580390862107c27e806108c6068c1ed400780020d4c5ea802f167e2d0458980d10c1a19ec3ed85110c1e07b436c87d30dce2a0c35c8b0b01c2274c42382d50c36232c0c888df11b60fdc43a800f13e610bc21880170b5a178c0038275103604ea007c6b9167e0e0423381a3035620ac1ee8abd004a0cfc007829880732cfc245848708ce0ad417081ab001d00de16b815b06162b54221403380020d4c5ea802f167e2d0458980d10c1a19ec57b873300b6070c0f685f5040200d402f848b00c6107c23381a3006500d64e989d08067072c17786c304761bea017c02f0002058c59a87db0d7202042fc816c8043000442389d30042234c4658877144a2d8a018c8df0362234a017c033166a2cfc017848b16822c4c5858bd50fb61ae40408a8301c2000438f87fd0bee018c57b873306a62a7402d81c3006209f401a833309da18a407b85be806700bc0318b3f09162c4c5858bd5166a1f6c35c808115060384000871f0e660d4c02d81c303da09f42fa80390f6600d440f827507b6086427e82b500621f0401989f3082600da01cc02f16262cd43ed803f00422a0c35c80cf0a32020400087330fa62bdc38f8b0b17aa03844e982c3108e212c08b805b0c6626bc28b85f51422080446b81e90326259c2868b4c806f02f40f4403580022bdc38f8063167e122c59a8a830d721f6c10082d10df608dc3c387470d861e3c01885e303d220f44178033048e2884169863f031e28d41f5812a80632cd42bd8652805f00044e98b1317aa2cd43ed86b901021c7c57b87330586211c3ea87d300b6070c010884b0bea234c2348517059e1ecc1e6402d8d96339c6d285508057026400c402995ee1c7c3fe85f70882051421d8ac6802b36ec260810680272a14233400d88ba020a004ce6f1d0612cc176400180022d040068333167e13a4242801316822cfc285850700121ae45a0800d00fe028413a8333167e00040bc84e9090a1f6c38f8b43005e0664198401380d60b2413c84d31682003403f82750666000459f84e9090a00a2006cb41000200340218b410666005459f8001001a01ac0048b41084a134c24283810056109427484850e2a0b840818012802b1c7c59f8001001a01ac21180090fb62d0400a86a90d7218dc73782cf08861e245418f3f06d63afc6f284c11b7636942b5857106323e747698ce70d962c8405b8a7112a607846b68cd302a603ac37e81c90ac2011c39d8e7907960d74450869d01a6168414882850f9a00b459f80ef1dfa3dc40e9402d86aa16d41478f7107790056000800d167e01ac211871f00121f6c05284c9150626cc42b400d96820ccc79f8b41167e144c77e802d06d63b4c6f28009002a339c53887d91ada35d406d8705148625fc0068da51b5e27d475f80010a16141c05d84270026031c76f8ef510161f34741822f0b0a0d742d087f5098236ec7ce8f71077a1fa434e803d0ac2007c669862b12fa08ec0088b211ada2a0c49d89b9157623fc080891f1285004e274806d0f96004c0de402d80121f64016400d80622d0459f85131dfa3cfc3ec8009045e379400a8ce714e235b46ba80db0e0a290c4bf8e6f0e76003475f835d1da60dac2d087f500022c8454186cb0a0e142c38f8dbb09d21f6c7ce87cb00c6103c1d381e1002629bc1e088e112a6334c37e83b713ea39dc0f28edf1dea202c3e6803502ae103c03183250036077406b40359aae29b41e5869d0fd23dc41de40319b4a) (ReplayFast.packedGroup 5 0x4001806f19a612a401786991aea25ec3828a43168200141a98163165e39bc2c18b3f0916211c57b82671d7e274c031871f01c23bf46f2800712fe356439d855306ba252c4fa81e51cee003c31c80ff0bee1ff423d87a30fe610240908237158e2a3446b400f9ab22cbc7378f711f3a3afc365869919ce00b41e58ec71dc22b0c2d3880b0aca03643f485e91b4a097a002c001000601bc66984a9005e1a646b68d7512f61c1452182671d7e058c2598e830e3e13046dd80e11dfa0d4c57b8de5045e25fc2ce835d000e35642a9894b13ea031c00e8b931d8e3b8456185a7101615940028ce70c7203fc2fb87fd0fe60694599400599a612a434c8d6d1aea25ec3828a4312fe3afc6ac8553129627d406384c11b7600745c98ec71dc22b0c4058f710d963e7425980050bd21fa406c40078e3e1ccc3de860f0f86216a002ccd31d060592001c003005e2d0459f80050916018c40f81bb0c52001c21783e6800b000457b871f000609d4010802f167e2d0458580e113a6211c16a861b11be236403f8005001e107c02e83db0462076c361895d16dd003e00089d300422cfc423861b1626003c4ae870f0f1e084c10f8356801f2cfc589800113a60084423861b11962ca40708b0b05aa001416b88d911b6237c57b871f06a62d045ea803516de1b0c3608a35144a1e3c02d8b6303b621dc1998239157a1eac263849301ea221a003cb1306ad001616b88db11be000457b871f0f4a1fdc185835115aa124c35b803712b9000e0178b41167e2c4c6b68bd516163e7400382350042005479f848b165e000457b871f07f2018c07e80031e9e00142188b231bca005c6b6800b000e356439e82350e0a15b45218b41005e2f545858b131f3a008400a8b2f1cde160c59f80051bca25fc39d843113ba000c7a7800109162bdc03180fd1e7e0fe47b8869904761ff424682310046071467383b900aa076c4f4895d1296106c01c8e77114229d40074017892e002c6ac873d0e0a15b45218e6f0b0625fc39d802f098236ec7b886991dfa00041338ebf06ba005c6698553129600e473b88a1093a15846d28942802f26e402b400f9f3a3bf4133831506ae3afc3e08027045a23f2002cd6d0016001c6ac873d046a1c142b68a43168200bc5ea8b0b16263e740108015165e39bc2c18b3f00be003c6f2897f0e76000438f841f000a125c0f689f300063d3c2458af700c603f479f84c11b760fe47b886991dfa099c75f835d002e1c7c3ee89b9116e141446280b30229005e6698553129600e473b88a1093a15846d28942801f000c7a78001005e2cfc6b68bd516162c4c5a08f9d000e08d401080150916))) (q (q (ReplayFast.packedGroup 4 0x17cc4af824f0d0e0aca004cebf001236942d18daf13ea39dc5c9800f19a61f74393800d00ae2b5435f8150802b211c57b835316821c7c59a87db0d722a0c3998081006228e402d85f513be0804351400f9f3a3afc7638da51dc2007c0df8068800f000416a8847032200a430d842504220e3c57a83c908de11cc4238af70e3e0b544658237148a05443be877703fa08ec0518718800b013400c4003967e00bc0028275000600045a0807f000e03ec2c8848b00be207c01184fd131e107c14c8297038e0afc044806f08ca067c0cd8105021e0fcc0608b60800f0004423800302c6274c5a08353005e001413a80e10e3e2bdc003800f0c72030431e87c30bf21c8436082a7149620143d88a5f15222dbc049803500ca00ac053809505ea06ec10c850b0a0e082c2e181d903aa0d941dd813910ba0552007c0e1005e001400089d3000e000c0b183530e3e211c13a89a116c22a7c4d7800f0002000c5b089af0e3e2a7c4e98af7108e038403282d51196064446f846910ea21ec5478217169a2b543438492801f003c548861b012e27b40908502801f2bdc11886c313da1be45478a8d18161a045a689490aed001e0008af70e3e211c13a86ff0ff6076c032895d05aa232c46f88d908d22a3c5138a4516de1fdc0cb4005898235b40058dbb0ae2) (ReplayFast.packedGroup 3 0x8040a1894713e626b459488751429004657b8011148a2a243bb85ef0c5d003e0008b41000a2cd442389d311962a3c35c87db0e3e0b5446d8469001a1fdc0058442801b2bdc24b8b2480172b5456c88868013000c28f899f13222d04585898913322c1400482e315dd00260008b41000a2bdc38f8003108e005416a88cb0322236c0128007001227cc1c286bf006a17bc286831a8013000c0008b41000a211c0038f4f09663a0c2608dbb1ada002c2b8861b0cba39bc16a81910052339c5388d7501b61c1452185830b3a237c470804107c62bdc1fc8f710e3e004c79f80f91bca22a453a8009108e2bdc1a98add1066)) (q (ReplayFast.packedGroup 2 0xc2a34001800600042898b408003000c00082e315de2d02000c001000600245a089d3000a211c38f800f11962a3c16a88df11b611a400687f70016004410b80070c7a18ec235400780122d0400282d511b6000442388cb151e1c7c00687f7001611a446f800315ee038410b8007027a124c2bb86b712ba) (ReplayFast.packedGroup 0 0xb39166e2cec59f80030002144c5a040018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404a00800a40000804000000000000000001000a0000004100400a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404a00800a40000804000000000000000001000a0000004100400a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a00800a40000804000000000000000001000a0000004100400a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 42, 52, 58, 85, 87, 100, 174, 183, 202, 205, 207, 219, 229, 231, 234, 242] 0x404a00800a40000804000000000000000001000a0000004100400a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j17.mp hpred)

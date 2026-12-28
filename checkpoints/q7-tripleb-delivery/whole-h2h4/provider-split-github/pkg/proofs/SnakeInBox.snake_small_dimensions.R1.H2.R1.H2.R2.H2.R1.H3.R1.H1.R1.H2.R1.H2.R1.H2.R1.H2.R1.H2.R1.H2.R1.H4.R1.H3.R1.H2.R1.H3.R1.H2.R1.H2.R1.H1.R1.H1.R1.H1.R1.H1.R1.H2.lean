import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc21742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021c437831) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3646a855)) (.fork (leaf 0xee19c31847) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda19416825)) (.fork (leaf 0x16629451883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd159b244)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c668c9)) (.fork (leaf 0xd619431843) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x6704e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x20220430841) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11e88c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b44682d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e638c698b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xc217c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb956b236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14224447889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd8daa248)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1d434865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e899) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13623c45883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x120890)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe45c1380)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ba1742d81d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb5563234)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea35462895)) (.fork (leaf 0x398370680ce18823026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd55a3246)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1d432863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11f88e)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac2682d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee35c5b897)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12789e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842c851) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x11d80a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21a432849) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdc5b1360)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c48821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcd593242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1b235c6a8d3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x110197) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe75c7250)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c658c7)) (.fork (leaf 0xfa1742d84d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762744d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb355f2bc)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3646a855)) (.fork (leaf 0xee19c23827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2444788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x123816)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c66851)) (.fork (leaf 0xda19431825) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2102202402803004)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e63ac71863)) (.fork (leaf 0x14624c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1b435865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be33c4f88f)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe05b9370)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1be17c2d81f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xbc5712e0)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c27847)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4778ed)) (.fork (leaf 0x16224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdb5af24a)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c4e821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcb58f240)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1a233c668cb)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe65c5250)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3446784f)) (.fork (leaf 0xfa1742a81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11b806)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0ec1a833)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x11218f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124818)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e234466851)) (.fork (leaf 0xea1b434865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc758730c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2ec568ab)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf24e)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x4e01c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc05792f0)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61b435863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd219c32863)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16625449883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12681c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcf597242)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22644a889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x129822)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1742d855) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235462855)) (.fork (leaf 0xce18c23827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xea1941a825)) (.fork (leaf 0x1662ac51883) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd259d338)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1e2344678cd)) (.fork (leaf 0xd619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x6b056)) (.fork (leaf 0x1be2844f81f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdfdb836e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 9 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be33c6384f)) (.fork (leaf 0xbe16c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba56d236)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1d22a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x114a27)) (.fork (leaf 0x1a224447889) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd9dac248)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae35469853)) (.fork (leaf 0x1ca1a432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f89d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668c5)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e27c4b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1288a0)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be3446784f)) (.fork (leaf 0xba1542681d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc758db)) (.fork (leaf 0x1b627c4d893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1ea1d432855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb6565234)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141852))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd5da4346)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca19431845) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11620c05803)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21b43282d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec4f89b)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10218428821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021f43d86d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a432849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4688b1)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744c821) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xce595242)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1be36c6b8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe7dc8250)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de344678c7)) (.fork (leaf 0x1ba1742d84d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1762744d88b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb4561234)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd45a1246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c234467851)) (.fork (leaf 0xea19431845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea39462865)) (.fork (leaf 0x18628c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc4d82302)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c64859)) (.fork (leaf 0xda1ac3282d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x17e2dc4f897)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe0dba372)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de37c6784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbd5732e4)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xba16c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdbdb035e)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844f899) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2444688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x121812)) (leaf 0x37c3f8600bf1742d85703e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3ac678cb)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc6250)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xc217c2d84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb8569236)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1722d41c835)) (.fork (leaf 0x1131a7) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11518f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd7da8248)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1a432825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x12222408809)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15623445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc8589310)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x1da1b43284d) (leaf 0x115623444))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2644b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe3dc037e)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce19431823) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x5702e)) (.fork (leaf 0x17e2844f897) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x2022043c841) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e440879)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x16625c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd219c23827) (leaf 0x131832))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1422741081d)) (.fork (leaf 0x340380600a113826048020) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x122894)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x138840))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc758e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe95cb252)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xba16c2a84d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023e4748b9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c436851) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb1d5c2b6)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee19c31827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x15a29416825)) (.fork (leaf 0x1c629451883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c244)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1c2344678cd)) (.fork (leaf 0xd619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x6a054)) (.fork (leaf 0x17e2844f81f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba15426845)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd95ab248)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae35469893)) (.fork (leaf 0xd219422825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e891) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15623c45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10a16d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba354668c5)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x128820)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1742a84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17627c4d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xea1942a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea35462855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd5da4246)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xca18c22825) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be27c4781f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc658523e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21b43284d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x14227c4e89b)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe25bd24e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842c821) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11d88a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21a432829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4748d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdcdb224a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844e899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcdd94242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe75c738c)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be344678cb)) (.fork (leaf 0xba16c2681d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11a804)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544a855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2444788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426849) (leaf 0x123896)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1b432863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x610a212422843084)) (.fork (leaf 0x13e25c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da39471865)) (.fork (leaf 0x18624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc4581300)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ba3544e895)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe0dba24c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe17c2781f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc778df)) (.fork (leaf 0x17a2844e81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbcd722e2)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdbdb024a)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1b432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844f899) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d638c6586b)) (.fork (leaf 0x13a2444688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcbd9031e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1da3ac668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5388)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb7d68236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1111a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da394668ad)) (.fork (leaf 0x11318f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233448851)) (.fork (leaf 0xda1a432845) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x18620c21803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x13623445883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc7d8830e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1942682d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac568ab)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe35bf37c)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xce19431843) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc0d7a2f2)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b43582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63dc798b3)) (.fork (leaf 0x13625c49883) (leaf 0x143856))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12689c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e636c69893)) (.fork (leaf 0xee1a433847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x112a23)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xba16c2a81d) (leaf 0x12a824))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3646a895)) (.fork (leaf 0xee1bc33847) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10f18d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd2d9e33a)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c66891)) (.fork (leaf 0xea1b432863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x79072)) (.fork (leaf 0x1be27c4d81f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23646b899)) (.fork (leaf 0xe21b435865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe05b924c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17a2844e88d) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbbd702de)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x1722c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1161ef)) (.fork (leaf 0x14224446889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12581a)) (leaf 0x10d1c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1b432825) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15626c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be35c678c7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1458da))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe5dc4250)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3446788f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb6d66234)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x720dc1a833)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x11018f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd65a5348)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233464851)) (.fork (leaf 0x1ca19431825) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc758723e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da394568a5)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe2dbe37a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x87)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43685d) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbfd782ee)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d21a432829) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1d62b45588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdd5b324a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e635c69853)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1541a815)) (.fork (leaf 0x14227448821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xced96242)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1742d81d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb4d62234)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd4da2246)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234467891)) (.fork (leaf 0xea19431825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea39452865)) (.fork (leaf 0x13224444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11f80e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b43582d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a25449815) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12781e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x116a2b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbdd742e6)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1d21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b4558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdc5b124a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4c821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19a2444688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x121892)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac6d8cb)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e32c6384f)) (.fork (leaf 0xc217c2d81f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e42c839) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb8d6a236)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1a432825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1322240c809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x120810)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1da1b42682d) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe45c124e)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1c619c32863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x6604c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718a3)) (.fork (leaf 0x20220438841) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45688d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16626c49883) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xee1bc33863) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x10e1a1) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744680d) (leaf 0x140850))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd0d9a244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x862219c8750865110637d86f9043110c62188a38886b291448d88b4886721cc10c41b1836228f2218c63115a618ba217c75b04e9106e4f589ef14a510662398aa708e9104652288b515ee22ba202c87b0df6182c2e0440190f208621feca4106d62aa41b3436b86d629021fcc6f7148d0f5612f8520879f097c1e58520874f0c4c1868216874b11bc23b80b30936086a1c4ca3d027a13c415641e1915a07844594387849e1bc43458686870704f4245437f948e1bc41b0c9e113890d76098822886b71b4436b833686af06ac51e43438e9e1d54529434193c227941d9433f9472025413f80cc867b18d451c4337917a0cda19dc8ed11ca294a19bc8c104390cd631c8a388663028c10f432d81d603b410d432b90be218c10c432984522a2c112432790722902192c39d0736085a191c37106ee086a188ceb71d8d0abe1578d1686130abc68a4307855e344a182c2af1a210c0e1578d0e84cb0994618430184ca30ba17fc26518590bf61328c2a85f7099461442938526308a17cc29318410bde1498c1e85db0a4c60e42e98526306a14dc29b18090b6614d8c0285a70a6c60042d185362ffa167c29b17f90b360058bf4853f0a7c5d142cb853e2e82164c29f173d0b1e14f8b9c851b0a345c14297852e2dca162c29716e10a6614c8b6484e70a645b1426796aa099c1398b468583099c5a142bf946e17ba15eca370b290aee51985848573218452242b788060fc215ac61b0e790ace51c803f01910ac60708a3a855f342c0008d0c855b069c51e42ab9476037401580e2855325144a38218854f1b341a2857f007e28e20c6c18d0d99017e51f834700be0d3a152c6cb15861b22151cb7b16fa026a150c5ed14890a6e5fc824f17f50a4e60b8c19027f04fc51e4291980e2a0c604428b986630d4137c173147909966128253184d098e5f28be3177229f45dd400b974e002c14e829f17be098c5c98ba31766002c14f828d17be098c5f08bc717922ee45dd8baf17420a845c8426397a22f3c5c48a7b1715002e15182a5053e2e9414e8b9705362e1c14b8b7905260994137828b0522098c0058ec51d862c22005c00b162d098e1318b2485230a44597428b85162cf2137c26f169909961328b5c85270a4c5b542a5974e2eda151c29f053a0a345e58bcd17722eec5d38bb317462e54150cb8316f629d45be426784ce2cc41118b3284cf099c59a429f973209445cd429d851a0a6c5c2428d853a0a7c146827304ce2d5c5ac8b51168a2d1c5a08b35031e2cca14fc29916cd0a7614b8b7485370a6c14c829316d10a6e14b8b7685332d7c0018b60852f2db41158b6e852709941468b5a84cb09bc1328b4a84df0a2c1378b3a85170a441458b2c85230a441498ec31d822c1a149c00b16290a461318b22851b09941398b4884cb09bc1328b3884df0a2c1378b2a85170a2c1468ec11d7e2c12146c00b16250a2e1318b2084e709941338b3684cb09bc1328b2884df09bc1398ebf1d7a2c0a139c00b162109be1318b1e84cf0994593826704de3aec75c8afe84df002c586426784c62c6a132c26504ce3af475d8b0084cf002c5874265963a098e51a8b18801728c4585400980122b04005426180122afc005425f80122af4005425d80122aec005425580122adc005400780122a840054005800a298c0034253800a29840034251800a297c0034003800a297400340018002296c001424f80022964001422b8002295c001422380022954001421d946e28cc527421b946a28c45264219946628dc5254217946228d45244215944a002a109c9ff001508464d8800a841f26bc005420b935a002a104c9ab0015081e4d4800a840b24dc00541f99266002a0f5c931001507863d8800683bf1dc400541dd8d46001a0edc69f000d07662fa800683af16f400141d58b76000a0e9c5a9000d07462d38006839f169400341ad8b46001a0d1c5a1000d067e2cf8006833b1594001419b8ac6000a0cac55b0005063e2ac800282fb001c2ab800482f7001c2aa800482eb001c2a8800482db001c2a7800482d3000c2a6800082cf000c2a5800082c7000c2a4800082bf000c2a3800082bb000c2a2800082a7000c2a1800082a3140c004414f8a0200220a6c4350011052e2198008829310c40044147861200120a2c3070009050e182800482830c0c002412f8602001208ec2ff0009045e17e8004822b0bec002411385f20012088c2f7000903de169800081bf0b3400040d585960002063c2c900010316160800881870afc00440bd857a002205cc2bb001102de0a88004816b053c00240b3829a0012058c14b000902be0a48004815b051c00240ab828a0012054c1430009029e0a080048133044c00040978222000203fc0b9000901f605b800480f702d400240798166001203bc0b1000901d6057800480e302b4002406f81560012036c0a9000901ae053800480d301f4000406780ea0002032c0710009018e037800480c301b4002405f80d60012025c06900090116033800480870194002402f80c60012015c061000900a602f8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x24a452242d5800228fc1a7805f0a9a0b522b1c2930a7a08642c78562894308ac0518080806b00c401a84a08c7b09f409482008c77277c4f282e708ed0466127843d023e046231cc22b014602022c9c9df0b25158611585608a9308ac30085608a8f08bc09185490a8d14fe4f989f50a7d18de11185628a47127429142258262089231ac00105ba10ec16a4633923624a41fb4631849e05ac09c811880130024517462f845611821c1c9f50705101611584048c5709fc13a4627947218cc565833482ab094c24e8133036a04940aa41e183c2291205dc2510175189600087848a7320cc520426184c214e2066c0cd1471188e3188a388c4318bc51c46038c6628e22ffc8b5148917f64578a448bf722dc52242bf814a0afa2fcc00105a916ce00185b28bef095449c45f5907a29022f9c83b148117be41b8a408bdb093c08c443784aa10da2eec22b010103460688a388193032451c40cb819628e2067c0cf14710d1e1a38a3e805b088c0164345868a28fa185c00506151416129815484bb097428241a9835228f2039c00300e504fe09f8a370d31176e12786868587001c161436586ca29022ecc34f147d0d361a68a3e86930d2451f45d784c2289a1b6c36d14810d8e1b18a408bab22cc52245d1915a29122e7c9cb148d171e4e18a468b8b273452345c19392291a2dfc9c5148d037606e8a3a8b7b08ac2e045bb8caa28ea29dc65d14750b4e32c8a3a8593002429d403f807e28fa14cc2d305922fb45f78be517c6098c2dd82c917da098c5f18be517de19a45e88bd5177e2e9c14c45bb947203cc5e78bd5177e2e9c14c42c9859216ec2de82c9174e0a645e08ba9058e15cc15182c504e616141608b3f14d22d022dec2c917762efc5d382988b772ee45df8ba7053116e66e884f31ba516de51e8131036a06c2071c0e3147516d6031821a8b0b16145a9444d889a3a2a2d8c44d1d110b261648bda85470a8c5bf45738ae62e322d7c1ff150a080a2d6cd7f06f236020d5c22b073a06aa2d5ccb70e4632e22d4cdd11186374a08eca3f068e04741a445a7864a101c1fb45a5800a086a2d1ccc3198a32dc65c8cab153e328a2d0ca4712c627121a5c34b147d026651f834f14ce0d2a04bc099012e0ab22c8c227043e124c037853480b7016c2c88a3a8b3f262c2b2459d948220ec24887a3148906be0d78a3c8b3704e451e459593b62754529459393ca0b9c237458d87ea2ab41f7455794820c3c21285568ad30b9c289846e86d322fc45d8a52859b0b8c24d8472853b28e40688a6701990a6e116822685271ac435b821885230da4520428d8d721aec10c4265844615a2005c2910b1a09941498297182a0a6c0058ba7051a2ebc16682631785002e1668263053a2f1c5ee800b17ed16361458c3e85233144627858d052231022c6c29718220be418082d9851630f214bc2d90b1a0b245ee8297053a2f222c6cbf305922f645e78bd117e22f9453f8be285930a5c5e28ba70533099c5d5429784ce0a345d84267859216342c9829705321614133459385462e022c6c573171d16162c6858514762d3c2c88b508b1b290451e8b5100ba2d3a2c2cb4f00b62d422c1ccfd000e33fa2c0cd37000a34e22beca3f1a8a0c6c6a344298afa28ec70184291c0915f670184a31c0915ee72e84dd1cbd0b2e75382611d510a7e75780091d610a761468bb5053e15cc14e8b92851b0b2c2bd82a3051915ee2b98b908af329142bc8d2b05ea34a22bcca411a521e8c695424d996e093465c4575948e110420089c28ae72e240528b8a85072f8c5f286770cea08720d5c08d0101069e66f828319c102a651e81a7015206aa2b7c21d04a2086a2b5c5770d99159e000831505ba0b522b2c97b15da25d22b1c6030ae215a22b0c86b0b9617021cbc397147d157e3ed87e107e1129672184a51c8915761cc838f0435156e09a82248ab3291c4e18af31395155e52083230436013c1fe45558cc608722a9c42507e5153e51f834f00be11dc23781450a9d154619680390195153e059821a8a9b044c10d454b8c6e28e22a4ca770401151e117812304051516196821b0a8700e406945418a1608cc0ff453f8276087a29ec7d90fbe086202dc05b147914de21d84710a6b126c24e821a8a6729041b4836d14da128c51d4225845e089a055c21f044a02ac298c231043514ae4ca82e7068d14a604a80c8887f10fc4b9452583fa29c410044dd89ba28fa291c1250831148624e812508e9147e24a8a89091d144610e80050659140e4408da68a0319e433d8a5289ef1b6436f8a52880321ec20044f391a6233410e44ef8a260eca276c8b114890d9e1b38a4089cf31b464144e5996e08d465c44e39246238a266c0230096009426644e1916e2b3c45840e581ca28ea26fc8b715a222d226cc50904010d5e51e81b115120d5a26aca3b01cd1346738825d1ce5133e51d80e6899b28f409e81b0885f1d1c21744c99476039a263c0e71475038651d80e085430fcc55a83ee814b02941508a3a897f368c6db44b79c1e095470844a99d2212a225aca3b01c1097e12f8e9a8953097c74c44a3925a2912250ca390e8e1814319447b8e8e1ad40eec6c703ba1b12234c6b512f5118e2838a5088c318042e0445b876e2a9c1dc44539c86127c722444d9d0a1454743425f9d2a097c74b444590ea0aa2221c6ff0dfa) (ReplayFast.packedGroup 6 0x6540c785ba8fab291c4f985c08fa719943338a5280931334024802c8c5f13c426245e58bca18ba3e8c17104d51f3e26e829312ed17ce5208a3d027a17cc2fa805b09fa0ab23e6c2df0f911f2e51e8057147a13ec09e816f05591f2617985f8882f105c51f47c7879a086a3e2ce8f13f23a323e1c51914a11f0605180808107027c041400993de00223dfc0a5043d1ef652289f30bd617423ddcc67039631a23dccc730f6f31542c0426789ae099a151c2e70689099e286826084c7099c13182a288cb119424947b598aa0b0451e8c7518ee06f462e8c4105311ece6c487b19aba35ca3d7cc670daa31a23d6c0cd008a03220decc67037a31a2270c4e114891eae28e85c08f53123c55484928f4f1a3c36a86ca8f4b23042f085d48f3b02242d7479b991e325a087c293021d00264d080088f3313f451e42398442124c24c8535092e08e4528479786420c7410b45ef948217bc57383268f2b369c6d74793809a06a23bbce3708a61aa471d8e490eed1e163c28a448f230b7c10b478f9a320bac68d477589321dd20ecc5fb03b21742344c28904f62942087c6890bb504265f28be30212043c10d425d89f20b220e4c1c904b91e2e6e48dde8107020c2ee47899bbe37ba3c3c17104d51e163c283370ba91e165228ad10bc61daa3c1c40707e1074e36281d30d951e064c2898f14a51dfe14989748efb38bc71d8e488ef70f1c10d47799cce13f47344777896e0c2412f85b105b212a41804775892e29423b9c3f5155e0fc23b8cc9719551dbe2e685bc8edb125c27484928ed7291419b821d0f3e17ea3abc5c90b791d3620383f48e97179c2de473984f609c239ac851109a294a107c99f130225f2104c1f914a6082410789768e531acc35782188e4f10f421d82168e4b2524523472386922a941a6471d9472174c330833c8e371d0c38ac6b50e79145628a85c08e1b09fc13b470b8a2a16fa294ca39051e14a2384c12909b60b9c2b48ab908d91c1e16d85f8826f04dc2f64705836a06e410d46e3812a0eca370ca3f05ce136c1a346db850a056413b459f8d6a167a36bca4713ba24ec2df46d38c2616f2368c94112860862367c9410d931e8431246bd947e105a175c2eb147d034651c80d114e6032a34dc0910199197e6d58dc68cb736ac6e046599b0a366a32bcd591add160e6ac8d748afb160c2be4655997a333a329ccbd19a9192e2b78ca68c83324c65345f1992632b217dc2fb19050a2e1458c5e8b2f311462f4585851631622c0cc4518b115e6181865b1bb10c0e18186591b850c0e18186571b590c0e17686551b390bb616286531b0d0b1616285811ae10b162bc82c505da0c0c69045798af2356a162c57f058a192c673457f8af61904668457b8ae6161465f45738ade15fc654456f8ade15ec64a456f85f615cc64242fb85d20bec63742e985160ba462d428b859e0a2c6234551803600642a88a38810308ac045808087330e644258853071e15ba230c8750b9208ac37985e708c115364fd869a89a3288c2f843119446165a133c2670cbd0a8e1338bd5054615345f542cf84ce0b3c1888bd6889b134422644b7896e1132356ce411c9d1aae7208e4c8d5338fc72646a79c4e38d2352ce251c691a8e7128e328d4337cc183469f9b9a379234ecdcf1bc51a666e68de28d2f368c6dc46879af63642342cd7d1b211a0e6be8d928d030bfc6b242af99b60aba33fccdd055d19f665a8cc68cf732cc6634679996a3322339cc8b193d19b66468ca08017002c63d466b801631e232fcbd5059d099e32f82671759197e5d48bc0853f3a7c14f43019d3a0a7a17cce9f1d450b6674e8ea2852f0a5c63142c1852e3182005c2970016319214cc2c118910a5e32f82d906020be414c82971825197e1608c4c8cbb0b04625429f9d420a7a12fce9304bd1136740844c8b6339f42d844d19cb6134225bce5909a10c2672a8308860f380418343059bfe0c12214cdfd096e10a470444b7896e385232dcdbf0cb336a432bcd990cab360c329cd6d0b0315e46ab42ff9a4e0bfa17ecd2505f90bde69182f68afb347c1764579860615f42c08d1d0af234b22c0c5811a7515f62be8d48855f33b415742d199d60b42163cce9058d160e67282c48607192c181858319c633bc67945838b063402325cccd0c8332ec2c2cca50aff32442bdcc810ae731ac17dcc5705d30a2c62142cf97d20a8a145c54d05160bec1748c0b17ce0b3a145c28b186d15365e9831197522ef2139cb4104e50b2e59f8272853f0c4414f82cb1d590a7e14f8eb486230c442a682cb1d55153614f8eb289a31344737857b1cc913462688e7886130c24736857b1cc50c262688e76860f0c1c2148e0c860f12dc70c4305860a10a47054305896e385a17fc2ff060a15e469a43058b02350a17fc57d1aa10bf617e82ff0af234ca17fc5811a810bf62be8d4e85ef0bdc17e85791a610bf62c08d3e85ef15f46a642ed85da0bdc2bc8d2e85ef160469e42ed8afa352a157c2af05da33bc67d42ed8b063422168c30905a233bc67c42d18b06341a163c307058e33bc67b42c78b063412162c305058a33bc67a42c58b06340a160c2c105fe0a6460782f685830a2c61d42a385460bf417682d118190a8e1458c3884e70b1c2b982a3058a09cc1608584894715fc01f8a38885b37e42068df6869f128c51d842d1482))) (q (ReplayFast.packedGroup 6 0x1fc038807d07460d3c2ee892901c6249c48f8a4107ee24643cb4929834e0ca23f3ca3f12121f9a491c7e50fc6086248cc12103f9242626b84d314a11fce4f085c08f8b27cc2e047b98dde16fa26fc4df14891a9e6f783048d4314742e2437f948e251c1bf40e581ca01fc03883288cdb05bc216c05700590f36140827914a103961e680e5148a291c43089f3123a17a42f58929148214f437c89470b8d0f0652387e50552171a0d3c923148d039652289190f8a0e8c03e807100fe01e41e483c1079a0eb41d580e51bce36ec65b8d95118a231c63e81a712520f3448c8a450bd6247452341a79ad2291c43089f3123a17ac5e88e37174e098c32e86a1191219b4497852f0a5a149c73d89231ca2323c48681ff1212069c13c8c9b1772096c6208a51120219f4145880b199612943dc82af190e355464b86811962168c2f8868719ae33041688cd305fa0b1c6b082f71aee35746c68d731b42362434b8d9f0d3236d42168dc91bbe37bc18288450d4e1aa425b825f0fe612a42d883091c9238ec717892d1c5124be52285dd07e2248c0fe8a3f02422062496c93b13ba1712494c07100fa28ec21280e2924721844f089218dd21f5248eca4510c227cc2ea491980e201fc194482589460d1a19fc861148d07562b8805c81cb20941948a47148a21744f985fb0baa07542f58a3b12321ba42ee81fd067e183c22080010f422904212812101ca085a48cca4713e61564154860f067d039602a80e4922727a42eb491184ce29443ba84d308ed243e238847702561374362490d84fe07fa412c90d11de209451f490d948a2174471490b9476014c26a490984fa07fa482c42d0d45240e6aa8d5c92030e4c1cb8a5080b7016c51e48ff81d22f3a47dca3b01c629b426348f780d601bc0ff48f59472023c14e48f39bb623c64238deb085123ae63384f718d1239e63381cd18d1238651d80590969235603c807f03fd01d603a807b03fd233e00f80170155233651c833d1586152a465c7630e791f9e51f87e70fb617644048a40918f37441e68dd2918b007c00e8be517c6042407c8a390cd228ea45cc9e70bad1e266e4878906090e5e6bf83971b010e4e6c08d7f072628fa45bcd7f1566360245ac9230ceb23bc47140f381e619d451c48b3893a04d43d448a38dce17a43ab41658c16172437388a282c305840b282168edf0cac3b7431b863628fa083c775020e043429a48b18286086a457ccab19811ed651c8bbb0f691df618488450ef922b601b88a783720642298c22f0a61045e24581170925229643688710431228e43885e90b791f2616d830d0f9122860188346912715c413244ab89562942395ccb70e5632e21eac89307a9227e4228e2e913b2a8c1db489b89e2122a30fc4f10925187630f861d0431226605285d0912b0cdc522404f809e0382432c8651479224e4618a44912300e4400488f824207ea43cca3f05ce153a434c0591475054651c8039082a033a0a4c14902a22942432c04d0559216e04983b690b30ac403680dc90af35a46c58d550cad2156203839f0ee5185630a874a90a3291c28e8a4510de1702427c0c900ea032a2aac6610aa921260fd80b103fd1fd651f82e10bb103be07780f114a10176349898b0d89016e02e805b14811fa671b86a9096e097c71d8e49061216c425487f28f47126c171846c85eb1e8c17a8a408f6b098c16787e9179d1e0e19287828eef094c10e46a18ef21ed2165c2cb0eed10b621686a0885310b4214465d8ef219722bec78f0af90bde3c782f685fb1e3c17e46818f1e1a02160c77905810a663bc8298851709cc3bc828a852f1de414b42c58ef21e3c13982c48c971de4139864a8ae71de41398572860709cc3c7877906050bb613987790f1e0bb46cd458584e61de42c2457f8ef209cc2bf457b84e61de42bd8cce85f71de413982fa85d31de413982e8859f1de413982ce84c71de413982628adf1de4139856f195919ce00586728cdb002c33644b7859612da226c2cb08990c2616583088d4b1fd435246a38fea1a8a182c42d06090c1e2168df5060d211e3fa8e20908b1fd471148438c1218341544841827617b225dc4bb09ba25da41ec21b0a6a0b94238483b82d605bc10b4839843614d41718470906f04f4113417782ee05e410b472d89ca330a395c72d0e56087241ac86910d608621cccd7f07323602419ca39081620be01880c8905728fc0188722904b28e413f829c90470bd42fd481b947e0ddc01c834c90330c5418c8216902f025428983b0902b291c37b89f30b8d204e2f184ec902309fc138445b880e116a334cbe50cd22f8a368c6d104321e344a8480f8ae21d4c362480b84e61de462a82fa90130dcc1ba8a50900f1f74402c91b11c5200e19182f106d9200651c80cb14e2033a3d2c7a5148916262c4856d04c91ffe0478231040514a651c803d082a14a23feca3d027a06ba3fdc6ef04e91fe66a98d5c8db31b6463347f19b12362c2d68d530cad19ae12f85b109521fca005c7790cd61fe462987f70fe2002a3fcc2c100151fde0de8c408feb386c3928e1c8ef3301c0958c0885971de451e427384e6128c165442d885a28fa3f9cea5053d1fc614c82968fdf01b403580cc89fb13f427889768fdb05c40b989748fd713f4278897c8fd32f940798be28fc3185430c82188b77291c43787d4832b) (q (ReplayFast.packedGroup 6 0x334c163444d86121132509c10314a128462878a508c7b1424119863c8f671ecc4fc457f8afe15f2309c6130432161e2c7826486230c442c34a0f84fe09da506c2190b9b179c2e64a0b8b5a354a32cc6570cb1282651f840b068d1ee652389e10f71074e09581d2940f0aa42ac45e588821792502c0a10435280e09085ec9403274c2e049ff9afe1cd46c0468d8d1a248a331c5770cc6189a43cc56304311c5637b87148ac7088c2b14813904a188a3a4ca45124e1d2237ac40310f10ffe52288c110250cf637a89fe83a3074419e43f3883e0ffc1f947b39ad6290451f8d550b5a1eca4ffc5e912651e3620b88ef07e51b263c686c88fe335ac5208d5f1ae61fc2335c85d0cd527f62e585e493f714742e24247996e091c65c49b3924626c648f88e292d7094410e4135826a1412405c96b0b7d20163ed88b4899b201419e4047899a011a193ca41064e2b242fa46e78dce17922d8c84b043912a62d884a884e726c463e8ba704e51fa64d987e88d2f31f45d3880a859726cc165465993621962338c9b10d2d12fe4d884be85172e9c145464b974e31f43254573974e31f42b94303936231f45d38671060516165d385848aff2e9c63e857e8af72e9c63e857a85f72e9c63e82fa85d32e9c1744263974e098a273cc7d09cd15be63e8ba70add19ce63e8672801731f40058c8b1941097e4d9825e895326cc25449f99362367a4fbcc7d191127d663e8c8693e326c46d049e98a2e16fa335c7db0cd5279e52089270b1e14e2023c0470059201620b8346806700cc4b7412d825a17b2335c8ef0c222012176c6110e790b1663e89b1174e0b1432c89b505d911364d9844d0cd527964c586b512e9278e52388670dad272e3cc84f112e5090e1218a50939313741a246538ca60b1a4e3c121095d27163b186e50e35270e015806106ad270603e8063116126fe51f84db068926ee09484ae936b35a445b8d6a93673a3428e8e8e936336541cf8d968b4732c42d1424b947614d442c841f084e1dd2123c24b048e086a4d2c11f026d1cb66518caf0e591ed623b8a8508e51a8e29885ae859f2e9c35188a10f6a2ee416748a1881626923becddf0ef91f7644f8e3a8faf1f5c3ee82188a8f105445042038a8e080a4d7c6550af90a1e1438266840714c410d8093040526b6173846c9357218452249a98a5e1e1a4d3c42507e5269621283f6934729142768af50bf9229610c88a50c492676330886f08060fda4cdcba714762f3c33482e8932f14c41144995974e0b3c3da4957993232ac4ab49938e4635da3bec6a70ef90fd620383f4926f04a449b499186460904404498d824e07f2167c2cf04c619a45e8498982e209da166c2e3059a2a1423b440987fe10224c1c21b05ca0e923c7cd7f0aba36023bcc2c71982334a252cd7f094a360205ac0b5043515e64c185c680f30ecc03c83ba885304ec08c42738ce210a43bc878f04e615e46f642c78ce20b1a2bec6710af90b4633882d08cff19c433f42af8ce20aba162c67105890bb633882ec930f27cc37485c693072b742e2498193a21f4a45ac607116925e628b85c492e31c9c29a841892df014c016496984fa09da1b0ca4710ce0d824b3ca3b00b203724b2ca4710de171a4adc6050e8a1cf24acc127093a11d23cdccc30b4616ac3cd44af8a2607ea256c4ad095e086a4a5c4dd12961c9423748bd98ce1b74634479f948a1e7c45e84de90a735fc4298d8092af139466047498f4a1daa3a0c7410e92294a4aac0050439254e04780d292a308bc100494f840207f414a809b0c4502ce0598476919f0284467489b827a226a4a4c233045a294247dc0a111f5250e1178135044d250637886f3043124fe52084fb00b20d8a47aca3901d623d249cca470cc2171a38eca3d02e20e222a5ca390a962b0c38e467199c20a5466f4297852e315462e466f8cde19c410e4937812a0a3c0fd4935822204541dc4147828e05041dc461785de17e2309c6130c2e08620ddc1bb036e2942499c5cb0b7924c652285d115e217f2497c21b0a62024c494c07511aa23dc05d492592fa2b6c4b94919947e100c173805e90ef00ac03081a8881b103451f47158ec6181438a48478c0a1cf217ac2f51489010613280408cc321dc522463782be18da204c40914a109b613f826c8ba7049c236454b9472174c330854a8c6f0a4c31b4845877229dc1dd4041808228fa41bc7e30fca11023bfc9dd0f9919f64c5877e8cf319f433c8cb7197232bc54f8ca28f9f1f944ba47cd948e16fc56f85c48eef184c30b82a88d4b048431846a3979e2e9c1314307860e1a9217bc3070d450b1e16382f685830b0463a4297852e31da352c8450d491dbe4228e3085ff10a46eb8dec85fb0bf43c782ff1acd1d6e17e8d628e470bf46b044298852211a182cdf106090636251818c852b0a543ad8a388da3277436846ed82c61dba175c169128a14f417586248dd7132c3e746e38a5e09fc0b882768db30c741cd87cc8d9f144c37146af93e6147441b468b8996137435a85648c2b21cc36745cd8dda173436944ab90e21852252c84b0aba214c3bb44139c86391425284aa8013249400442678826099a0a2c113028a12322edc6eb0d161abc2ed469b8e4628fa2cbc6d918d1101632e8596875b172c2f4840487571a6c51c43a39476028407140e581ca29141d583ad00f2) (ReplayFast.packedGroup 6 0x39ec226463585e618d2468c627066a180c04d8417076504de0b58121026d14ce2ea853309d9232646488d114a52c3608987f495b72b6c10d42d785ae185a585c21b05c60e92584c49b05992c1e51c803901da032a163c56f058d2c16522891b09bd0ed644c84c686a30b841a840ab876a0ecc097821b002e01c4055438b845e08c41c5838d072a086a1bdc37b12912c0e02d853895f301dc57c4ae595ca086a580c0a30bb92bfe03c854e95fb2aac1b24ac3842e0e9c216c83b0859227651e815915850ed644e83b495f301fc44e8af89567197451e8c5518ba2aca3cdcc970e5a32c43cd4af980fe01dc1da4af5838628f2579c2e70779015651d821700aa216209ac21b0a6204d2578c06907dd184e29e861294670c3c51f48b798ce1eec0cb88588adf265432e8c5d145632642b788b714652bbe4c5897492cf28ec212896695d702942ea44b3994612ca574ca3b01460372547c5df0b79100652384010b7d2836522891f151d1eee6338c69147a1eec5064ae7814a193406e4ae5814e02bc0d74ae38dee171a570c1cb0d8d2b7e293852d14a103ee51d85350eea013407d82b095bb09fc138444d9c6e1132519c9950cba3174515858109ce28cc647857309ca194a237c0170032006c2ab431f863e11ba56dc53505e2125256cc127093a11c256bc065035126c654e892888df13d421c8a3f099613120d9c85d136102de0568471015e029c0d940b3816611ba056c0b7015a06ca56ac36702260d8a569c6af14892b4630d89c4959f291c2e286ae959b1d8c37b88469597028c10f4ac9888616fa4ccc519044d22e64cc88b8958f0dd404c424586e20ddc122436f85e20dc41b74ac585e21232561c1bb035d0e06298838112911ab63d788bd0439091612286ac8a670bd429947a78f4e06a2560c2f104352afe344827686c3291c3778360925314c4494821a957b1dd424848478e8e211a3e2ca470dee1f12086c531021a252230fc13d0c3d2aee11182a8898b05c429784c4941b070c10d41418282283255bc05106cd2836088848c8fe7291c37787f2925b24b4523497f930a25fa11bc23710110cae1958a0c956b02b405b81ae849301a410b42458492091410d4ab38f6e10de3fb8a2a81e303c421b4ab1826606ca494c08f12512ab60df85048b13162410c4aa98bce1742553c2950e8e0322551c13d043d22be64b88af058d1ede20287b713e92a8617a85d091f728ec07588fa953f04cc24e87a8953b08bc0938524953706fc0e2821a953328ec07583a2952f102c40c863285a3330416844b197ca2f8c07f84b095231c944b944b1918a12c4521431186220af211fc23f0a091c4e0958712832b28ec3b181949323363433845ab935e16ac4c8494b929625ca547c5eb0ba92a1e5208d6b0b5a28d253ac32514e90a7e1a7891c84bf097c14f4a838baa2b9c2764a4394862f92271c61b09c52a066ed830494ff1d6c6bb4a7d9bba0c12180cbe50a022f8a16cc2d90601065651d85eb124e065430943ff95ce0ffa49ec14d14a11b2649e86c894f7098c2c04a799b1a27da53bcdbb0cb529d620183f094e7028c2ee4a718112034a536c03d081603224adc9af0b05214e372895a8e57288c4fc88530cae1cac4d74a6b808e085a519cc8f192e17c451949f19b96377a4c8cc8f0ae613944d74715918217fa1c5c94907220e2a356c991047e202219ec0a101550936304833c848732dc65c824d048511363b78e3b08a63924356844c8bcb059c0a985e48d4b1d1c38a467f887a1a9217ec67f05f90abe15782fc8d0319fc34042f9855e1a0212fc25f05f10b6612f82d88ce327c43384a5993e236d24fbc9f11b650b0616089f6852f0a5c4fb42d199b20b424facc7313e9243e524890e90bf296452346638cc628e2402c86710091b2642f86c88a8f151c51f4869923629041a7891f10d20d9a31bc1530c6d1bb60a986ec85d7059c17546e78e4a1c2a36cc5c90dcd0636095818c8cab10ec36c457d8caa15f23becdc90ef929a64f38a0c809f28ec076804e92d3022431c45a597ca2f8c2d2810880670c640194907811a128245cc907117115ee0ac896882b7056c0ab8216896715ec2be403382b600ca258c4b30962086a533c7db12e5299610f806f044d255e6608652916f22dc4ab438b871614c2531cdbb1b892986129833694bf09f413a4a5d8c16183c10c4a5b89ce17c22a9c30f0aa5195632584e50ca929664ec85c4936723bc30389b294af0c8c1a649f99b1627e252aca4705521ee2165c89f0595293e39287b8916f22dc6604a4d88060fda525cbe501fe2f8a524c477150211c24d2c1571349290e5f18a138202284a45bc5ab194519be45b857c8b4b0014337423d9ad235ca11dccb719721cac11e823b0b4928de3b78e3a857b016c15e48b794361952311cd55147e29046b585ad0cb116c66bf8d8110a616c20e8c1d10c45215e4fc88b710ad28d66b98a2294671394660410b8216041a518c4dd0f6928be4a2844113fa0aa2516ccd705a112b672184ad1c8922c603288b0945731c44fa4a2992ee2be44b94a2786e21fd23bfca4712761dfa512c31b1411288e6c489f89443291c4f086f30b7d0e2e1c58948943f36bc6e2430b86e20c2a50ec4e71931252e4a589769437139c3204a199abe35ca50bcd8913f236ba3f8c7f113f128560028282858f)))) (q (q (ReplayFast.packedGroup 6 0x41451e813d166601b429a4907873a241a14ec29d147d16ae51d8425170d0cce191833301650ed6158834f076913fe21584fe896716ac2594b89947e0b9c2a34b87947601645744b85809a1322043c087013e0e742ee42c98a360b225c1c01f002e09fc298808f0b5d2a3651e84fb027a2dec02c8a8c8f2728f43c94b81807e00f43624b498bd6247c2e8473f8dca1cfc5a441cf839e14e25bfc1bd1479215e5438857144512be04a84ae86fb29041be836c96fb28ec19684ce93f325142b242b78022003419282b68caf288c4fc89b50cad0b6e20a82da96f728f402c84fb16b5226644c896696f3291c43a8b1093fb1bec4fe44ef811a13ba417ca39012a105413f882e885310a410b426d8a5e09b25bbc9f30882171a46ec2950e8609c2079cbe517c6231407984a48fe70c6c46e83f6836b291c43087f2815b13ec1918245024606d409980ad0a092dd654682ac941735ac52086830d0e282c39147f588061fd21dcc07f00ee0ee25b9c37d06f52dc64a285638552251c2b14b6f8cfe2062565c51d13e62b2a4d3c40b061e269a500c15904e927b64f68a0096db066462a8b6c8fa314bc3e84b43948210945a14b6d98ce0852369c6ff0da5254e07589528b9f1e6c51644458a2e173c22285c096d714742e34b69907609aa5b3c0a508692d7651d8b5d16060372593cb270ef52cf659e8dd096cb0bc424d849496c721bc5224b61827a233c4a1821f01b22ada342ca470dee1f52341c6830d0a26d46bb4b5f932a1602554c13d15512d7602c842501b92d6e51e813d05592d66058821a8ceb217433a421598ba28aa109c81908160fc20f5c21503d6084c5294b5784c626545e88607177526ae3f2863692f326ac4fd41ff812a25e40ff4b558a262a725a9c08b0bb90a8e35a8565147e137415145b5819604742da4b5184fe09c25a7c2cd0a612d3648d87a10ba12d2e6578cc2890711fc24182ac96931d7439e4b478e522b324b5c8bd12d526b64c5846885a728ec169853b014a26b215ac73f05692d1609e821f0a3a171a5a1ca4105e624fa554caa914792d063a382ec839f073c2fa42ed8d6a0bb2554c4fb05591e562d4879490e321c455447c9864a1f221e1cdd10786374a55bca41064613ec55b880295f30c8c178829089ff13fc16440bb91aa024c57c80ba967f016c3cc82ac8ca7192c272865295ef2bdc5234b3d9192374a228c45108ae07ea4a8c12712a12cee35a8846952b0aa44b24a15918a1ebc50a87ba8c5f132c31748a780960d323a5c947055210cc3a544178a2e16fa053ca3f082a00f4370407b815e029c03d434b8bb2105c1a544cd952a13321a5c34b0946026430144ab8b9212aa01dc03b114d2ce62f38932856b1d7c15a4b37827a1642096c11b02592cd63f2826494df0484420472b871e28fa216cd7314461cac6c04221806210b203dca3d035e29bc0d8406d80da01ec110496b8f5e25ac3dd4b33947a13e409e887691971bdc4654b318d6a09bc1354b2f84de1ad413a45b5909e16d434d426185120982452c2190f42229257bc93b15ed2a0e5418a448b7316e4001877a95ef277c2df409d810e02742ee4a498a4629223e2c5170f8913161548a4683230c5c2624125836a04940c845cf8a2e173a564c2e5078e0ec2401c803043520fe2b6858b04c90de652286af0ba10d2651f8539107e09941bc83488e57288c395884b1afd29de34786d50d99077614a828503b923c64788a771bb90ffe52285e3118227cc43083ff12391b263ec86c89493086c29a8a48952b128c19a4a6d8092085a3ffc27f0ffd07f628981fc939b25645528ad88583100c1dd42bb8582319c14b829918822a5463440df947200fc15d40c781be031a4d9cac9148d184e42e89b280ab015451d456f851a184a087c163021d0bee17d856e885b003c21642c785f60b1a45cca6d1471214e3b188528b7f291c2e78af70b7d218e4e68a46903f0c6c40f4635861a18d23acc75911710936431824c8b9b218c2e6477b8ef63742596c01b002e1eea595c021003a1eea0cac19504312ca651e81590ff926b63b1821e90f721ec3ab45938a2e164c55c89ac859738a41654ae38f3206a2547c36d00860d8a2e1c5c3151d0cf64a1846f067a155a182c3051bb637742d48da70cb511565718a46889711542258824964f094c2dc498193ae2602592c79912f52b2628e885115f6171a494cac9148d02d60d7802f01690dae520836b14de0db22ebc7590bad212617384ee825f02541d983b7109204bc4944b23852a1d1c1384055884a015224ac49515161242590c08d03f52c7e36e86c6963b01fc038822094930b945244af5845e06d42824155845e05523bdcdd3118e1dea2d2cbbb14722f3c51d84e70d2e319c63487af15ea169258dca3b0aaa08742f0853a96331d1c41286c48693128c1a447f587161fd216dc2e70d9d042e04885350f69041e16d83b2820b041c08581050a6901763a9805c90b728ec212805910b11a56203808b0765043e34a810e83fb024c0fe41cb84361c140e582a48793142c1e4885a95c306e457042c381ea0b0a16fc2f50919031e16f80c705a900be0d7802f05592c5e29a851e951b2a340d44b119622291a57eca4109f6016457e893e93cb24ec4f24b1580f222c41dd4b1390de2c463e28afb1029207e17a881f06c52c3e0528328889b) (q (ReplayFast.packedGroup 6 0x13944574b8d99562e2e272877896ff323c4fb4b7790ae28fa5bac95913052d8e46287ba8c5b13ec51e429d813618b414e4b059142220c58249ed89f627b22b9c57314712a4e13a8a9304e10dbe27d8059084a0dba30bc217064a185a502ca05132d16c62d88a3f0b5a29023c7c78f147d2d864c889b50ce12d5e51f821b0646289e2058a268a8f0b9c18c8546969f085c39381210ad12abe51e8053004a2d6a1d0cdd10ef60e844c6c22f131923d653c88f5136b26d46b9436585222abc1b2404f947610940274b4d809600a40d44b498a62265c052837881cf28ec0518059065a039a5a1c157042d2c4e51f837117152aee520801500261e5c5a14ab3846214d45a74a118a12284254ac4390f6927d629e892492630c3c51f4405880a27d462a8b5e83ef29142f5893083e707cc0fb80c88a4314845854a5996ea28f20a3c147126a1232513c0390d3527f63e582168ea31d4452949f794b613943bc49ed947a016405446cf880e1b3a4e2c2990ca631045dc828f140126b65af8c4104fa28024d3ca3b179e19a42c2471594561fdc13145e194361fdc32044f582b2297a1c2c79909ea25ea1c0ca450bc21c521bdc37b070a14c21bdc37b0701268e522833713451cb6401872c92632914493893089b329444a484d886170b8c185447588ea2a9423849959946139465582d084c7098c4fa8c5514f5254e32e8a1d16fe3102159c67305650abe34b88030cf21cb4157428b8c6e0a2a47acd8f13ed232e6c78a588ce3363c338475b9b1a2962341c75b0d0522e63ad8d788e471c8c34148a58e4635e215dc2bb1935228e15d8c9c80170aec0054297852e326a401c29719391a5e14b800a8be31a5c2f846418d2e190232ec697193110164ca84048ca7265432e426384c6101217dc2fb0ca50cce4018a40818f0354063432f865e0cca214cb77148d05860b084288f9300543e448a18fae2292299ca830a6521c65a48a4490db27b4523486b90da2d3242aca27147d0c4e49d89ac844321bc42a415786260882087c169021d04660ab8118897b0c6c25e45798af2291a36cc86b13f91936522891f10e118be3bb88ca8b9f02b46aa45a58a2e1eaa2b1ca3d15c21e4a2a4c87511450ace33c82b2857305c431742af945a0aba159c5cf055d04ee1ce83250e4e04ec2c840ad815a315415d40ad80161b640568c8f05662e3417c868119962d2c64e8a471566098c4ca8bd1179e2eec51e82b90ac61bbc59d864d13c215245b885bf1489158e16d8a4507ce11845b8867f0d162e2427342b99566098c5e88bcf132a2eec51e8c5504fe09dc54a857b02de310414c8c5d1456319c3d788bd0326139c15c8969014619842d242b98dde2cec3268549147a20ec00082b90ac61ee236ccc9b0cf20be43408ccb0f362d2c52386d90d4a2f441318ab285db1f7c17647b7806205bc372c31912dd1b665dd8995156518de131865c8b4b087c28e874889cf0c9416d42cf8736167a159c2cf05f2332c27382cf05f2332c52382b31479139e51d8a47191e1ad4372874311961ddc2738a4485671ad464786e50e8609fc1598a45191e1b940d384e705b61c944218661026e228c55d832485670acc522459f907609da2c0c93b0b3d0ace47a8c8f15ee105404a851305ce139c58382b30e4a14d448744e7991e27cc0d3893905b50b3e6478953059e1b945598263132a2f445dd876316750b3e3158a3d02de05ac167832505b50bb62c78636859f069c52240ad815a0a6414b800b11722d5c52082ed061e22e40568299052e28f462a82cf0f6e098c5e789a704d22dea167c953193a1a042d1872d1932139c52386ef061e098c4ca82cf17a22eec3308b9310a61b6458944e78b02139c5958b610d6a291c377830f10a627142d2877711412d8651d88fb084a2ada5abcc8f193619e4340879b0f6e098c4ca8bd11776291c3528b4b994613945a548a197262282589c94505192a560b5827685db22e40568299052e2e4445c80ad05320a5c17688b9015a0a6414b800b1626323c64d86790d021e6c3db8263132a2f445dd86a5148d0bb66518b8d09ca1a046618caf1936327464787b7148e1bbc4ca8bbb0e8a098c5e88a41147a0bb4326865113560c3c52386ef132a2eec1318bd116ae2d845b18a450a3a1d5c54a4b9194762f3c13187b712a63274340879b0e5a323c5684b1391721b9413f8a41148e2b4451e88fb148a2c4c2dd89f312ca145c392840b012a273427d8b650a892e2e1718098917302b414c8297148222e466582f912a61edc3158a41061e28f40b58b8b02d6098c5e78add07d625a45a18216815b290418780ad14792e36651800b09ca19ea4a9c00b193a19e2056cb8d0cba0a5c0058953015a2e3432e82971566002c6208c9d0cf21a04396857b148a0fac0d382da92a7323c64d86790d022acc3cd452989b60492056cb910d6a2e3432e8297001631044a98c9d0cf21a04396879b191e02b451d88530a512e562198814972724e44f98a4492a72e3455940ad881605645208285007a016421289a70a4e14b41fe895301592e466208a3d02b2297a5c7c32d01a52e365208263179e2a346204b8b859e0c9245cc00d0626088451e47898a2e218a0a2c861148905060a281410689046609c81188ae70a1445c44b38ae612ca165ce290d3a24143c482ca897b1e6425e8976970f) (ReplayFast.packedGroup 6 0x243c0f5827709f213a412a820509321a243014035948a2e6c0038763027a1c8438b8a470e8a28fc00588430a92251c29e86b5172e28ec4f981a70eca1d7420182e700b6158c1f8858d108a0c54213841f006a13bc41d403596b606c459f827709d212f405c898f11922a0c4db84630766252c04d87128017291452389f3034e100c57b82e70b7e1a2c20b89390b2607d41d94007948a291c5cd805b000e02bc230813d01fa291c522858f055216fc324864f0c7e1d7c3b38a3f08062bdc02d86b50aca09a44c281b1167e002c49283e7006902be0038a451736016c0578733027a2bdc07e8118815f1ad405780070e8a016c5228b9b148e04f451d8a3f08062bdc17387370a5e09a45ad81b1167e03ec1cf83e707ba2b9c1588757017e1c944a389450a7a1bac2ec814d017903ee09e8269167e291c29685270a5e1ad451f840315ee0b9c02d800b0e4a251c08f83e1097a216415880fb09ba1ed208fc52d0e8a1ad409e8a3b147e100c02d83f7083e02f426e84fd033a14f42198757014a087c2678519018a242208cca590f3228ec51f803309b6100c17382690a4e06c408c81b703720c94125800b0e4a1ed207ec4c1071102fe35a8a3f148e100c57b82e70b7e1a2c4b9813f0b2502f62748527147e100c1738919068e02fc09e80bd038e089c0c6847908e502fe1258adf0a0e11da005ca3f05ce291c2df868b082e25cc4f085930636002a057c007148a2e6c09e8a3f15ee0b9c02d87db07ca2164158852f04d2149c2968b5b167e03ec27e843f09ba1ed2005c5d9015e2c52003ca3f148a291c5cd840315ee0b9c02d80070016136c0bf8a3b0b1e11840ac8513055216dc2df89e106ae164c08f81810dc20d1418c824e801728fc5228a471736100c173805b0d6a002c3b3875f0c7e193c324858f08c2144c15485bf13b6278409e871d0aca2614153839b073a20ec59f8925063600d2005ca45147e291c5cd80070d6a28ec62a80fd188229ec6f3800b0c6e317438a88a30cf2355439686811946100c57b82e71cf61d1402d87370e3a154c7288d69029e08ac2e488750b7a029457384cf084e107c05f813d062a0c6440c883b0e4e087c1948631012e0d5c28c8479017a099a05fc3f1073620ec4e181cd19562654391899303b606b40d180bf0a55076e11d8da7036a1474551414f948e053c39282a90446076c09b832483b72e6c523814f0552162c11189470a7a251451f8a45080628ec00385531ad204f46f38af71cf60fc418a81db036a2b2c41d859a83b7016c38e8e51027a28ec62a80fd188229ec005863718ba1c5445186791aaa1cb43408ca3147e100c1738da7173232ac4ca8723132612fc0ed8a3f08060b9c277883a83b70d5c59f86eb0472076a127c325162905fe09e8a5909e21e64019873302b20d5c0dc817f0736093a0bfcaf709b6100c1f8855f062a25cc0b082770e4a021c0bf85350831093e1ce8160806b207429e8411049e07ac01a8324854f29142af83bb12e623244138410839b073450a426792121ed211dc4bf03b508e6032804b0689076e6208ca31b762914593823b059629e447a8d7f1b0203cc6ae872b1096255c4b5864b039b283c5dc414f80b6291451f8a471736001c35a8a3b0e3a04f42018af705ce1d142df868b082e27842c9812b027e24943cc8b3f0352025c0b78259015e0c9453a8267162a163440c82a7084e107c19881cd038e1f0a09fc12b0d6a1d1418d819d10421f641a383870ad6063415e81db0b32153409f4007948a291c5cd86110fb6246c43788e311d2001c3b3875f0956163c15485bf0b2a267c35a897e800f28ec3088a47148a2e6c48d886f0fb6238c47488f9027a19ac51f840315ee0b9c3a2805b0d6a1c745cb800700b61c7409e8a3f08060b9c1cd839d07d20f7c41d885905620d5c5ad8b3f1386053c06284f909fa10fc29a84dd08ee1764283850d1279001e39885630e4a1d5c0528ae7099e109c1f1841f000e128c412869b0a56135c03184fd04722d6c0d4851d0a32096406285151221158e5238b9b0fb61ad402d8a450c221c745cb874515ee28ec48d886f11c623a447c866b147e100c39887250552063c00383e315d204dc40c4007827a28fc20182e707f6109c20f85630a2e141c28a87ab08361db40038b928ac704f403c8aff121e137429a84fd0ac51cc61738a470b7e1a2c2c981f50681066e398819b0d7215245cac2a917292e6e520805b155209a45228a4700b628fc520865515520c3c41d822b056e16ac4378b9b06fe184a5cdc05b147e29042018aa902d61f2c192865510760b9c2774a9f953e2b6a4fac06716890e1e154838713e91c1e18a87069733285416d8bb8879737441e58dd285071ebc1414b8d9ae60c3c6b44b859aba1ca250aca1d142a1972195c58f065506b60d6819f0d8d296e50e8b8c8ca3287452d45838b06195a0d1c1a3170903f65e88651179d03ee51d853501fa03ea2cdc727042e166c09085ec8e5322e447a4035806a00b22b5c1ad0e5215aa5cbc99f130a25da5c9c50d14a10e3e6bf8d8101e6192c1c78b91909625aa231c50d08c52e160cf833481d728ec05080eb098d2d9e2988ad295e7006c00c8a3b065a2e1225cc725097213742b249758996137435a8974952b144c57949cf8a6a2a520a2c145139d225644a8b668cdf328c272866e915f))) (q (ReplayFast.packedGroup 6 0x1a7a2d8cdc91bc11686339867a8b331a5c33c45938ce619e225bce7b096d12a673d84a88177026c2de407591ee01d405d41cd82b207322c5c263142915ce5548a3c8adf182c43d437b96e60dea2a8c9ed147914fe5138a3e86df0c3c1b744cf801e1f22232c9df0b250b2e30682ca86570e6c3834213823617c20cdc86b1489055e21e8a6e82a300340ab411b880a1972053c079010e1e4203dc1510232054427d8a47148a01ec23281b510c2293c28e8b3680f705440538151148e1f2c52286ef00f6066c1738a3e80f7291c109832b0d4a1ad43028151093219542038a4502fe2aa402d846109f604f43778b65166e147408d82a9059628fc4af807b101e086c09580870c622d0a08dca470dde24c408d8a3e8657054427d8a47148a0cac23281b510c2293c28e8b368657162c51f417f907609a41ce877280f70c3c3e5849d00f6125428a8221133a09a41af82ac823719543e58417080e0b9c03d821b010e024403c8217076224e4038853e80f7127423a811b00f609a43c14151827a084c5238a45148205440bf886106fe1ee42e6853d128a0a342b784cf0656056436084fd005d133e52285cd16e22902195ca3f148a084c0bf85cd148e21841bf8a410f7225142b7803f02a20a1429e81b50a3a293c232813d08162cdc42787990a6a133c53441b18b6e086a0bfca3f02a205fc01b81b9080e04f417381590362010c4df417f947e084c520815109320b9c26d8407027a291c3778a450d6a1614085857310a60bb423082a90aa105465228499148e084c37786b50e8616642328861149e17340da851d13d627bc520837f0a7a1ee44a28b7106561ddc39e875f0ade00fc2d8819d147e173c6b486871aaa310414c8c5518ba2eec0bf872d16be2cb407d89931322006c00c8109194616a42298e7b1bce38a42d08e511b761a6448287e9113e1a9c6ef8dc90eb6288c6b98d5d05f62f3c076809502a116c651f840b0d6a29041738b370f3213f42f786eb131e1cd41a24599947e16842cc84070426291c520813d148a0b9c01c858b05da1184154868b05462894032804315c624922d0c43909e20af451f4599880e084c52386ef0d6a290409e8499148a16142cc885305da11841548551147d16662c58a3e8b0b1ad425c8a3f05ce151c0cd455185ce291c37784170aa21614345851d0a6a042c58e83b08b1720bc2b1447388e6124a2c2ca470dde16fc345863a8aa324e42c2419b8e4a1c9c20b839d0d2903ae27884390d6a1d0c09e8a3b148e1bbc52281b510c227843dc851d0706202c2d0819b12c2187c17a849d065a03ac29a800315e6013405280e1069e10443d3833681d72a64075834f1605084e1098a3b0b56195441d8b7a8643291c52288610b31084e520858b027a291c3778a450b6206d443087b90a3a084c421871b000e08ec19080a5043d084e51d8603148e29142d88861149e101c51f860901da15440a8825b04b20ea41098121108118265238a450b62218452781b5147e28ec3018a3b0f6e0b9c09b85b716cd180e1ce87c08b6f206430b45a58926169423a45b1947628fc3db85628b3712e42364599948a06d4527851d0a51162e52281a7147e28ec3db85628b0b0b9c20b868b00f20e922bfc4390ad713c415e45638cfe139a0e9c003161620e426e81d28a9b28ec076804d076914a627d8a9e899f0bd424744c185ca1eea145c28b145512ae0b68a2289330604522447990de26ca239c51d15421252232ca4713e606d21a8c37106a1118e4328ab50435115e2f485d0887f027c4cb4437887a269220cc727159503fe51d804d01fe13521f8c76500110eee1878a4c86431824376431d863a0c8405c40f381e60ba21d5c08b01a50e263208956870f14bc36d431190ce22d2165c6b311250af6265819080db01b41d5411f8afa076a05fc65318ba05fc2c2811f017d08de11b8322829f1ebc45e814e8573067451a42b5979e15fa158c75b136a232a153cbe50cee2f8a127c315049d099e0268356849f00f426d82dd1411092e22b846484771ad4421820484730c3c1b7821a846b1e5c5364205928e0aa429e889283b7357c6b98856839b0a1401e8528836f05b432c41ad8dde0ad20d1c8311ad1067e65c8235196d05d6010801f0f1d05b60b681750b6105f60bd817d0b61067600b80190f1d066e2e084390a3a045a0c7cd551709060652386ef15ed05fe21b8404829f25543dd40df833e037a0a6c51d0a3d029e51f803d082a0b9c0538aab137d037e0c7831101bd03be07783b4827f328c52d411f8cba1fdc50e4119947e0c3c1bb8a2681fb019445340fb943a265205fccab1715001e3978006817b03cc53c40b98b56085a057c4251ad1012e6d38a78806b0054009881914e9002e51188ca800f291400380af0e8a002c5cd8763034e28fc5238af705ce016c39b82690a9200d439282a9031e012c1cf83dd0f8a2164158890f138614d2025c26906ae1d1451f840305ce144c03c890f093a14d458a804b13922b8201aca45148e27cc51f840315ee0b9c2df868b12720d040fa859280172e6c0038a3f00161c9401a8317057102be523819a812f01e45244035948e001c5228745147e2e6c00588430a92251c29e86b5172e251410c818f04461c944f987650eba2bdc173805b0e4200d41cf839b073a0c9434287c5150620ec31880970b2a) (q (ReplayFast.packedGroup 6 0x290451d8abb0171022e09e840b02de05ac19285a7099e0d3c41d808316a6022c0528473020a150c29a42858a3a1efa13dc13d1476013c02c8677035109762308b7083871f842c78b34826704cc0e181ae84130e9c20242079ca20c220fcc13f0462053a0dbc923036d07ce43b80d283d71d843b48a52839f286c5b185e0839b2cac3c741b78fc216220c8c8ed0eaa244a096c3690e9e0d6c365410b92060ac2077cb61120503ae491867c818f0efc1e28a508167262c26e8afe80f706dc32d40658166019418f8a4080cb019452280c70b9a01ec48f861b016621741b08725036a28fc28e84cb062e102c44d82f50fb629544b689630b1e0d2206fc2b101a3241433940c781660e1c0598065063e03aa059c06500f629140598a3f018e00f426d840b0b9a217414281cd06fe184c2da83ed0db5031e06f806500f6291442e80b30b9a031c3f28a54818f1ad43a1807b0166186c03280c7148a046442e8a4f064213ec51f830f15a2102c48f81b30cea03444c2897704161b1c01f884f166e1a6c144827b0a36039e28c8808818f019403d80b3018e1bbc52340c7948a217452087db09c61ad45cb861b0e361d7c3b380c70675037e3778a4681a3186c38d875f0ece0cec063ca4713d606d2059c065016629140d381b50a3a04f453240b380ca02cc027832081670194522807b10ba28ec1b08a47128a0dfc30e8a4112361f6c33588e3147e103406380b3050a2c1a059c07b00ca29141b08a47128a21741bf861d148228fc063803d0cd61f6c48d88e3081a126439281f30165031e032807b148a217452087db06c2291c4a2837f0c3a246c47188ed11ca103451f8a3b0cd606d428e87250dde069c3a186b5172e1c6c20d81df018e14d407680391001031e520813d0926147c3cc82f5039e14e406f86cd0d1e225455140b389b61482058c4fd03510246103841a80db1c14558821a80cb291c03d86ef148a21bc032806d0e4a1b9c0e289650a3a04f43e58a3f0e4e087c20a82e7011601a41d9406d80ca13ec03d8a450162291c377886f15a204f43e5806d0a2e143428a885107061ea45c3840705e6117c2c88631169a00bc10b8259075501b6523807b0162019456884fb09322d9409e8a45123e21bc2038119147e0b9c187809116ae14d4239835d08e1019652386ef148a29042c2806500da132c51f406d89e2064451f4065948204f452386ef00f62914058891f10de101c30d84990d6a2b443ed871b035a238c3b38a3f00ca145c283851510a227ac22c813d0eda28fc173806d0072017c1a283ed07c60c541c8806304ba2afc41d86890116034a036c13d0eda29043ed85910f3213e427e898f0f02082412a88e9064e1a2417a806d162d019624c8a4500f6291c37780b10c361f6c35a81ad10de2e5c38d8767147e0b9c48f88e315a204f4203806509ba1a2c27e80b3093a11740488839007221dc0178259053a0344176874a80cb1264058807b15a2101c063803900be0d141f483150086019434a883b06ad031e1d2810b076201c403f8328812302441d8807100fe0ca2059c49509260bd428e885103d61382058ca3f016213c421c84cb032102c651d8a3f148e1bbc03d8a450d6a04f4058872512ca10640a8816f00a629043ed89cb16b502c651f82e7082a291c377807b148a21bc05888fb016613ec5b2801901cd02ce294853510a218ec26984d701dd02c609e86b5147e291c377807b148a21bc24c8a410fb619e405985170f56116451f8a3b0f6e180c28a813d05ce10540638a3f05ce05ac41d832510322b4c532805f05aa02c44b840c7818e03b434b40c7947e1edc301813d05ce105408580c70c6204b4532845f0436123c58683e91269031e51f8415064a085c22d832b163a031c09389708167290433c807b148e1ad43ed8b97148a246c09e8a3b093228fc20a86ef10de1d0c059867900f61f6c522891b027a1ad451d8499147e0b9c20a8a4710de05bc0b58603064a19ec41d88190b6e01e426e832b09fa0bd42a6851d0d0a2cda059c6030f6e02cc26d84dd0d1613f44fc8977128e21944d08b3f0c3a1c6c47184770c622cdc095845d0d9616740ef81f90b2a2142077c8fb09f628ec02c85290a6a147428c851b01de125222cc4dd08ce116427e85a488ef0b9c19282170b6e01e45728536816728ec51f82e708ee126c059832d082a1a5c08583a507660f7c54c4697809a017c1f180e08d0b03f43c9454d8a9a174410d853706bb0294058835c8cf728fc17384150c060c9440c8afe8cf301ec52386b50fb62e5c522891b0dde21bc4f983f108aa16ec4a289470c3a1c6c39f88e30e4207ac2ea41c58e4a2052073c0e7038919de47d8b651476016429485350436147428c8495038203be17a80ee8c9336ec2d8463f8d3a27c417b864888571aa431f4303896e0c0a210c5bd0cb60bdc53e82d8874f1fdc10a435981760ec456487c6838b28fc51d805909f60ddc01c881b01da01cc1a283a711c2071426b8139085610841ac8abc8517098c3fb828a8ce71e2c324465d8efa12a2327cd550e45192e3d087bc8b6316f46e289050b62192635486a70c7f12dc31bc7dd0607097c72483028c3f241435382d98d521f7425b8e4905b20c0e18484a884e70c0c6ee827285ff376c17f460d8ede1aaa304c76f1c7917c644f86aa8bdf372c6f045bd9b92) (ReplayFast.packedGroup 6 0xca2081c2a9085104065f28be3054e0404081878b0d4e0a72162c669058910063378658854f292c1538b26877f1824181c60d06050eae090881880f701ec593435b9c52369c71b835a874f100c1f583ed01650e661c9819d079a24ba1c3c39d09dd0d762de8da70686187c6d7878b14460674593435b9b7610820dbc69d05ee2a040db43439b7616f46e285ef0c3d0b26523886f130d019652389f300c90a7671b84130855019643085c080870194021815914bd06e60dc82668513291c4f984330af106de71b8e2908a60b62021c0430e4a0a2452381b7148a21842bc813d157213ec4f08979091a291c178811916cd0a2651f81b709f609ec09e840700862ae421d843d02a20c3c5a182e7064a021c34a8447089e143428388550bb208dc5ab427b884614b41644237901208dc55641b7836e28fa0fcc4bf016106de52385cf008610e4728845315720a744f0872512f204f40328d69148238dc6208299199629146dd81a70b522184567857906fe288413d853d043e29946aa8a3b179e2494052892704c61e64396848d18aa28b417a8a7b0c9e264c1c085ff094a07e44c88d5d0d3235cc511810b0f160a246f38343148e21841bf8a210a7a1b240db43439c520bdc35484b704be12a41848e490fba2a046e28daf0a0622140d986250fc10a2652389e10b7e218435383070d5212dc12f84a90612221472486250fba0d0c71441b7948e06dc144429d853a28fa1a1ca4700ca1bcc4d4867c864329fc077429d80ca0a72188cc5514f50a762b1816f0c550a2657786b7148e277c57786b1080109ee09e8a470f6e10620eec547147d070e1498564836f1bcc33e41a592762bba0c8c52f124904b652389f30101041653d8b5f17a20c445dd40818102291a021c065008618aa068c60b0ce9033e307867480ef36ec5228b2b0f5e0e642dc8076819b086c26980c6816335a46dd83a71489022e52289f3105a20a43de8898810714f44928799022e02d2040c86f0af101de53c80d0808705bc5228a47070e2784040804309f621840d3813d06fe28fc0b5817308160c3c08c8b370a3a146c4bc851910a22514379894100ee291c4f08a45034e05bc27d886102322cdc42886f312f2251428d851d147e0c3c5b2813d06fe05ac0b9808b04ae0fac067883b0172020c0db874904a62d5a045ca45148e21841bf89e1034e01940b784fb02322cdc42886f3124625e44a289410a32146c28e8a3f061e102c0b581730e7209c414488090d3600fc0458289148a246c27d817312ba20a40ee827b03b206dc3b5408b8976026416e81c3017101de14e891f036e01dc1f283eb0c6a20ec0418535066629841904077948e21841bf87e1036e247c27d813d147e019439c827111ba0a24404869b007e2cd402d81a9052229dc19b8822808702045208a3f081601943ed813d02e601dc02183ed16a101de5238387148a069c4308081148228fc205808b127605cc3ed813d00ee1e6425d80b104ae0fb41f283eb019a1f6c52381730f3212ec0d28a45034e218451f840b011625141bf89e10a3a214424386f31282159c41d8ae9100a06dc3f087490b1e094c59a803f0b6903365598226816301945a84077948a0e1c0408a47034e21845208a3f0816022c4a2817102e61f6c5cb891b027a278459b851d0a3621444a080b104ae149c1f2807708e6124419080a505ea230445d88bf019a25744d08191025a294c1a1868f06b60efa058c06516a1010e51f82e7007214fc29580fd008602c2045c7db027a291c4f0817302e227ec2b289cb09ba2cdc51f834505cd02065228387034e291c4308a3f01020c3c08c84fb166e146c1d582570a4e022a067c52708160bcc31a849507ba01da040ca3f00ca379c5228387034e16a46dd85cf1aaa05c47288ccb148235a4067845301022cb40ce868718aa291c49d8e291c6e310414c831f042a04fc50e872d1aba265445c8b611ae61a645118905021619ca040ca45070e069c52380cf027a251c4a28a4110c2278451f816f02d602045208a450209020604087df0a7a250411585c10f5620ec53285350a3e0bbc5b34105924e28ec1928603152d03364f38b5c80ef14d40828a9904ba03343f78077045102065228387034e0204032816b02de0c945228387034e291c067813d08a624ec7148e371ad2290451f840b1bce16a46dd85cf1aaa05c4728817318820a64665879916da066425d872d18ce3154516831f0c9e264c09f8d5d01de35cc34c89050d5212dc12f84a9061239243ee86a70f16042c51181750a2602544cb8b7500e22a52040cb370a3a291c1c38a4510c205ac0b78325147e0b9c0d3813d081a0204043835c881b04f4522886102de05ac41d85b706560bd42e880a5132d0efe363856d0ed5033e5208a3f081629141c381a7148e21844f0817302e204f41bf8a210af216fc4fd85650a7a1374492821f0f320e0c59b82f5007221dc1a282dd05d620ec4a08acb00ce28ec17680ce875701945a843218922124c17a832086bb02941ae43a79aba063c6b985bd0b620e464828daf0d52288c25b819d02da097c593865c870f05ac0b784e7147d0d8652289f308ad0d1651f8039068a010c56b435d8a6a11ca068c69901a10d264908a46864f12a412f43218a3a17ea18fcc4114f62d7c5e8825d17750c5e6338c6911ce1eec0e380c6853b))))) (q (q (q (ReplayFast.packedGroup 6 0xc341ee83d10366144c4e6832301ca104a0d9c055147e290451e806b084a0c341ee8635036613ec1c1834f057a394433f84531c520d9402b8051042e0c7409e833d96ca125424e8242863b28e451d8669179e2ee43298c8f052e3104202879b0d4a332c516835d14721a9466585eb148216b45dc8653052e10143cd850d05fa282c6b58a7f13222f3c33488610f4a07843568c5509661fc429f430d948201ac51f830d147a108c18e8a41147e28e4035842514760c3451e84fb0706108c20e834f00aa218435285eb04e2175413c8281058a1dd412285090a320f5218ec2370ca90c365208a3f147a19fc0d984fb06ca015c123c30f061906ce51e8a4109f60e0c03584251476108c51c8055147e218433f830f11de181c1d183d303660f7c1f287e50c6a2c8c109823786ee0dc409e8531132e089c28c82c50b5e09dc033883a842729041b2869b00ae128c10b84310456026c15485dd0b8a0294443853280d728f452084fb147e0af47288a3900aa0c3c5dc8653191e0a5c62084050f3616b42298d6b1c52143418e866900d60bd41788017048e08741098a3d087e14b42938a3f14820c3c33f805514720c7403582f1002e0bd410e849707fa091443086af09c208dc3de833d0c8e1914281888b11990cf651f8a41061e323c51e80550b5228e427d82bd1b760c7403582f1002e0bd410e8e511772194c14b8c41080a1e6c2d68d6b0d4a332c1598a2d0d0e12fc7148de70d3224142d684531aaa264c53c878b0d4e17c425b8e370c6d08de520830f002e13ec243833d027a0ccc29a8519046d084e5e7821306720b4453f82fd141626443d9853e892f290402b83be887f28e451e8055147e290418e806b05ea0bc4187801705420876430891f074604f45a44017802e006455b406b947228f402a8a3f063a290427d867f061e2a3c1b6836300ae01ac04f83be80d7290451f830f0542290451f830f00aa28e43c68a3d09f60db41b88a8f07060c744308607123e0e8c2a5813d04f614c44cb8b23044e0294331851903c20b1410e86a304a601ac55b43bf864a0eea04fc5270a5a09141b8867f07460fac31a813d042e265c1138243013e146424e8237824e08da19ccc41177228e433482130ef2255c66586410d4a328a18eca4109f60c3c51d885b08de0ccc4e68512861b195415b8216858b09e425d429180d6265a121c43f043501b6520867f09f628ec42d8059084a01b418e8ad48393125c26981c880ab28f452084fb00aa014451f837700fe0b9c2018387107608d633f823480ff2904179830d052101565238a3f05ce01542898a3d1472090c2018387058a024c1d8807f00e21a9419442c594820c3c173851309f614d4352813d058a1c9c02b8563024e156c236851b0a32120426b823706c90b16520830f05ce144c27d89cd1072086c2b1812100ae16da121cbb90ca6323c14b8a3f08be3104202879b05ce29042d68a3900aa19a42898da7147a114c6b58e29199619fc1598a2d0d0e12fc32a8403070e20ec10b80571b76090c463809300f20ec403e8071058a10e47288d5504d60fac1ee8de701d215b41df42c59b4e29042d68d6b0ca6323c14b845f1882101466582b30d0e12fc32a867f05ce100c1c382171b76015c41d879b145a13ec2298e29057a39446aa826b07d60f746f383bf06ba23fa121ca3d1482195433f8a3f05ce100c1c382171b76291402b8ac3061e369c2d68d6b1772194c647829708be31042028ccb05661a1c25f879b145a28e402a86690a2613ec2298e290a6a14dc7288d55132629e42b18021024e11b426b833906ce0a441a78425083a108c17a8bcf1336090c71b87b31b5e37142f786491bce0f9443787bd058915b65e7835c8ac7290457c821a8aaf21bc4f98a0c877f063c1df45378996273a02aca3f05ce28f45208a3b00b2144c33f836f15760c3c201842507fa0e1c02a8ac3067214da210ca411476016457e885915810b664b5866e858b16f417b8c8f05b210845408623118e0b122a6c83707810d766478c4104260d72255c8750bc90d76272877886870d0c255835c8a8f323c5118b7702ea0b163dd866e839b19640e682c4833f323c5e8819e808b011434d454384fa2802121cc8f04c6325c174821313ee1de44738242833f098c64b8cab033e1de21f7c3251529015602a839b00f10cbe21283ba81ef2904212830f04d6154c1f78af10cc220ec2e280d501ee145c197836a8a7f16a471b85079bce16b43ad869d120a1aa4283453788de14d42e98556891f223424745218dea28fa286c2970b3107f628981fd075e20f2245c48d1572122a1dfcd5d0f1635cc3538a23143e0efa283c4b704be36ec32e44f1890e086a277c2a70f150ebe2898ad9075e2632227c659089d1266201838686b70d6c2d481b688b310941504343856216f430f83430f2a1e2a1d1c45902ba126207cca3b01f20e8a25dc281101112661d6861288b327cc1d686130df21162162cbb9147228ec5e782c4877f1a744798905077d123e1738403112e204a243c01d003e233c5458a0488cf2ee44d38a3888bf144c384445d93222d842d687f888b31b64503444d9286113222bca2d031e067c3bc444f9b6218fa226c8cf0f1d10ae2d488f3089910565598328877f38ac1df41b79c5206da118c4410fa907f611881fc8827024c54a440d8716) (q (ReplayFast.packedGroup 6 0x86c511836f0479027e522886113e61f342148a830fb21e84441862480bf015c522886100ce28f433f80350a4e14b451d87d1002e28fc0428819042e000416e809f07a20f7420f856705ae0bd4067826f04ae159426e87b500be12743ba847d0a6a281407a8241058627cc0cb83b4819f09d413c87750f6a137448485650a121adc4e6842903a213c204fca3f147a19fc40c80f6810b28ec4834067806a149c2968a3b147a28e402b8017147e1f6c43383e507d60fb41ec8a451236033c06882a903221e640428a4512361f6c06780d10552219c03387cd02d21e845824085810a10ec04f813d14762ba405184a1009a0ca44cb838b03ca0b8c59784b90bb1027e393883b155e1b92042c7991476021409e87ed09ba027c51d8ae90146013420a409f90760b742b382d700be027a042cb5b00a604f43cc867f04ea2dec4328b3f090e14d42ce80e5101a29cc0428b48813f0bd45a4408585ae085a01aca3b147e28f41358035147a28ec135826f0fa219fc02b8a3f002e28e43ed8a451236033c06882a90aca13740428a3b083e109c135816f04e209e4140877505ce1ed44838726810b021440c8906810b28f451f867f04d605bc03ac32508060fea01ac16f006a241c41d4057947a28ec6aa8a3f1b4e144c17387d11ca206cc20181f11bce38dc33f8819010a01d4393816f00a6012404f805680eb28f451f8a3b0cfe07c40d98819010a114c71b8de70fa239445dc8653191e14346aa8ccb05f20a5c62084050f3628b43918da7097e0b9c2898bd11c522734109816f1076095c19285b70caa01d410d80b114960d72109ca3f0a26273451e8a3b0cfe07c40d98819010a149c2968e371bce100c3e88e5105ce369c6aa8bb9042608041d883b307ba0c940298049013e12d410d852102960f1426983cd04e9084e2298a3b0ca6323c2868ccb05f20a5c62084050f3628b439184bf05ce144c5e88e290ad211c426984b106ba02c432a823510b614d202bc4531772194c647850d19960be414b8c41080a1e6c5168723097e2f4451d8a3f147a38a462a8b5f00ae02c42a88238840307b413a41f1947e005c0d98a3b147a1f443ed867f103207c43928727124a05bc4b78799155d07c60d9867f10321f6c20182e70a2628ec4e681f102de09bc19285b700f202cc10d84fd009a03f409e81a883e3144c0d9867f1032100c173826b07d601e442481d10a6a039413a41d181fa099a0e7c65513f906fe522892710e6192a0d9c2e7093105ee28e821e80ab323c65184e500a903de201832507ed03960f681f108e9015e5dc8056813f21641ee8078810b09ac0b78a7480db1e64548406b85de124202bc35d118a323c5dc8c41080a325c4fb805702f6053a034c94913320f32033c86112360eb4067810280af323c5dc8c41080a325c51c835d050627da02ac1cf135d005e5238a3d002e290427d8055083a108c09e863d0af6149c44e4055948228fc00b812909b628f413e815900760c3c0338a3d147228fc00b827d02b2015402b4067827a055455b801f05221a8a02bc6a504e90156094815909b609f401d806c802f291451f8a4100aa28f4430806b0e4a0394034852d0a4e005c1228057069e019c09e8229159e089c28b8519058a254447b832280af28e451e8a4100aa28fc0728069002e015c293852d048a01ac21d867f15721c9418784fb092e0d8c17a84850902089c520824510c21a944f987cd09c2145c1ea82c5040216bc13a81271076021455b406790c217ac3e6891d1111015e1b8837710c213ec4778607123e0f9410e88e3103e015c04f401780d2149c2968a3900aa28fc5208a3d00d6039421c8e5110c213ec2298e29002e03dc1a78425083a019c4f9831c80cf04f403382f505e212045a4822703922522033c13d15721c944308a4109f60d9402b80510e4e06cc461830b0a62265c1218acf00ce145c4c641b3835602942ea851d091903de51c8a3d00aa28fc52080e500d213ec18780170cfe0d9c24b401790c22904187891f07460f9400b836b027a0bd41788b4880d328e402a8a3f148228f4035843b01ca1c94430830f00d203dc1d185eb0f9a0a841a7891d111103de27d823704f501a602a8a3f148228f4035843b01ca218418784fb01ee0bd41788485090206fc1a784230f7a0a6c10f8227169208cc0e482bd081206cc0348772837f03dc52082f105ea28e451e84fb00aa28fc18780e50cfe005c1b3821d00ae091a07bca3d148213ec02a8a3f061e01ac21d80e50cfe2ae41b280570e4e0adc52084fb06ca016c1b68a3910c223bc1e983df13562c8c09e82130a3a1232072ca3d00aa01ac55c8725147e2184520830f09f628ec4b3885b00b211bc212893f014a0ccc1fe82f5090a1204093837506e603942968527048a2b3c2828517037e2b7c1ea84ed0d5d039651f8a41061e28ec2378425147a13ec02a806b0876216c1998253127e120417a805907fa259c0528725147221843c684ff046e07144f987cd01ee13b42e889a311b62c8c44381d080d728f402a8a3f10c2290427d806b069e109420e84231476039417a82f106a61ef409e8b4903920c342938949161e0de2186ca3d14820394179805510c20bc4035842514760d3c17a87bd147e04f45a482bd09f60d4c18781b3056d0af641d823483670f4c5a6869a81cb29040358055147e) (ReplayFast.packedGroup 6 0x11e20182e70a2606cc57f83ab0ad100d651f845f147e00d418c8064806b017c21c80170e4a00d435a8ab9009228ec51f8a3d00ca05bc372804700ce1bf437f853d00da2aba033ca3d148a218451f8017006a1a2c2ac89e90d5e2d9c171846d03c609dc29685270fe9019602f8a3b0e4e241a02fca3d147628fc33f805f1032241a02fca39009200d451e8a3f0d6a1d1c51d805f00ca2514421806700e2088c0b780530552110c02385610e7a121c29a80a515ce1ed41948427083e134c26b894880e328e451e8a3b0092005c01a8a3f00be35546208a451b7616a43358e3700ce13946478bb9080a325c32982970f362654651856b1ca219fc2298e2900e2194c2868297080a1e6c3408723192e32ac6f38bd114760674525864112ae357445c8b610d32241435484b704be12a41848e490fba1a9c3c5810b144603dc0578d7280e3121c29a87b509ba144c51c8a3d147e00d451d805f090e14d43a386b500ca019c09e867f139a11c4502812b0d8a15c4154822b0b6d019e51f82e680cb017c51e8017147e00d409e8a3b0d16019451f82e680cb1ed424d849d140a246202fc049147228f400b8a3f006a29142b586b50e8e1bdc12683f100ca210c4a382a904761cf429e857100b61d745cb805f0c4d019601a86f7009229144f9855880bf29144f9886100ca21b44ec8a530a020da448a8aeb09a9012651e8a3b006a35545dc8653191e143414b8c41080a1e6c3408c9717a228fc00b8e291b4e144c17381b30806291403887250d16114c33f8439157210ec39386b510323944236883b00a601242ec812700be379c71b80671946265424384e5027a32ac391821b064612fc0a1838d01620ec44ab81ed03d2190413b822717ca2f8c2968527010901c651f840303660b9c2898a3d0cfe20640388a3f036628f451c8017147600d433f881900fa06cc51d867f1032100c173851300aa148457f83df00ae0c9203ecde70ad6394435a8513139a29141738da70e8e31046aa8e2917721a2c26e89451086251c71b807d128e210c35a8a4508061d1c37b89f30126088c0b780530dca0aa42198357094617a4363847b150602ec36e84f30761024e40c840314ea0c9430b826900f2074410d407d827a01f4111816f0dca012422182a90866128c2438a050b8611ec0e9895480fb194c647850d052e10143cd8681192e265439184bf194632ac272881908a60b9c5e88a3b042e0c9430b8635140a02c4525838880e3148457f8093064a0ec403e80711215021628c8a1280cf1bdc4f98939162a0d5a02fc4390e4a299c3cc8b5a80af014c42c4055836619fc40c86b50fb6144c4e6840305ce137427e813d00aa05bc12c86170d0a24ba02ac81908060b9c0e88b5b00a611da01aca3d09ea28ec51f8017147a015c01a852d0a4e017c392894500aa088c18c816f00920aa403383d107ba0214522886113e608c42f48a831111021624382750a6a09e4072851305ce0ebc5ba80cd0779019e51e805502de28fc18c8057009228ec029805f0e4a29142d48dbb00ce379c71b84530fa239445dc8653191e14346aa8ccb05f20a5c62084050f3628b43918e2910b2021451e8057002e28ec02a805301ba0294111805f128a291443089f304622a0c44440859946034202aca3d0cfe28ec01a808507ba027c6658bb90ca6323c14b8c41080a1e6c5168d55147610946b48993006a0f841ee834f00be1c9402b8a450b5221840338de71c6e114c51e87d11ca2143417c872317a228fc714856705ae0bd402a805f0e4a00d41ee8a3f0ace0bd41f083d1069e25144a38057148a218451e87d11472005c4f9836109be174415482930a7a15c45cb80a5117622fc46182d705ba28e428988891102222c54a89cd00ca024c10d871905aa03fc00484dd0c42175c3a84055994604f40cf8b491aba03bc0ce8a4b1ae60ba451180550216113a04fc217011a2c02042c067147a19fc51d8085064a02345804085947a19fc51f881901ed017e02b8a450b5221846dd80671bce28ec51e87d11ca200d4293852d002e2ee43298c8f0a1a355466582f9052e3104202879b145a1c8c5e88a3f1c52017c111831902de012413a8279013e0d3c212841f01ea35a465184871326067c0778d5d0d3235cc482829d0d4e1e2c08580850a8d027e51e805f02de28fc18c8057002e012451d8053044629142d48dbb00ce379c71b84530fa239445dc8653191e14346aa8ccb05f20a5c62084050f3628b43918e2910b20374052809f1946067c6ae88b916c21a6448286a9096e097c25483091c921f74353878b0216144c20183f707522634067408581e6288a02fc05f010a1c9a02fc057148a16a44308dbb00ce379c51d8a3d0fa2394401a85270a5a005c5dc8653191e14346aa8ccb05f20a5c62084050f3628b43918a3f1c52017c111831902de012413a827903220d3c212841f1ad2264c07a8ca3090e067c6ae80ef1ae61a64482829d075e1a9c3c78168832328f402f816f147e0c6402b8017009228ec0298223148a16a46dd80671bce38dc22987d11ca22ee43298c8f0a1a355466582f9052e3104202879b145a1c8c714885901ba029404f8ca301a105a6005878a81eb29143e684290fb21e84312888309bd03460cf8d5d11722d8434c89050d5212dc12f84a9061239243ee86a70f16042c1d780cf8f1e))) (q (ReplayFast.packedGroup 6 0x325c655813d1bce39442298d55165a06740498799124a0c6c48c4093805e05641348c4116be286c4ab8d5d11722d8434c861f0f161d6c511840302fe08f203ecbcf08ce1782032ca390afe1ad452280710aca26144c7868b0d4a1d1c1768861124e181433f881900fa000416e8443168a2cec05287670ebe0da454189eb08361f4c47e80650bed01f633f8a391032291403886a5027a0bb44308927042e20ec03387cb00fa2ae4049801f16ce2d242e387a10885024e51c8a4500e21a2c3a382ed10c2249c302851305ce100c247846d0bb224a4093855d0f421f642f9407d8d1604f45228ab30d5e08a42e380a508861e841bc407185da2184302894516e2110c59c4055800629142d48035002e36ec51c8a3d147e19fc038843b1772194c647850d1aaa332c17c857f100a379c72884530cd238a414b805519462d2c03e84e509ea28b464b8c410e4632ac71b87791aba22e45b08699120a1aa425b825f09520c2472487dd0d4e1e2c0858093120e085c0338487010a288c6b987cb1ad1024e2728ca3191e2ee451c8bcf133619044ad805e810b2914430817502da1e3c5b382530e9101f62028c410a8501c65dc8653191e14346aa8ccb05f2005c51c8035000628f451f857f100a379c72884530cd238a414b8a451b7616a402a8ca31696139427a8a2d18821c8c2028c9719561de46ae88b916c21a64482807d1c6e1aa425b825f09520c2472487dd0d4e1e2c0858907010e2f3c4cd807080fb28f451c8017147e00d4001857f00aa38a44028de71b7629142d48bb90ca6323c2868d5519960be414b8b4b145a1c8c2728ca309ea31042028c9719561de46ae88b916c21a64482813d10c2249c728867f08a638dc35484b704be12a41848e490fba1a9c3c5810b05ce01f4007832b0caa16dc17a8d6905722d2203ecccb1772194c6478297002e00d40018a3d147e28e42bf8055169628b42728ca309ea31042028c9719561de46aa8dbb148a16a44028de71c5238dc2298e510a1a0be43918d5d11722d8434c89050d5212dc12f84a9061239243ee86a70f162e14085867f103204f44308b691076019c10b852d0a4e10bc13a81fd04f2078c35782270452146405289011506288c281888b1ae610c46b484a30cd901c6320895b0a8d01565228861124e28e417686d9037e27cc2f58a2f0f3e11041498219150605142b2810f117e22ec4ec887f110e261419b855503d615dc31080090ea1008e26d82cc800728e451e8017147e00d400186a50d6a04f420181b305ce144c33f881900aa2ae421d8727097220ec2ec834708da008c09383570906299411388b103d20ec202aca3f036628f433f88190afe28e401a80030c0a2914201801705da01c41cd8017147228f451f8035148a000c2bf845f0d4a0bb42018605036619fc40c80711c6e31045dc8c5516be39446d38d550ca6323c2868297080a1e6c3408c97132a1c8c25f8ca3195613942298e29042e1f2c6b4899300aa0fac6f38085016101566478bb9147e117c6208405192e194c14b879b147228f400b803500061a944ca8d550afe06cc33f82170f9635a44c98513139a019c3bd8e3718aa2d7c7288da70a1a1a0439184bf194632ac09e84e51b76114c3348e29012628e451e8017147e00d422f80030d4a15fc0d9867f042e1f2c6b48513139a019c3bd8c551ca204f42728dbb1882369c3348d55191e2ee403e8339179e281402a8b08812701f46f3808592ae01dc50d407d8ca6323c2868297080a1e6c3408c97132a1c8c25f84e5194635745c28d730f1606dc6e28daf03b6288c0ba817d12d6281415a40718d6a0b9c289884915fe02cc04d868b13f2110c3a54003806a005c6dd8a3f036628e451e8d551772194c647850d052e117c62084050f361a0464b85131b4e114c7148ccb0cfe28b440c8723097e15fc72884e5027a000c6518cab0ef22e142de8071087620ec0338b690a5a149c03e83eb0742379c3c589050d4e17c425b825f09520c247248e370fb901f613a827903661c9c55c840305ce144c422884904020794236822708fe1464156814900461a6a038cda71aaa2ee43298c8f0a1a0a5c51f845f188210143cd8681199628b439184bf1b76139464b8a39147a005c01a8003194632ac3bc8b850b7a35742bf8e51036619fc40c84030a26114c71489cd00e2003c32a839b05ae029c6b487bb0f1e35cc5118daf1b8a17bc17b8e370d5212dc12f8c5509522d7c184866f1c92196404240718a2628fc4e68bb9191e117c62084051996369c6aa8c97147228f400b80350006328c655857f1ca206cc6dd84531c5220ec0338b6900fa0fac6f38e3700e102163ee865b14f9000e522840303660bb41738513037e27cc22080030e4a2ae421d8939085220ec424887504020a4c2cd4003837e0bb42208a450bd627cc0d9867f1032249c20182e70a262734042800f073617e408382d7014e211417a809b04361ef42fe84ab000610cc5b8810f09e5021628989cd037e0bb42208a450bd627cc20181b305ce20ec033807d0cc22a0c081860106b101f628989cd08060b9c03c8849040220e2038c653191e143414b8c41080a1e6c3408a2d0e4612fc3bd8699120a1aa425b825f09520c2472487dd0d4e1e2c22b40678cfe20ec40c8a6c80cb21341a5405f991e288c5bb817502fa0b62024c2510d59) (q (ReplayFast.packedGroup 6 0x10143cd8a2d0566139464b808b194632ac3bc8683097e01f451e8dbb18aa26b4040898b148e24ec7288e370aca09bc5978b3116f60a0413c852d1ad2063c03d80651bce35546ae8d7300be36bc0428dc501ca024c4798dd1118e0f2c18b80aa8177290455d80f4815724042004065947e291403e808101d602a45dc8a39147a31544d6808b199613946478c41080a325c6518cab0ef2194c14b879b145a369c523893b131615941378b7b031e0acc34184bf00f602ac6b486b10d6e10cc5988b2f1b7604f472884031c6e0fac3ed891b1aaa25f43f5820f1aba268459f88650ffa35cc24384ad00be36bc0428dc500ca14745698b6703ca051a032c5c513a2275c18080bb0c16075c47185d111d2203447584f71b0219bc32c80650cb60c1c068827305fe2f445938981026102ee48d893b1316159435886b708661c0407b87030f42047c0cd84d103b20afa055ca471276262c2b2826f16f635a4598852d165e1ac435b8433147a36ec09e8c8f1ca2369c6658e3701fe16fc5a2870b16d627bc4f58ad313ae028422681e5017628f4112813d08060fac3ed80ab0fd6219205dcde7021613a40348d5504aa0f0c6ae88eb0f1635cc2a3866f01ca36bc05d410b947a089409e840310ca2d6c05580530275022e03e80811316291c49d8a45147e022c52085650d6e1ac421987cd08521f644a68614815313d451e408b947a262c52389f31276100c187842509f601641b7899d0f9a03fc28b86f90df602a41878425133a28f44c5893b0a7a022c4be40a988de24fc55d83fd05ea0514293852d048a042c1fb839d107602a413a82ad10b60b1423e8489079e13820a2c26b08b2248c3f6410b947a248c43887ed0aa2108207bc98b038503ae040807d148e28fc4c58a4515ee1bc437989df127628f40758a3d061e10945bd87cb02d61fb449180f681d7290429e85650cfa2cbc43981e7159d02fe52389f30dd203fa040c7d1147901f651f807d02da290203ecda719962ee43298bcf147228ec334813910060204647879b145a0acc64b8a3d18aa119c0858683097e291c00b893b1b76291451f84031c6e0bb44c5807d147a14bc3c3407d9ca215943588433017e328c27284f500fa26bc6208d5f0e5201ec0a48a3d1476291c49d82ed131615943588433017e04f413789270fb6181c471897d0fd6083c47488f913422cfc017811f01d6179c29d8665130205120a4cde71aaa160c6d780851b8a0394479809302da231c6b481cc828b106c2e2411f924e00043d082eb169200341e38845073a0fac5b440bf948e06fc21440818102379c51d8a39148e291412e8ccb17722f3c33481390ca605143968a2d055e328c6d38e37147e28f462a80bf0d0612fc08f8a39147628f41768a47148a097423089df15ee262c37884330a7a2b3c3f681e70ff5047e71484530afe39440a481691882047c0b6ca3d036619fc0e7411f9b4e2ee45e78a39147619a409c86530e5a28b41578683097e328c51f8d69031e29fc3248077023d05267288e3709f63554058408194721f6c5228a3b124e291c437860711c623e412e808113de27ac47488eb1b4e332c5dc8653179e19a409c8145055e1cb45168d550e4612fc28e8ca31b7638dc51f8a3d18aa02fc6ae8b8500f6052471484530afe39444928799133e1f4c0b48c410afa160c6d780851b8a0bdc35484b704be12a41848e490fba2a0453e8dd11ba6231c32d88d31152129432c81a30a7505a651e8a4702b2136c594818503061fec23285be829328f409e87530d26262c3f587ed04ea087c3fe82ad014a061427b805b0d8618a429d4145947e100c51e857f147228ec5228a3f148e27cc17381bf0dd2118412e8293127216fc2b2834109ba07d42324139851628f2098c5770b65047e08f8dae815328f415680a90272086c40c8a6a824735a4190410f8d6e075203ecc55147a28e451d866900f9042e5bf81bd06b903fe52380ff0b8d041e523885308c21ae435d8b9481cb114c0724071826201c2080cdbb02022912053cdbb0b7a29145dc8a39014e187c27782fa80d30a0403440ff95f6170207ac90701e720ec5bd40e58d4e0c1c068ca370605020e0418b5b00a61062067ca47055204b2066cda71aba2e146b9807b07221922053c9931b4e35745c280a6816b28f427d802f016a14d456240bb8cb2024a057cccb058e13d462040a79ae60d0a04fc1590371027651d80a3013a0aac4c140938cbe23c2042ca630bdd01ee6dd85bc80e3048c57a4065950201ec53e40558aae291201ac393072e00d41e68950806b0e5c0ba8398802f000c52340138d6a263c2b2400d88220a142704003800629142d48dbb00aa005c51c8035147a28fc40286691aaa38a45dc8653191e143414b86a519462d2c62a84e5027a1a041048c97132a32ac391807100ca38dc009800d02ea021400e8242801b00344c988a51ad235744ab807d01460dbc4cb400d991e38a451e8017147e28e401a80030afe201402a8dbb148a16a435284e51772194c14b8b4b18aa082464b89951aaa1434340872300e2019433f800d1c6e004c345813d1bce394422989910d32241435484b704be12a41848e490fba1a9c3c5875b1446144c173845f08060c940468907152a26345e782430672050c6ae8b8d0bb101f65dc807c8027004c2bf868b19462ee43298c550412) (ReplayFast.packedGroup 6 0x1184493825d05da14f44fd82190f42189451e813d043e029444285fe81171954057808b147e02bc0018a45084a1954523886106fe28e4230861307760e7404940af99962ee43298003148a069c03e8c41080a0abc3968a2d147635543918a391336328c3348bcf12a632ac5c58d5d11721174523846110c20dfc3098de7147e01742298e290b5238dc6dd8699120a1aa451e857f015e39445b887b30a0d02be52389e1148a16fc6dd8a3908c221841bf86131bce069c22985a91c6e28fc09e857f1ca212dc12f84a9061239243ee86a70f160ac4543892705da14f44a087a10c4a221400640ab8c9e07e2054c99301de357434c842d01bd01f627a8a3c80cb23bc48d87db14ba238a02ec00314722914032805d1482291c43086d700fa1b244a0405d800601945228a4710c21b5c3798a3f061e28e45228a4710c21a4c4f0837f131601f4368849f0806291c05f893b13f628f409e84fb159e299405a81730926112c02e407d8ea6043a032c4f51479011e0b280ce800729145238a3f00fa0194001804700eb29041878a47084a267432a846f147a2dec3e580a9012604f427d805902d601d42bc80a3010e09ec0d483fd01d2149c3928529018a039a049c0f31479022e51e8b7b0b5620ea03dc8e90f01014e07c84cc808f011c6658a3d1772194c62a820901161cb451682af00ca28fc2bf8e51027a01f42298a47000638a46d38a451c6e024c6208b5f00f61c942bc8419015205bc029864f055a12fc3cc89250fb6379c6aa80ae80f7144c51f807d00ca28f40458a39148e000c52280ab04ba36ec6d38ccb1772194c62a8209055e1cb4516809d0c9e12fc0498c4116be328c5e8858b19562e2c0c7807b1ad229fc2bf8e5105ce114c7148e37016e28fc03e8065147a022c51c8a4700062914055825d1b76369c6658bb90ca6315410482af0e5a28b404e864f097e024c6208b5f19462f442c58cab1716063c6b484030fb602e40328ccb18aa2ee45af8a3917a2162c6558b8b1aaa35746b98a3f147a15fc728813d00fa0b9c22984031b4e2914596819d149601340598a230afa05cc6d78659010a37141ad83e5074e038427e8876817302e41cd839d07d620ec13540b9947e0b9c1d98079148e000c51f82e70a6a07d423840b79bce192403b89051b5e076c2be88c5054e292c1d2878b09ae02dc30f409f947a10dc0198325013e136c09e82e70806291c2bc84190a46025c28b8acf07722b2c0d840b78a5a0402059ca3d009a270c13380e107c603f2055c5131b4e332c5dc8653147a3154104808b055e1cb45168a4500fa01945238003008e15e4054864f097e024c6208b5f147e15fc72884531c5238dc0558a4700ca000c02385790a3a28f409e8a3f0afe0b9c03e84030fb624943cc8493022e02cc1cd839d07d620ec13540b3893a28f409e80790a6a118c5a687930fda2c544e440ab9bce02bc6aa40a9947a04f45238b7b0caa2b2c41d409389ea28f2023cda719962ee43298a3d18aa082404582af0e5a28b451f807d148a291c4378661065e193c25f8de700ca15fc7288453000638a471b80471aaa02ac6208b5f015d011e2898c55177228fc522807d00ca291c4378661065e21d44398293012631045af8de7000628e402382a904ba02a2023ca3f148a019451e8a470cc221d443982930afe159426e8046815f35a44c980b100ee04fa055c43b0e4a28f409e803302d2058423f8330812713d451e408b9472291c522807d00ca000c4f980930af2027462a8a3f0dd214543928097063e31040458de7177228f46d3825d17a2162c059839b073a20ec6aa8bb90ca628f462a82091006168c2cc8ccb145a0bf432784bf17a235a451f857f1ca2114c52380031c5238dc4c980ab016201dc05789cd04ea23140f788388167291c0328003148a27cc04985791472097403e809d18aa28fc37485150e4a025c18f834901160b9c201834100f235546d38bb90ca628f462a8209100628fc03e8065012e31045e88a390b16168c2cc8ccb145a0bf432784bf148e000c6f3857f1ca20b9c2298e291c6e02ac29a81f508e102ae5e88b2d149602bc05840a98ae202a204ec7cb147a2dec32a816b04ba02e204bca3d05ce100c26d809f006610dc19280968127291c522887501260aa43928a3f00fa022c330832f10e6379c032800318aa28e412e82930ae2027418f85130153369c5dc8653147a3154104880318822f4451c858b0b4616646658a2d05fa193c25f8a4700ca000c3a98a3f0afe394417384531c5201f42018e3700f2243c24d85350f76292c05780b11aa9027627a8a3c812728fc2018a4700ca000c1738a45147a15fc040408b948e019400186e9148a27cc51c886f025a05942dd8515128a040c51c886f128e251452e880711d2000c4ea89db0e4a1f6c51e813d147e15fc17384030ea6097414980930ae20814487805b093a02a426e83a701160c541f483e3013a2da2054ca3d09fa1b1c4bb81a9134213da049c4db08ca062c500404580061ba44f98a3f05ce100c187842509f6195402c8045065e216c4ce839d0a2a20ec48780b70946295a045c4dd0166153c1ef8858808b1274187842510b60c8c47080450a69020652386e913e615e42df893910e621d41a0829303ea159426e846480cb01f451e80bb1b4e332c5dc865301d6323c14b80a91882)))) (q (q (ReplayFast.packedGroup 6 0x2d7c329820910061664201805f147e100c52380030dde29142df805d05ce27cc1648939065e0d04520868b03ea119202fc72d00be000c5228a3f0d1601d202fc4651aaa24642ec868100be09a45bd405f948235a402f8a390006291c3778a450b7e28fc23285d9104a28f409e89e10e8a181459d8643099a234404d866112720ec45b586af163a050c5ac405f97a2162c4ca864f097e28e400180531aaa28f45dc865318aa08243968c4116be2f442c589951326328c52386ef148a16fc4f08da7008e114c7148e37147e15fc0348dbb1ca2379c066807705f62f8c09381f513820ec202ec00300a61ad451e8a47006628e43a286ef148a28ec2308b3b04d2001c09e805d0e4a09741548a41059615c42b984fb16ca257c363805102661b1410d812b010e17b40e7405d948e000c3778a450b7e27544ed8a3d082e28e451d813d00a62cec3b3875f000e181451f82e70d6a1d14201805d148e000c3778a450b7e278451f868b02da290202ec465104a04ac36686c504221e043e9891711a20b4c28e893880a7011c22f8a3e808f000c0c08a4480672ee43298a3d18aa0824401803317a201946208a3916be162c2d18a450006291c02f8a3f00a6379c201857f00ea154c0238ca3132a01e442180531bce29140018a3f147a15fc523805f00ea100c2a98065008e328c0198bd118822ee451c8c5516be162c32982091006168c4ca80790dde1ad438d8007040a21d43ab80a50cfe0174194816f03ce09da03ccbb90ca628f462a8209100600cc5e88065188228e45af858b0b46166417e864f1ad2394452280030302114c7148a4700be1bbc71b8a3f0b7e27846aa8da7132602ac25f807705f602f40534047947e100c522800305ce291c51c804710860202023ca470dde1c6c2a480070e3e08ec2ed80470a7a0b2a029ca39147a000c52386ef00ca2d040038a450c2221bc51f818105ce1d1402f86b50066100c2bf80750cd61f6c48d80690e4a081404e822b0b9215bc052807b09ba25743da8539093a0bd4455832b0a2a20ec0598b0b00f20fa41ef805280f728e45228003147a01940208a471236184443787db11c623a435a8b970dde2d0409e89771342087c42885950e1e077c15240699472291448d80030c22291c43787db11c623e4474866b147e15fc3778b410d6a1d142df868b00f611940ef812b0d9a20940d98b6e8083291c37786110082001c5a040658af628f2023ca470a920aa41444041948e21bc37789f3008e15241e082ca8067000c51c8a470dde00cc59d876700be190c3af8c55177231045af86b50c0a28f43298209148a041c39688030b3206042298e290e8a38dc51f857f080601d4728825d1aaa004c2df85650d0227844ea89851b4e27fc59e8dbb008221bc03240419bce154c6b48687097e1a6430f878b14f2264c07d8c690d7e1c4419a40339472000c522805f020e2a345208a3f080628f40198159086e0a1c192855f010628e40018a47148a041c5468a41147a28fc0198181086e0c941738403027a118430287450dde21bc3358069013e1cf439282a9000e025c02085170dc2214419888188107163420f8427147a036406d8aa306ae14640dd407b948e259453380910ac901a643786b90d760a3430982a90a2600041d989f5042d019635a87db0aca01ec271405f800601a451f8a4700ca28f45dc8a39147619a45e781390ca6017c39688030b32117c620811b132a0bf47148ca3148a11843778b3b000e19fc6aa872300fa21843dc8a550476088c1238a4080fb28fc51e857f1ca231546f384531c6e2ee46d3816d097e02c45208d6905f6264c03b406980ca28fc22f8a4700061bbc51c8a3b147a04f4522891f08c218145988b3b035a001c3b389ab055225942df851d13d61abc4ed870f05a6079c33387d313121e04234820b0549019652281810005017e51c80031476041c522405d94ea241c40c400380ba01f451e8d691482000c523801713ba2ee43298c8f0a1a0a5c52288610b52332c51c877f127624b43648ca3169627ec4f789eb09ca04f427a8a2d044a299462082fd0c9e1e3c3ac898b080a325c6558779024629fc02f852f0f0d017e728856504de1ac413a8c5500ca2d7c6f38d551aba35cc02f82b10d3a09ac6dd852d0f161a9c183842b1b8a36c432c866f11ce23ac12a806880fb28fc201807d00ba000c00b8a45148e21843bf898b13ba24ec4fd830f147a04f427d822505362b3c3e5827b14ca08cc17386550a2619fc12580b5042e05cc3f68b210aca095c1408ab7048e10743f3407d8a5e1e1c51e405d947a024c6658bb90ca6000c52281a700fa310420282af0e5a28b4045864f148228e46518a4710c20dfc02e84531c5227842d48e37147e15fc72880af17a236ec041816700ca379c6aa8c550151020e6dd8c411c5235540018a45148e21841bf8a410a7a28e44f081a7015e2f44728813d19962ee43298405055e1cb4516864f1946114c2d48e3718aa02a46f38065000225142bc89fb159e249453283310f3220ec04140a99ad2290451f8bb914722d7c2c58cab1716048c53f86991aba35cc48280a90d5212dc12f84a9061239243ee86a70f160ac41c78a22815f04f4523846104ba0bb429e89fb124a0864551879900020cc406b883b16b5024e0018a45034e022c5208a4710c20dfc4f08a391476) (q (ReplayFast.packedGroup 6 0xf9c4928089036618e43cc80b0816f28fc171811d0bb200c41c5879d0e4d02c651d8097924e1d241c0851d05bd024651d8ae907b625a2024c725013e262c043800304fe2cbc2b28a41148e069418d8b830f762c946348c67038e239c5958b2d00b2158c19984a7032e1074024405994821eec6348c67038e239c5958b2d05e204f42b18333091a065c20e851900932b7c13b402d812e2904043809f0006291c0248b83029e1eec13f8b2f165a22f46348c670daa071c09b8091013a24ec4a38535015e28fc1668059034213f4016853d09ce08ac2ef8337042e2a0c177814c80b3102c09e8b370922147428d85190226045402c89091476107c07840af89ba0b3451f409d8aca14d426e898b0f6a0b8c51f4097810e000c5c1808d0f75024643086610179023627d8b648107137404b8a3e80b30bd408a811109c22304203881680af021c04f8003148e2e0c3dd827f165e2cb44c5893b146615941c2805700b2145c04a89dd121a101c097839d0736167c296852707ba0c5c1bd83b102220daa02cca470b8a0bc41c14057948e218402b40498092290402c80491482000c043827f013a01242f58a41148e020c001827f117a31a463386d510c20cdc270891d05ea0d3c04684fb0122291c43089b901710246057881101220d8c1eb83e7010e19fc13f80b70112177410685ae813b02f404a839d0736271c5a18a3e80b328ec42d87bb009229042128059013a29041878a3e813b13ec56a4091832e09d2046ca4710c2217c2e289d30161015e04f8003080e0254523893b18d2319c0e388e7073e21d443982210cfa14b429387f3083a2b7c28583c9062e0eda024ca470106000c13f88bd18d2319c36a8049148e020c001808704fe22f46348c670daa2cac1a789270122025428989c70156015c134816f064a1d3202bc2770a5a149c02b809d08b5012604685eb017e021c05e85130cc20122046ca470106021c001827f117a31a463386d51656024406180bd073a0e6c1ee808c8187021c13f84af024202542898a470106015c1fa845b0a5a149c04e40bf90c21d2205ec0950a26116c36788d50981027646a831680af144c51d8661064a015c04e40ab810e09fc04a89c70a26101c6348c67038e239c40880ab0a5a149c0b788b7064a02d205dc003131624ec2c0856504de02aa024c09d03c2012205cc5eb148e22f419b886d13b22474058cc690162319a05bc797148e0a7c1fb40b585ca031c1de409190c20cdc51d878515060d3c04840b390de291a058c917125613da054c083015102be37b80830b8102ae13f8274815311042e040a7812a271a04fc6e30005027652287bb029e0ffc2f18a83012a101c564402d863200c40b7802c81371e840fb4097861e2c4a049c40f04c1024605285e30a22038a046c83b04ed022e523808508a9001e3cd8006810f010c001408593e62912041c9f3148902064478216803b008400e8a9b047d01fe10c87e10b0d01f62028771191e010e0218a3c80d3247c0344075947e134c56340698c0e19d202fce3708a601a2005c00b00be01dc03a407b91662b6a03cc651171501de3c580850b5201da028c051010a371418240539ad228640294075920a1a9c034c7dd0be201a403a832680a7355402940779b4e285a004c7670011017e6dd805e80eb392410340739abe22e2034ce51096d01964c885bc80bf19c42de405d93221a62029c657119501465118db0801b137c006404780a62902022c103148d010617085b6806714944a7402f849e28fa00bc2fd0c9d001e51682b30c9d001627483950391000e51e8005005e001c00b8041148e1604001402f94822aec07a4005800e010400b8003148e00142c08a40800b001c0208003148a005c51e813d148e279427d8a3f061e24ec2018045011a0e74043802f000a09a415b886f0fca1f8c22185c70dae11e40a38b66800b001c00b8a39148a000c51d8033008a021c0208a3f061e28f427d8a4713ca04f40178047073a023400887cb0626100c0d782ad167e00141df877306be096c228833c805f08ac4c586b5147a28fc51c801900360ddc028802f10ee2d34039826903961a3415b4045947a1f2c3938a3f099e19fc10b4005947628f4437891f000a0112029ca3d09f60ddc028802f00fe20ea023c007147a28fc09e84fb061e100c52c8051147a13ec594827d030e060c0c48351040501163a38a3b0c0a1ad44c5804516361a4436a82a4808b15dc58f4005827a00144cb8b67014a0782020ca3f0afe28f2019ca4716222de44398b46800f000c35a8a3d148e28e43778a3f00820c3c520803310861c6c0038205045619fc40c4033947e291400180330806291c02083e705ce1bbc2df8341063625d40fa8464808328fc51e804705ce000c0198a470dde28e43a280530d6a31545dc8c4116be38a4329820910061664522805d0806017c39288430e36001c0328a3d14722914001805d008e291c377805f10861c6c00387250d6a1d1408380410a9208140228a4080cb328c396813d00ea081412e815310ea17243ab8bd1014a162c10f8329132a147428c82fd036a11146aa80650c9e2f4451f852d0a4e134c521807d09a60f941f582c101c6030c0a58a5080cb2bfc2a784cd07ba03e202fca4700061bbc0198a450b7e27846d38a3d082e28e4029805d147e0b9c62a8bb91882) (ReplayFast.packedGroup 6 0x88c2628ace821f28fc02d82170d16088c26240c38006039c3718a3c8087010c05980c313d2027c0878a3e818703e4001827f147e12bc090812b02761ad43ed800304fe246c05988e30d7a04e409b804313c6030c21c84cb1616007c0984139827206cc273809505ce11ac4c58819163220ca061c0b301721f6c48d88e311da2394335813702761ad402186bd00062e5c06189a1152225dc098849b015d030e09586b504fe1d04529873d03be1d7c088806d147a06343658a3b04361edc0998727015d02e605c80c30b8104ee0018513010e24da021c0b3008604ec2e040438a2e010a09dc22f147a033a021c003008609fc4a8410f8fb602cc0018137150a27a4392810f0d6a14d410d82cd015e132c4bb8799147a04f42d241398fb6000c13f891b0166238c35e82db05ce025428983e9102e1ad40538031171220ac06984b915b2270209bc003025d04c6001827f0a2603e44d8812f823204c206cc00304fe036409b8031025d04de04a87db123602cc47186bd023d04c600180390262102c51e8137000600e40988a41081619ac09980ca826f025408f803900c604bc18c869a8267022406440cb8072019c065831500c61a6a098c27f000504be07b8095147e271c273403581f200d2037c06f147103fe07f8002815f262c05740bf817e2912040c0f9010101fe3eb807e825b02142ba405980b228e207ac08501e9029e07c80a6824725e4523411f84fe034a049c5270125047607c89c680ef01dc522411b95a6291a08bc0f90a81044607c8b82821f03e43ff410b8086000a083c40b012a0fba081c0f9191e0a5c15d89c518a50406131840517a22eec06dc2ed01b610a207fc06d092903f60bb826c81f731540438c8f057503e6021800281ef010c00140498092291a05fc0bf148d02a60548a4681eb15345234085810a291a004c009148d015602a8a4681e72d2452340f1837e291a006c00d148d03be5b38a4681d72dc452340e98c5e291a073c581148d03963698a4681c727e452340df959a291a06dca2f148d03664028a4681af247452340d585d6291a068c835148d033e3578a46819b210c52340c78706291a061c9eb148d02f64a28a468173274c52340b7937a291a058c6ff148d02ae4338a46813f24ec5234099928e291a04bc6fd148d023e289883c80df09fc04480c880db010c5c1853480d7110c523405981da224202bc0890d4501260b88173034900b651e8003005a021c5c1402d8cfe22f40558c6918ce1b545228337009208ac0168a4700ae027c001827f165a053c29a85df00b2219c3ed8a83086a147417a813d0a3e01b42464059948213ec3cb8059147d01260168a470156219c02b809f0006021c45e8c6918ce1b545968049055201ac1f483df07d62e0c38687bb029e05bc0c98199032e2b545228535013a025c037406b805a015c04f8a4700920aa40558867000622f46348c670daa2cb4522808f0f76053c33f853500d61f6c2b2809d1396137421d805b027a25a4058406b965a000c0478535147e09fc52084fb061e016202dca3f0816085c40c80310239012602d806b00ae027c01687cf0fca088c0af815d0092000c0478c690d7e2cb43dd8535010602bc520872700fe02242ee80a31475023e0438b8280b7027c01680570fca01ac4b9879918d21f3c35f80870446057c0ae8003165a0fa41ef83eb10221874132805b17061eec56a809d00fe01be574872680d7000c016808704fe319c596872500d60fac04780d5170614d4037408f917a02ac6348c670daa088c024809f148e19fc0358a45066e00b41f583e90e4a1f940af815d10ce015c001827f0dbe165c59682170112204430e808f010e126c351408f80de0bd404780871705023e3dd82f10226290440380af148a219c4bb84fd10d226842fd89eb067501be048827680d7021c0248a470cfe1c9401687e5044602ac02b800304fe22f46348c670daa2cb40378725005a1f9402b8003165a01ac39284dd12ba28fc20586350ace0c5416e8a4105ea0bbc52280990c662e442fa406b89fa02dc047806b0f7502de392802d0fca015c043800304fe2cb427e8b8300d61a8a037c217011217742d780a500de1eec29a80af09fa219c5228337092a0bd41788435148101ae09e853500d502ae02b8a47005a021c04f800304fe02544e380ab010e09fc11580bd07d60b3a055c0ab0552088c19280bc8157000c04380ab147e13740ee80a68157000c0438565147e29040a880a680af000c13f8b2e8093000c13f8b2f148a027c4c58a47127615945208a3f0092015a016c02d148902460c98199092100b6001808704fe00b40488a41147e0c3c55c84fb17060162053c27f014e139a048ca4700060244430866105b628fa048c02d0e4a027c001808704fe22f46348c670daa2cb45978b8309721eec0a78535147e102c21e813d016e319c0168087000609fc5978a471706053c3928a3f11ce31a40e384b9087a04f421d8b2d0a6a22f436a816f0332065c41d84e7011216bc11980ab04d2025c51d8ae901220fcc565842714a21e2404940ab810e027c001827f005a319c5978a4717061c942b28a3f11ce31a40e384b90f7610f421d883b011216bc119816f09ce0b8c4c786df117a1b542cb8b510a5a149c56f838b04aa026420d83e10e9202aa05bc70d0a5a149c05b831b1032))) (q (q (ReplayFast.packedGroup 6 0x26c403680ff00f6049c287813505ea0d4c1aa851d0a361364062864d01c10076714805e80330bcc21d8090802b03c406d40118006004400a80fc8013002405884c504460fe427d872516ca027c5228005027a00341878003081601d400f8019024e127400e822f1166273409a84950a32146c28781c105e62844404841d07fa0fdc0cb815704920ca200fc07509f61c945b2830f00062d5a00dc105148d004e04d8a44801300c4522833f0dae04f427d807500261c945b2801b00320022009c031027a13ec2ac851d09160bc40188a45067e27a400284fb0025006e29a821b024e1692009c00304fe04f4043840b1362011c01c887714e1002603a8005148213ec5b28003061e2d5a002c075000a14d407380090e4a00ea004c68b000a000c073808716aa077401140059b76000c0738031067e1ad4205801b0072001400980030072102c3928009147603b404a811e80271594345808b0026002400f843b012e15644f480670126033c044811f16660432009c0030072102c51d80ed009a1324051852b03ba0c545a740098012249c0018037027a001401c8dbb00620cfc35a840b003e026404b85650d16004c05c855913d2261428e8021108e033c10f80930ebe02941b48a530bfe095417a894909f2031a010c80100c60a8a00fc13d000600c419f86b50816007c05e87d90f421a2c4b980d50f320d1200fc031067e007c43c85cb0bce039200fc087191e000c073802118820a6414b8b4b194604f427280190036042401c819d0b3238a4006840b08a638dc6f38bbb1002016403e802b00c22f3c16881a905d213ec00f8d69002e355402e4037800600e4018833f0d6a102c045803700620cfc0458099017a000c11580890a7a2a9c0ca80e901da013405184c6806f00dc06f80e9052a032a01bc085006e0bd433f806710320b741cd85f88047139403a821b0a6a03dc647802118820a6414b8dbb00620cfc0018e290f1e1ad40068de700461c9439381c50aca2d2c0418d69007a241c5e78d551946098c3b88003147e02b434384e51c8638dc02e8311003d00f66518299191e0b443b8802d18aa0852011c0750a6a008a01dca3f0a2627340114037947603b402683b4804728fc03a821b0046023c09084950006102c0898115020e0c64415402f80620cfc14c8297169604043cd40238d6a01d451f8023005e2734289402f84360274057809909fa14f4047822b024220bc020402380061ad451f840b151213e401887470046137455284d70d16038c25e84fd013203343ef853d01a201ac49980a5005e145c23a812b17020d34206824d148900be054817b0b81008e51f8075059a086c4ac8512804300f403a80210a6a1c940aa821b004628fa010c12900060a3c01b802f000600dc00d8019007a0a3c03a8a3f09b6102c010822b01122e3c0758a3a805f28fc01784db081600ec099815a807b04a4001828f007a28fc35a856509ba056401d403d800601d451f803d025214d40388003147e102c35a856509ba01d4018853504361e8c1718517144a003c3cc8123027a0502010ca3f007a00bc094828f02b60494456853504360b3421e805a801b000c51f8077001a01bc51d80210e7600c405589e90c2201fc03a840b11be01644ba821b161610f421d805b026d01fe07b80030062003401080ab0e7627a454e40778062003439d89e280eb0444001405d94fe0172025ca451b76012a037c61b0019019633f8b4280bb1ec4005404b80ba01942d4804a808735a40298a1900ed00fe65188ae8063000c2038087147e0b9c40b81b3012a00fc5aa8819147e000c20380a7105600c44e0811e807f09fc08e40338fc600cc07a4021817a0264010403382c6054c09640218c3a003200fc957005a286a007c97714522a44518400d800609fc0078003001a290407b81191362144a007c0f7001a2904007862d00061c9400f80210036290451f830f08160b8c1b88333162601d434d841d084625d422384d7089200fc4a488d70065003e0068a41011a28f2006ca450fb6000c51f8043012e02c409786b501860034000800f002a0c5416e806b09ce20fc037807f007e282434580b7017e094c088821a80df030c050400d947a03dc02183f90fb6000c51f812f0a621ad4059891b00de03dc0218003147e04bc29880b10166003406c80eb01de03040ff400d801a0444001406f9476046c037813d065203cc50280a50f42094c2ea810b00d5030e3ed8003147e030c35a812f008602c4010801f05c614d429b813102721f6c0618043000628fc35a891b0166238c35e82e3025e007c29a8537026202c409d843d021e28f41c3866b001904ee3ed80c30086000c51f86b505c604bc00f85350a6e04c4058809d01d6003451e4139826e043c090843d011d04de51d8906826310ec1778495015e1e644bb40a1947603dc02183f90fb6000c51f812f0a621ad405880b3123601bc19480a50142086c1298a9d0ab6145c28e88630baa1314085c83f066d01be16d8b5507be2a6410d400d800628fc097853500860fe409e80b10216246c05981310fb6246c05988e30006010c09e80b1012e1af433f810f00de00fc35e80030166246c35a807f02be1e8405e88a101aa003443e83c7102d04c610d8531153a049c28285170262022413f86a2826304c421e8a0301220bd40794131842e) (ReplayFast.packedGroup 5 0x9fc00c87271aa601042a2400b803603e40078009000600745228a3b124e2f3c00080311b760254081859304fe00b46658e3704e218ac296800b0006006c3158a3d02e60034576801e801738a408889bb16aa271c229878f1882004c516801714fe00640058a3d18aa354c50c816f14f6041c33788c30bd6035a000c00100060044297826d02f2130c3c14013803a006c5228b4b0f3600bc042826300262f4200fc09f131625ea00ec0f9191d00260048d6880372904004ca3d00061b8c0048a3e8033000c00784531c6e09fc04a81170a2600d402e4009800613ec187808704fe054400d8003003209fc5228031067e021c08c8009136203bc3c44019800609fc09e808704ea0064001815104fe13ec18780870035006608881190a6a086c3518531024e0224282801900c9006e0018b1316ca111c3938449011207ea007cde70001003600180490c5500060068a3d1352000c00680f904fe025400786a3000228f4408840700060b9452080f9012a09fc2d7822d0a2614b41f583e50a4e0fb41de80b5022a13ac1be400f800600045208a45006209fc04a801f080e1eb4034804e8003000c522827f012a28f40188b2f0156007c48d8407027a000427d800f169a07ca007c003022200c407c809504fe1a8c29a82e505e22d94007848b0e4a20a428e8123111217ea000c003001a03e45aa81110f1e332c00080fb169628b42728c8f1946168417e802d18aa09fc04a89bb18820a6410a803f0d06007c018801b0cde01cc0258a451b7628f431580491c5235a4029804314320bdc00e80510cb23552000c003001a03e404a801f04fe16bc106803100022d443158025004e00a41ec80c900d22912000c00301f2025413f85af041a144c015800301f2025413f85af041a291401880ab003e00040108055123e222444080a90c32238a010c00304fe03e404a8021165e2d5400f8023080e000a011c023093604c2015c1ab010100a61f280dc8047000c51d827f01f21a8c5be832d0052034a010c003001a09fc549401f803e02cc522401f8fb6290400f84fb1479007e3ed8a3f00061f9400f84c5148a1f8c0228a41063603e413f802b0042102c00140218042008c0448b1316ca111c22481fa8047000c07c827f0d36008401c8056803f000c205801f00662904011802b80060dc41bb80f904fe04444d883230a2e171428e855a8047007c18d822b14820086001827f01f20444415869b0e4e00e45b289b100f6145c350401f80062904392801f0816000c0888a4116ca0c6c13f80f90d3600e44d8806d00f6145c54587ab03ae2364239401f800604445b280f904fe0ddc1ba83730646)) (q (ReplayFast.packedGroup 2 0x28f4000801b00061b8c0024001803a006c0188a45067e00040168ccb147a315427a89c5042a310403c803f14f62d7c5e880151775000600e800300360004081802d199629146dd800b0c562b742968a3d18aa27140b7816b042a001c3cd80090176291a004ca2d1c5203e4004800316aa04443018095080e) (ReplayFast.packedGroup 0 0xa45147e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840000010000000600000000000000400a00860000048a4000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840000010000000600000000000000400a00860000048a4000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840000010000000600000000000000400a00860000048a4000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 50, 53, 55, 59, 62, 85, 86, 91, 101, 103, 114, 173, 174, 204, 230, 235, 250] 0x4000840000010000000600000000000000400a00860000048a4000004000000 hsat ?_ (by rfl)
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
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
    exact (j13.mp hpred)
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
    exact (j14.mp hpred)

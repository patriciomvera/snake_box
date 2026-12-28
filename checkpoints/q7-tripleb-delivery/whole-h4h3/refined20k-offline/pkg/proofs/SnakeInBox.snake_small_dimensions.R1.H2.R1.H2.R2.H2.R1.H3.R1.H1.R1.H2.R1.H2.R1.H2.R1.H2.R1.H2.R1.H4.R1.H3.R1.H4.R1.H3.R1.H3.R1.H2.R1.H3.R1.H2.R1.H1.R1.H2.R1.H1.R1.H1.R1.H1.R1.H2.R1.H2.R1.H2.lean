import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2744d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023c470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14e29451883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3783f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1e234467851)) (.fork (leaf 0x10a16f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d639471863)) (.fork (leaf 0x16626c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1622bc568ab)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac5382f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2b452825) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d236464889)) (.fork (leaf 0x10a169) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be27c4781f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d459893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xe618c29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb0d5a2b2)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8a1)) (.fork (leaf 0xea1b432845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x6a054)) (.fork (leaf 0x1de2c4578ab) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a232463889)) (.fork (leaf 0xe21a432829) (leaf 0x121892))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6989b)) (.fork (leaf 0x14622c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc48831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e234466851)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2744c895) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1be35c678c7)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2744d81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xde19c2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023846c8a1)) (.fork (leaf 0x1a224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ba36c4e89b)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844e899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15626c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1da2c4568a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4d62234)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca19431825) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b43282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15629c51883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746689d)) (.fork (leaf 0x15a2744680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x20238440861)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4b81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043f861) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc54831) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233464851)) (.fork (leaf 0x1021c437831) (leaf 0x128820))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d2394718c5)) (.fork (leaf 0x1aa2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1722dc5a8b3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1a433827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61cc3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x18620c21803)) (.fork (leaf 0x1de2bc5582f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8dd)) (.fork (leaf 0x16224447889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61bc35863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13623445883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833)) (.fork (leaf 0x16a2cc51833) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ea354698c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ca31452865)) (.fork (leaf 0x10d197) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb2d5e2ba)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43b869) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2c45788f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232462889)) (.fork (leaf 0x1d21e434865) (leaf 0xced96242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xda19416825)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae35469893)) (.fork (leaf 0xee1cc31833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3a472865)) (.fork (leaf 0x16a2744a815) (leaf 0x13783e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1be36c6b8d3)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c23646b899)) (.fork (leaf 0x104a07) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722a453889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b435865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1cc32855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1da2c45682d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1722844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb6d66234)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219431825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac2682d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16629451883) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1e23a472869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646a899)) (.fork (leaf 0x2022043f87d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437869) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22c454889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1de3ac578ab)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12620c09803)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc4b837) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1922a444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea19422825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x79072)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21bc35867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15e27c4888f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc53897) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0xf21a432849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x14624c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1422741081d)) (.fork (leaf 0x1822c456891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3a472865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12789e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4748b1)) (.fork (leaf 0x15229c52889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a228448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x17a2d4568a5)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422744c821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1d439865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2c45688d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722644a889) (leaf 0x139842))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb5d64234)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1a432825) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5602c)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62cc51883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2b44680d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21e434867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1be2844f88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1f63746d85b)) (.fork (leaf 0x2022043c861) (leaf 0x130830))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c234466851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da394668c5)) (leaf 0x17e2f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc2d83b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846f8a1)) (.fork (leaf 0x14224446889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1ee35c5b897)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1762dc59893) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1da2b4558a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11a804)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c631c61883)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee35c69857)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c45782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0x15224444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239462865)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1da3ac728e3)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde13c1780f)) (.fork (leaf 0x1822c4578ad) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234467851)) (.fork (leaf 0x10416f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x13625c49883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b435865) (leaf 0x124818))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844e821) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc70881)) (.fork (leaf 0x1da2b45282d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb7d68236)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1a432863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x20238460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43582d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15629451883) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0x120890))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c54869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235464859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c43786d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d639c718c3)) (.fork (leaf 0x1a62cc49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1da3ac568ab)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3384f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2d452825) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10c169) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da394628a5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb155b2b4)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1d436865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x72064)) (.fork (leaf 0x1622bc5582f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be33c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1e23bc758af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e2444788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023c440871)) (.fork (leaf 0x17e2e45b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1d21c434865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1be2844f81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1a233448851)) (.fork (leaf 0xf61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1de39c678c7)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31847) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61ac2d83b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2bc53827) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x202384688a1)) (.fork (leaf 0x16228448889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1be36c4f89b)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea1942a845)) (.fork (leaf 0x16a2cc52895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235462855)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023f4768dd)) (.fork (leaf 0x17a2c45682d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1422644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb5563234)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xda1a432845) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0xee1cc33857) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615429843) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b42682d) (leaf 0x12581a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668ad)) (.fork (leaf 0x1662ac51883) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2744680d) (leaf 0x133836))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21c434867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239454869)) (.fork (leaf 0x17e2844f88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2022043f841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c234466891)) (.fork (leaf 0x1021c434831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ba354668c5)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1a224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17e2dc4f897)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844f89d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15623445883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc598a3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ea1b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13225c4a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb355f2bc)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ee39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43a869) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2fc588af) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21bc3384f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc59837) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0x1d21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63ac718ab)) (.fork (leaf 0x17e27c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f636c6989b)) (.fork (leaf 0x13224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x10e1b1) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1d239c728e3)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43a85d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622bc568a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1c234467891)) (.fork (leaf 0x10116f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1a625449883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227448821) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe16c2784b)) (.fork (leaf 0x17a2d452895) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1da2b45288d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b22844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11b806)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ca1b432863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfe1dc39857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x85)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b43284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x109147) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c629451883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043f879) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c437851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d22e454889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0x16a2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1f63ac5d8ab)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ca324628c3)) (.fork (leaf 0xde1a433847) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x10613d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422744d88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x14620c11803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x14224447889) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d61b435863) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x11e23445883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x138840))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb255d2b8)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1d432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c4b857)) (.fork (leaf 0x106a0b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc5388f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0xf21a432829) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18624c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c456891) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc29833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x102a03) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xda1341680d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2444688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea35462855)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1622b44682d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb6565234)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045e8b1)) (.fork (leaf 0xd219422825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1762744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x5a034)) (.fork (leaf 0x1622bc5588f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43282d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13e2444788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0xe21a432849) (leaf 0x121812))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14227c4781f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x12622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c457891) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e234466891)) (.fork (leaf 0xf61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3946a8c5)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce1a433827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744d88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x15222414809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224446889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x123896))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845)) (.fork (leaf 0x17a2d4598a5) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea35469855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1622b45288d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb4561234)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c634c61883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc2782f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134838))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d234464889)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e27c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b635469853)) (.fork (leaf 0xf61cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1de3ac738e3)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc56891) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e234467891)) (.fork (leaf 0x10616f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a452889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a625c49883) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0x124898))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844e821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d432855) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e470881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb8569236)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x84a1a5cae914cd0d26414887a853b0a7414b820a8683106c2118067088a0842192c2a706490cfe10f86930daa1a3a19ec21f0d1d0cee5b4820c86730de41ba8210866f0cd458f81d7038e1cba19ac1cb03ba1cba198c7c1065f22c44558212864f24c4193432d86360c741054329831a23fc193c93504250c96150820a8647044c08a8210863f0c5c18a820a831b23ec0c688fe861b0c34185820a85cb0b94175821086273e647d4425384a63802183c2531bfd0c161298dfc8607094c6fd42f984a637e211ac2351a2d0bd611a8d1485e708d468942f1846a3442174c2351a1d0b9e67f8d0885c733fc68342db99fe341216accff1a050b4667f8d00847f08fc67542cf847e33a2166c23f19cd0b2e11f8ce4858b08fc67142b98016336a15bc259190d0a5612c8c8485270964641429184b23202147c24918c9093e1278c54851b093c629425184a2311a131c2511889091661b8263048a30a2145c26318490a16584828480bb2c2402e428990962872140c3130415018e031820a84f708642e788dd0b8909b6709884d1c29094e6fa80011bed09363da87b70f721eec109824b9196233c590402b820a00ac085424785fe0dd4138836c8487317462f85d8847f337c10f8ce0847333b45ad8cee8303346468d8180846b342c1128d0c81db332c6648b55194103a60768cb48017002c6628cb501ea002c12a8259198a03a463b8c871932002c12c8249198a03a46638cad195e328464a8c8504da31d207acc8b16a63232074ccb518da2d1c637400b84f603a412c8c8904aa31ec1298c6b049e316c07a8239047e090c123823500163e9c7d28bea8017002c5fc4235846a301a123c24b1821090e1238c1e847f090c6174239847230fa07ac24d189903a612c82550492093c1288c9d193e322c6468c8718ee31e46368c6718aa311c07a8245047e309c6148c23182e03a460a40f5986e03d4618427b84b209541248cb1196632841328c99190e31e4136cc6518ba2d0462f42659942322c5a78c8c84c7098c60982151829098e11f8c1684b331f41108c7e84ab09241298c688493095412c8249048a08fc61c8c3b1866309c6148c23182e038c60a425984a2312212ac24f18ad094e1298251049a312a129c24f18b1094662080031885093e627821918a1093611c8249187908e612182391859090e12382431839091e1258247181d092e125824d1f4a3e8c5f4424d80162fda125c2351809092611c8245185508e612182391835090e12382431819091e12382491f463e845f3424980162fd2123c2351805091611c823f183108e612182391815090e12182451f423e7c5f2424580162fca121c235180108fe11c8c09047e090c7ce8f9b17c1090e0058bee847f08d45fe4239847208fc7cf8f9d17c508fe0058bf084732ffc11acb0917f5002e5828bec801300245cc800a846300245cb800a845f00245ca800a845300245c9800a844f00245c4800a800f00245b6800a800b00145988006844b00145978006844300145968006800700145958006800300045948002843f00045938002843300045928002842b0004591800284272c2c5838b1c84232c245828b1a841f2c1c5858b1884172c145848b168413002c5818008840f2be4005420195ee002a0fdcaf1001507d6577800a83e32b6400541eb956a002a0f4cab300150796558800a83c72abc00541cf9366002a0dec9b1001506ee4d7800a836326b400541a39356002a0d0c861000d067642f800683372174003419990b6001a0c6c859000d062e42b800682f72154003417190a6001a0b7c851000d05b6427800682d7207c00141699036000a0b3c81900050596409800a82c7204400541618d8e001a0afc6c5000d0576361800682b71b0400341578d7e001a0aac6bd000d054e343800282a31a0c001414f8bfa001a0a6c5fb000d052e2fc8006828717dc00341418bea001a09fc5f1000d04f62f78006827717b400341398bd6001a09bc5bf000504d62de8002826716dc00341318b6a001a097c5b3000d04b62d88006824716bc003411d8b5a001a081c5ab000d04062d4800681fb169c00340f98b4a001a079c571000503c62b7800281df15b400140e98ad2000a071c5670005038600385650009037e00385630009037600385610009035e003855f00090356003855d0009034e003855b000903460018559000103060018555000102a600185530001029600185510001028e001854f00010286004854d0015027e004854b0015027600485490015026e00485470015026600485450015025e2a08008812714fc00440918a360022046c4c90011022e2628008810f130c004408587be0022041c3dd001102061ed800880ff0a4c002407d851e001203dc28d000901de145800480eb0a24002407384aa0002038c253000101be127800080db0934000406b848e0022034c16f0009019e0b6800480cb05ac002406382760002030c0a30009010604d800480770264002403780d6001201ac069000900c60338004805b0194002402b80c60012014c0610009009e0168000804b00ac000402380520002010c0230001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc0e2a28e2c85e738bc71c42f185e20bcc1368e1c85e7151471542f19c5e38da16dc2db05e209b470d42f18a8a38a216dce2f1c690b5616a82db04da386216dc5451c4d0b567178e3284a7094c16a855d1bc90b562a38df285970c1c165855d1bc50b2e2a38df085230c14148855d1bc10a462a38dee851b0c0c146855d1bbd0a362a38dec85170a2c17980b119ea0b6a145c1811a41098e13182f105aa0b2c67942638302347a121c2910a4e090c14682630516152227fc7b50f721eec3db84ff1082084c2cb88a109d61412259c9470965156675a8eb709ba15622e4c001108e20822e2c2190b9217122f5c73b0e6517a63c88a1c8bcf2a04533451580021452276c0530b461cb2226cb1509f21132274cb15060213e45b484ec898b0854274449f888e127a261ca2b145a131426145c3844e24fc4da405780a6015c39643af84320eba2e0c1e7076506660cc819d10fd16fe1b58b7906d916f6310827a8b770dbc5a283688b7325945d9896a8b6f1e245d487868b6b2c542768b68814f088405345b389da2c52003c007102916c600088208b5f08a455c422f845e2b7a2d6c00510c514f6118853c8b5708842ff42578002095a2d4c22713690f8e11383e28b4f08943644577842a00ba266c2290999150e10f868e859b08c457a400980122bea149c2190b890946004854281eb087c34740b1859a02c466980ed1992332c66a866f196a32e465282511916032464640b18aee0a4c65a80f50aee02c41288ca7191e0a442938243051a098c2a4828b18422cd461140f59942329407a82508163322c0588c8c85570aac158820a817f031405f820a8b4b1f8c2eb863e8b1f35343a18d4e87e30fc41054573842a167c2b9458d8e761cd22c4c93f128a2c822a4c54918690a4e1498cbc89f713ec7b6458189f63daa2bbc293197d090e1218c608a4f149c63845718baa15b22b7ca6314ce119c43685728adb1ee43c2456b895a126c58f42ed9cc60bb47324569844217544a485fe8acf367c3de8da08acb1edc34c87888ac73ad449b8eb68ac300ac108455f8ea2076c1098005042115766ed823d1bb1156e73188b31cc915664a08b208a1f0cbc28782128aaf24cc4978b208aab099c222841e8aa709ac27c841a8aa312ac0bb84768a9f15fc43d454d8daa1b64107454b83de07b4105437788f607740d443738072069a173c6e70dd2083a15cc3ed08fe106a14ac2150ae50a3e37186dd041d09961b18ea084b329e444142558f122ee43c242498f6e1eaa11fc8dd11b6083a11cc109168a043a11ac37706e62c7a005c2390a9608d4173824f19f608fc14a828f0016092412a825919b6332466e8c8b04ca0ae46468ccb0c4a317a15ccc6518f20ae46458cc901ce31b215ccc8718ea321464d8cad01d23302147c28f192a0ae40768ca8852b0ae40768295195a330c0058cdc8a97060469242399a7234dc2a582391a51152e1278cf705c60bd4167c1811a45093e167854b0526330c1278295195d152e66c8293197a32d466b8ccb16ae3322149c24f195632a41328251848a3242127c245051e325a122c2930a96153412782510a9209122a6c24318c5152e2938c728a9330c42d18c328a8f379c0038de88a8b38840028e228a833bac1ea8ee88a7f3d245418f4a89f72c547b484fb1ecd14ee7c482311f150ade7c880091f250a561478c9b056e149c12a8c76851f0a5429d8243051d14ee2938c748a730f941a0452798da025463745239992332c33d86750425147672e8e711ce6398c7328e5716fe393a28dc57d10f5146610985178442084228ac2770556095a287c82f1105143627d84ec8a131ee43db832e89df000414f84ee8a0b22fc59044ff913a229c2cb84eb042622dc59044eb916a13aa277c25f04ad114e79784531e6113ae45d821289d3180c2bd857289cf29e453444e58266084c0aa815d0f05138e27087c306b513863e287c9065d137e17d82f70421137675a8eb7128d13563f8835485030c3c140407786ca01dc1b544d3937a26fc10744cf82aa1cba265c669042513261d58640898f11142238210816702cc05a820a880310041ff820a898b19dc33c8b20898728c45168a2b145e084c33884bf8ce62c8225ecf2f14663cc225cc9431292084a25ac9c714c505960b281bd164112ce4a189411292084c3a58b20893f051c1a7449d888e051c20f448d888e051c2104487846e05cc19d44838df206ac5ae81a488fb265c4d08b2088eb19f433f8b2088e328d451d8b2088cf27144e1820e86330c64188860712d1118e6a98d6888c317743d6445f9052240222cc84b1139052e1f383ca8283052c0a0863888af0d6c43e443b918a10ea22acf5704523d62226c3ed09d9112e75a837b1d6d10f67978f311482290c109443b8cda26d2219c213085320bc481440f900a2024084440b8da229a21f5ce871d390fa677a82271ded0f767b983dc87c308dc08443df908e059c511437586ea3df21eec3751ef50f6e5168a2b16410f2e27c84ec86a705ac1a943c18332067443c43bd82da05bc43c43b38f6e1ec21d7c6010b890e5e56887a6871f1cf439a438d9e5e112479843759eee08bc7bc43718c1a18ea1b0c6d114dd0d7e0a5815704250d763968bc10e5d0d6e45688af16410d5631d8baf0c7105360a6821286a7054c107434f883e2dcc210434d8342) (ReplayFast.packedGroup 6 0x16c23dfcd9f0f7e368240ac1b5035d13f627e853c88c33a547548ebe84c71e0c5da8784848b0cbc284846081db09140768262902707a459048119c86395a407cd4d039a353a406ceb507163ada404c2110d5200fc0d747fd91621c6a3fcca2502be1cd23fbcf131e451fd616782f482031cb408047eb9a9a1d446a7415d8e6a05743d847e7909a0dba3ebc7af02ba1cd23eac039035d1f4e45887188fa30f243e7c10d00ee0c8a09cc1390f611f262e18b2089733ad425c8eb6827304fc09c88fe8287240c0a188fa8f8b20a42d847c3906e1c023e0c2af0552082a3d4c22d04191e964508bd111451e86349820e8f3f086c0b9820c8f3b35343a48d4e8f37380c41b8e04888707f40d34441888611023ccc72d0203040439a47638d1a17fc3478ed50d2a0c143b147718f6a1dc23cac82f1106066c48147938426143c4178b9f110109663db87ae83f720d412c416382c607ec59044af895e09423c6c2150a951dce11b81048ee31eec590476f9d5a3b0a39bc13302061cda3b6c1030e591dae0458b1e8ed30cbc1098767907e229a3b2c5e30f4d1d8e3508f090eb61d8678b875f9e4e3cda3aec84b114d1d6e300854106ea160416783dd05e911062208b1e8eb3086c243475783ce1c145d685c08eab1ee410947438f7216aa394c2af0552152a390ca810da2299a365c6cb0d9e083a38fcd7f1b251c6e3898bd10e2d1c662c287148e2f16644514715950221f2389c59911411c462e782928e1b1a643c047098f72177c3d646e98b0621f43748131174a1902383c5cb052515e62bc82948e0b1edc3d7416182c21eba381ca79106a1c0643d812d110510ce19483270baa10ca37fc5830cd2190237dc327042620bc48046f389021542378c835158623ea24bc49708ed1bbe2c386ed8bae1fb431d46eb818e08dc08546e9826204b431e46db918222f459046d98cce174431f46d794e629b20f8c1f1164106be0d48b59035d19962ee86670cc91b562be82948da71b7c36d820e8d9b0f24057839a84ff095c28a827f11391b262e78ac3106a23ea363c5d30cce18fa362c4ab0d87084c1978841114d1b06284832f0d7f1a743c146bd8baa1e140a788fe8d7717743dc87b08d7320a42e446b593721ad235bca2f1462084a35ac82d0b910fc61f783f08d67097412b40b7807202dc0ba85768d6309f412b414b82962c52357c14703591ab613082568d5707140e4833887fb0ff41fd820a8d5307140e482108c4b031c1e4839a856b010c0e481aa8567185c149416b85660ad4105416982d605a450e45ff9d863b142258ea91d163a522fecf111e4917ee7888f2086073c1477083028bf33aec76645f79d223a922face691cfd09b61368e528be738fc72945479c7e39622a2c5470a8917c66d28db88bdf36946df44fb89f6363a2f6cd7b1b1d157e6bd8d9485d30ba46b4455d9a5a35120c0c1811a7d15266968d3e8a7f14ec2ff8ece8a7714dc2fe8ebc8a6f0be42fd8ea685f30be42fc8e9285f30b542fb8e8085ab0a342fa8e6a851b09b42ae8e5484db09b414682d505f2382a136c26d1c810a3629b828d0be6374229bc5270be236ea293c5190bde369a28cc4fb0bda364227dc4fb0a9235f227dc2e90a7e35aa21dc001108e229c432882085d30b441748d5485a306041688d4083030b140c08d2e805f003c006821500aa0a7401742fb844e10ea17bc2fb1172230c17b851887b31d240e9855e84631fbc1188a8d15822bd2143c3d9050d017e1ec805e83c314dc0f04245848a1892131c2451972098c29d8cd0858b091416285271975115622a84fa8c13115430446018c021822353cf2d1e791a967958f3c8d473cb479d46a19e563cea34dcf0b1e391a567858f1a8d1f3b64183468d9d663b22345ceb11d911a267598ec68d0f3ac476346859d0e3a7a341ce5f1ce91a067308e748cbf398473b465385e6392a129cdc504a519466e382528c9f36746d8464d9b3636c2325cd9d1b6519266b88d868c8f35cc6c4400b80163582321c00b1abd189665c82c4848b18941228c928c4b323c65342b79f020ada17acf7f056d0b8e7c08f84859f3dfc7c240b181623522145c0b11a8d002e058800b1a95093e1458d308163189416782f505c602c41278cf88c4b0a2c69a461d851634ca15bcf83056d0dd67ba837489f73d9427d46099ec613ea2c0cf610b0111567a384548c033d1422a45059e8614122a0cf410a090c1e7738306860b3b9418243e99dc60fa42a08eee87d30fa477d45ff9d7217f675185fb9d1e17e673e85f79cce17d6728855d84da38f2179ce1105e50bc670782f085b7383416d45459c120b52136c2f90aba1514703826d1c2d15162a28e248abb38bc71842539bae094a165cdd505950a466e982908a8f373c14642f98be60be42a38dcd0aba37722a3c5471bd517ce6db85f19b4617be6c685ed9af215266b3853f9aa20ba669e82d1830234aa162cccf04c5060629d818105d20b446788ccd058906060c08d1c8a7732dc293cc8f1945090e61182428627308412142b786260adc29d8f8e856f0adc7cb43138626149c29d8f8c8a4f0adc7ca445588aa3d5429f8f4e88ab11547ae45058a0a3d4c29f8f4c8a0b11547ad4307860e1504779430787d23bfa182c3050a823bc2182c3e91df90c0e18185411dd90c0e1f48ef885e70bcc181826d1c3d))) (q (q (ReplayFast.packedGroup 6 0x248a182ced70609032e0658a0c936312e43a7874b0ab1134e2698a2e87fb004c1fe48798152028c4e443f18556082c1f889b0815702ac43c48338fc620ca4f7c7e30fe605f410642b38b9e0aca35cc8db0d710f2e58a89c7079526a606889ee86170fec18544df9172137c46187428aff15fc4d4498588ba261217fc3ef05fe098428a48bf816a22fa2e3c5c70bb60a4a35ac8db0d69157630e855c950b08f4400833a94ef007400b833894eb0f6c2618a6b8fd218fa119c23d04661e9a532c10d16a2041a4e9c23713a52966540883a949720d453c887a949307bc58a4a478bae28ea522c583110128ee41a8ac3120928d676a8304946716843964a2f841e0a3c5054a1981f219021fec3fd04f1285e540858710f5284e11e8237051e167c3964a0d819a082a505c6970a851f2e2cd87ca941305ec109473f8e7e1cca166cac10599281e11e8798940708f41064a018d221edc3c449ff8a6214b44b549f593de083a4f9c3f307ea082a4f8c3cd073527be06080a5067d02f605e80c3041527b60858b3902191a3e347869485d30b441748463101e34ea087c10b1676043a4f5cebf13d3248c76883e893cf016c1f049e18c7e2e6c320481d8e7e20724edcccb024233224ebce6316fe39922fcc5f906050d5e1ab8ea093a7016c08346239346168445046218c461884233476793361d9a373c6e7138a298a4e8c9a312d9273e5418a6c8e0f178c38349b58c1a172c4da49cd82f205f410549c9851e298a4e0cd8b0ace364c6d448fd8ca6370434182cb07d60bc43438e470d1e396c34a8e710d423a143008e9906ea3ab447e8ec307ba3b542c083050ec315044908760937b3cdc2a046158c2a25922b2c7ed0ac926ee47088e3041d26d647185e305250c2e185825d052e09e239bc87d10761cdc10949b38d6e28924d8c27705fe1ab24d7c0c30aed0fe61fc86b0935b082c05985768d9f167c367857b052926ae1ea89a3005526a63678572934f367c3e38da083b3086c0d441d583aa076458f498588b608445208984933f3b0c79b8ed51e4e0c144cac9211e2d264e14185ba932304145a58106931f21342dd498d86d62dd41b447e790921f9a4c5c003070a08424c4c083163d261e4a18212930b000c1094983909216c24c0c99b08b125fe5408a6e92fb00a411c497b847a1eba4bcc037006206aa4bbc149035525d6084803b020925ce2ad8e6c92df220c380896e92e320d453c88830e0625be0cd8212929b044c044810a88f311e424b494b962a079a49fc2fd01720f1c444493b9a9a353c0e981db0421132e33384ca80cb069c03281a8822f045c08c8b1e927301fc1084937807a24a60be81a68e870894109462d8b0618b431387430425241e45787a490373d4440d47639ea23b7c4838e731d0a39b43b1475b9ea21d6a347cedf0d1d0c0e4838edf06050fa676f83e88c3b0c4c30e45458f36151216dc79b05b50bc63cd82f08ca71e6c329428b86260a2a127c313049d02c618980b085f3090c3cd831305f23a92146c3130f36090c146426d84860c4c3cd826c89f70c4c12184fa8a330c4c12185188a6f090c3cd83130a6d0b5612183130f360b5473f418184860c4c0c0452784860c4c2938db885d30c4c12182e885a30c4c12182d0858b0c4c12182c481db0c4c12180ec8c93002c32446478016191a300cf510c0111567a884548c133d4430445059ea214122a0cf510a811a6e483869a8d2b241c34a43059dbe0c12183cedf1db60c1a491c9071e0d24864838f08830f09f41b24035834e00d40d64185830a061c10547cb8c061b8c36a418f831e064410547c78f961f1c109491f84261adc4208a22923b0f440858109011e01541054919843605fc0d347c5908e1f12488c0af02150bde73182f71cc90e1e2d0889c86ff0dfc1c38b1e853f0a7c152820a8cdf332c3378cc8921f18444b2490b85da395c71d8e42921307ac512452f8a5e2c52321ca7914d9002e1898643001634ec407400b8516002a483cf01138e3c0a189cced19de0522121c2430b160c4a47ecf87056d186630c85e1052523ae05682370f3d239e056817d10f123662bf854f031621f2469c17f119f128c23b48c98b1e34a2460c7490e6922fe0be886a917b1754459c94911f1013602680330aed1abe58a850b02950ec61d883b9163d07160e286ae8103020c040836a914b0eec1cd4759815a1d6244cc8b10e2d208e411883d0b6105ee0bd8a249117083c34b828f041e134c07a4889874e0e6a05dc0bb01722592443c283078e0dba3b2c7990eca0a3a43fcae500110cfe1078467067d21e602a886b807215da434c19d11052196334812d0c81218e33485830dfe18f65d2863c90c319ac3368b2090bf231c539888290bb20dc42dc5d711f5215642a8ba50d7d2166252847690af2204441858b1506069a1d7c5e1075d1afe3db86be90ab1edc34e878686c32a041b04853909628a2428ca8310f9213e0f48a26908b1fa43f8835a907f168444e483b90fa062c43d48398b1615dc0be48338fe608340b941578f02055c3c2470d8fda1c3213cc27904ad20c601e8576904f04c4096863882f705ec50e4825843605fc106406980d20842410c73b0e691e4e19787928ec73a0c74d8ead0ec5207e19782131062220a40ec73b0425206e79486a70eb6206679b8f39071a3c7c7914817904a) (ReplayFast.packedGroup 6 0x1edc56088e911ca047410988b708e216b245bc7b90f6e1dc445b8212944f175c2db87830fd22b1c55e8ac30b6611f42118ad31472289a5b7c79714392d2e19e820e968f297448784669617048c3974add8b3e1b523b3cf1f1e462b7238dc71b0ece2d82559c58107b9248627884f5163d23f65638ac308351e6e2eb86ef174e069a02ec5a300b914ee6b28b4a87d32acc5b788fc86272dbc58542e99aca2d1c1744303956635945a383e885e72acc5a38d6505e5090e5598b471aca2484181879b04860c4c29d8ecc90372dbc40d476395662dbc3b1475b96de1d6a2facab30be91a16559868487d72acc1f542f995662d1c6b2892105f109b65a38d6504d913ee5a38d6509f514665a38d650a3114de5598d65168e248429b4181968e0602293cb471aca149a168cb4705a103b65a380ec88c7359423146499aca1922005cd65001635c46c4437596de0dd21eecb6f07b92ed65598e82976735946b74bb19aca35b25d7cab31d092e9e2c5863a974721045d186c2974b21040bd8a1f14a20b342384ba39742228a5cfc46714392e763f18ae70c261b843ff87dc9737160c2be821308ce05ea5ccc25516f52e5e58a84f10a0616ca5cac4f917270c24271c423084a16ca198c4e306620d6a5c8c04b0aed2e3e58788a2971b055c1944b89904e1c5a5c1c18d16c1200e401859b151d2e0633d86388eab1edc3aa402f807a00ba5bfc4d708352df65688a1c818b00f4062802e96f71e142db8ac715b12c2601e8b088ed705243c042d595ce184c3ee4091883e1dac20d8091083d0a366b28ab3168e0a342fa89d705a917be2f7829096f30df42b54b73808a2dca5bac9a312cd2dce0a283cf8922069a128c3cf04a1275e4eb8e4e96df3dbc5698f708c8f35946b7864696db22ac458832f0ba22dae5b0863e96cf04c44404b658a162b4c50e47a18af61e825b0c78106be1e125afc8d511fd19be417866e96bb00dc1084b2b9e663aa47918ebf16552d6e4ca8f2688172a042054b5795ce2d563708a62857309ac15c4b538be215125a8c26b09f2108a367c6110d9d2d3e42088a296930db45a4836e969b0ce4180834296972d1c49d89db05d128860b881a1144103de0a381aa81d32d1c074812719960b42073cb4701ee039c65a8cc905a10b161628b47991603246464aef9b02364c5774b45934622a25a1c9231cb519be2eb88f88b6323842d842c5858a03b43378cb4968315f44404b3f936e29a259dca2317aa289259cc6410c7e278402487f3034d23461cf88d08b7f02242df4929807224a23a1c38512861d0a59bc047008a220259ac59f1663184436a49a79ce214747318e651186390c45c89a7165f0a446d48dbc89bf398c26f8e64965b00dc01681068b7f0e2c2df4b2b93d23c4a594c149034d2a562b68a94964f051420d4b258b4601544514b238bae241258ec7490e5d0fa649083e906261e6c121853b1da50a46490829085e72484179454592421512165c92105951946490865084a72484129428d92420a32136c92104d90b5649082d4963713e41f384229633168c45149d18c0e27423a1c74304212c5e25188a0962709c412b4b11851e29ba587c7850f0218e407e835e961b0dac1b483d5109a229a585cf1f145e3c9c40d86a71e261d6c78784bd1e6d2c2606280530aed076e01f81db03b113de27b853c91fb24846c2864b1b2e094c57d88fc80830dbc020836487470e8c17e839a80b3016441c4b07914216643614b058b0e18ea581c69312ed2c0602d877295ff034406085a1151d26fe4df8a0a95fb158c7504afb9b5a159a57cc5090b6d2bde02d8238953f083454f897a95eb203425c8003098d1616197850f0b0a21f24e5ca831396271c20d473f8b321cfa579c7450e692bc60ae8bad0fad230e73188c31cc92bbe6d58d750bd92bb611e873495d7167c44e4ae3943a2f6c50f4adf88563c7a56ecf331e6a12f478785fa95b73cbc7988a4315612b6620d814895af035c06f86fa80cf019c211469b8b361a6a56aca7314dd1cee34c87b70e76169a564c58715022212562c82f127a240255fc6730b852aee33c85830c7119de338867708792ae656587bb0f5524866e587f31b9102c649080b1156e350a058c0b11ab52ade6a68d4f16ca34ea55ac21508cd2ace73d8e7911bd2ac679789851e612abe306827a955b0e6c1d683a1163d2aae4db8a7914dd186e0c180aa8c2f0254426892b07a20d920e5c6170c36083a0e3c1cb038e2c7a554c5cd05252a9e59087bb157a1e12552c3c900552a8e6ab858f154334a42ae8d571ab2203c69d8548953f2d9c1064a9d847e259254dc8df12c92a6640389a1152f2b340044a9582ae084a549cad30a16287224bc829047e16c211ac301046a0db223dc47b092d2a46000854b16292a3e147872c951b168434d4a899d7e3b042b18ea10bed2a1e40e86d10e71131605484c491a30ea458f469b900a1cb2327c5d30cce19022a6cf330a0913162a684c48c97193c3258d9f1b42365c5b58d8a8d2b27cc27c85b4840f1eec284847d114107c610381f08ac3398c4688e6485030a041e480770ac10c1e183869a85b70c1c34a429185220b6a145c28b1ab524860588d5c8d37248434d4a2f92423c6229fc3e91d763b4a179c3030f36090c189853e85e30bc43cd82f31c9928361788e4892470bc472343e987d2)) (q (ReplayFast.packedGroup 6 0x152c010821b1251008623d87790a121ee42eb85e90c72168c0108b250e361ccc4508977109a233c1ec45e98a121ed42eb847b106221f44408a7d14e620bc58782068aa32c5423284690bae2e6428487b508da11bc23584ed0a96095c42687171146229c3aa85a30b3e0f544d08997105e08ac5648551158e2b042d9847115a6287a2a8c7810aa2052410d86c48aa3175c5d387b90f0215444bb81f312ea04141ec80950e6a2abc23385e8956b1b8c59a48cf87aa0102362cb37034d13b62eb846d08d60854115847b0c76209445f823d09d911ee284858310721d544208b24877701dc1bf8210828302142358469172e07a458a8b9d0102252c232846d08de11ec46784a70a2a152c10a87a907a201540558831107205043f887e913de08f41dd860d08ce2f0435c8b1f151e089c448889710fa28745398614877708ac3968891113621f452a8966828311bc236857708d611a423288cf0bae2e640a0850915a614343c8887d1102295c41783ba8c2b2b34255cacb16410eee0808a94810b11ac2348b9703d22c545ce85d7010211942378499095212ac10b8085046e121c3ac8833043a2e6458f87b90f6e14241e183bb156a2544362861511412ad6232846908da11bc2358859162a08dc41983a109560f0c1dd860d08ce14243db87b9156a2c545688ad30a1a11340c688ff152a0e042c1898f171d2ad65cf817b173621343aa863904ae19ec2a5805307c118562c183f981fa18e21ddc5090c7618fc2c1812b0eaa0f844208b18810b12ac232846908de11ac2eb89a30c0e02145ba896914c22b845728a5d11b6237411f84ff067e0cf45cc81490fe620cc0da81ac83d32c540f6808108d211b406483bb015a02f412b83f9109a2ad42368b1503da02f41fc846904ae213405681f701921194237846b15a62b2c286844d0aa21fc43f48bd31146229c2cf847d14e618544a781e8956b287452e8a5114be259459a81e8931328e451f8b208f3705240d641e991ba11b41fc8001041e119c537815103d1185600085d708d2119430a818d0de2298452e8bb91472107c0a48783067a1e5c3aa8aaf0b26083a2a8c5d70f0205243cd43bb962a07b4234851501790e86308857d0c750cde1978b06810b2dd45308bc481032c541888b15173a11a4236846f08d62f3c0638551172e0204235846908de11b42328b9d162a079c5e780c70aa22e5c2eb84990952085c0428b97162a0cdc5cb8b1515a22b4c2da84f5163e0eec452808306de21345ea43379346175c30383c9155a218c19b87f3150a1aec12c86c2866f218c5cc86d90f6e1b0a042c625079208dc2438833043a2e6458f8509010a0f842d18053156a228a040c7a90c4a0f2419b846b08da11bc2328469162a18945cb85d715a62b34565844d0a1a0e843f987f10fda1fa45e9820d047a025c0408229011a11f459081ad0e262afc0a48be50d85020658a81e715a616d427a8acb159a2b444688b1f1312089c040884d1642025438b8a730f6217045f143a18bae2e640ab856d0a121e443cb8aaf17c2210442382130b322a3a19bc3370fe61fc43f4820d153e025c28487bb0f721edc583895908fa08a453988d1155a1ba428743378bae11a4232846d08de11ac5cc85090f6a1ee43db8ba50b061664389871712b2213431d8257104a086c1d583a1075a152c01c823d0e3206a404b8336974b1b0c10989571342265c5d24be98bae11a4232846d08de11ac3fe8be717321fcc3f689ef047a1d5c37d8221098e00cc0d4802d0aed2f9e3dc87b70df52f963db878297c71ee42874be1914e1c5c4a9818d04252f264d188050b42227435d88a1108e0cbc5478bbf8bc20eca55acbc90a9515465ce8b15179e031c234846508da11bc235855108f6129c3d483cd13e20b8416c82570a96031405589af10722e5c4c481410fe627bc54f823d0a121ee43db887d1102295c4178bbe93132c545688ad30b6a16ec27a89888283175c5cc8ba7028218e43db860d156a05ec10980fd025e19ec207872e97bf0a3c39947078c1a1c1a5edc69104252f5e0d0817114452e864518ba1114d2f562eb89a3113a229c2ce850917322f4446e8467143a2f4e5668acb10892f462eb83af13a2119c5728845159628725e7cb9d162a175c234846508da11bc23584a3092a128428080c70f52142c3578625079216d427a8b1f01062e3421c836e971b1ff446a8b150de2138c5638b8d08661fcc501ca030ead2f362d18a649797245c5af4bc9909a095a5e2c59d0da920b6416885a9787290410948b99172084a5e0cb15043a13d410685b3047a2b4c5b2823304b22a7c0bd8847027a0a3c5dfc10104251e3e2eb846908ca11b4237846b042a00f42bb85a304561cb4399823d104a27bc5cc863f0f721edc3c8878f025e09ec109846702f508ae53086dd1539085e10b822b04192ef646a899b12d12eee07a8bb78292107a3d4c2170f51289e09082109027073c4094a198d2203d2280cb1509e214042d9484f8bf2090c13fc44b1d1507a6236846904ae21342eb846508d609fc4d08997176e1fc43f48a270ee21ee43db8bb908e207a410988a301fa286213fc46d08d2095c42685d708d6259c13f88a714c22b845728103067a08fc071863b0c821fa40e788b70f062b1c55e85b316422b4c4274bb9909a288a5dbcb990f0218ec31f87b50f72) (ReplayFast.packedGroup 6 0x230c45c4c33851e0e1e423838698630c7c5d24c2f8002152a616ca3710c130ae3068a950eeb1dd431d4c2994862612613c2c50eb232821e7c21b079d25ce4b98bb4984b395c5ba4c239d6a3adc610c38107122c7a0efc22503bd2f8e727855b17c50f3e02283ce983f0b140558ca0983b0abc4734c1b851e298a49bc491126d30666e082ca8e870e2c3a141878a16082c18f8186982f355c5d84bdd94ce2f74531448383a6120a606cca11a52118c174879d0a450c5e18b8c0c982b02241c5836698270f646a74c118b9e18621fec31f07fa082a5bace6d176917162ed85c4901320241918b74981f183454e4c0d811e0d925e3ca79136e190c5e38a6898172e747984c098f6e169a4cfcea105ee13b47388687175e1a3c74c86a11d5a267a142c07706ca213414249cb94c6272c5334c07909a2872466c4630bd915867318e650ac223345904c059d6a3adc40687429807290c5124c01862617d413f89e897ff17cc26f85f485830b0471d4bfd9c8a395a3a1c9490e852fee147872c97d72fac1084bf9865e084c417885697ef17b45a94bf59cda2ed474a4bf38b2a1cba5f8c10117452fbe030836c97db35346a7893b17d7088423d4be98c0e1de25f2cea11b2e2bec6e082cb1246364c6d486811cb636f47388291175e390c3428be39cae1d8a4cfc99f0eb52f8611e846c979f3c4c75489ea979336f4148493986de010449c4bc184ee0d925ddca8314d12ee60958b1e974b09dc12b4643936e190a5d1c7f914111d7e35089950ebe1d6a43fcacd10fd2e7622d845d04212e464db84e6971f21341b24469865e11a25c6c58310f92a262fe8f3284ff3a5c7548a8904fe3afa5bac08913d92db62338a248f37270c3e2469d8f0a1e0c3f9879a89c320d453c869c866313841984b4b9486287a5a3c6990b6d0eae18883ab01720e6a58cc06506452c5e5608abd16410bb6136828d0bea0bb471d49f78df62ea421941398f7204e234ec69d13ed2c3e2f985f495eb20a44c14ac986220eac312416d82e205b44814aa3829216da4dfc93511fd20f66cf87bd1b411c3642189be8d7b04bc31c45638fda1c3435e82128487090c29b8ea10ac617e236dce630db6399240bc83d102d2a6e18883ab0d991dae211841f158e1daa4dfca41143d262e0c588f8920b20d447c471188ce025438848cf95ce1ffc3ee48b386222a6a446c11704711fd634f87808f1f171c26941819a7606023bcc9a312d11dd608e863e8edb1db4389474988f61cca38dc6dd137d1ac658a86b10a9515464258b7c830306042a846f18b3e0a52362c59f151d18a62eb86f08bd3203410885819d6a0e1475b455188c62324174453988fa25b2276ceb51d6e20344c584b889b717341d744a38ba622ca23dc7490ea2084a237c847051d0a26568828888db11b432080f902461cc2236c0fd025e1cc2234c87d0b06143a232c5d706aa160c0ab8b6b16da20bc5d0817112090f7604588d086ff1fa4590433f8bae218c42288ab16d508ae4f086410b16069a0cfc033009626ba042cba3042502060198b9080432e74234846508da11bc2358b150102008446f81ed09ae175c042831506020c7c3788215083605240cf81ed0179067e1bf89ef047a067c115860d168e0cfa115c21508da25a44b2878f0456295439680571072223443e437f829208542eb846908ca2e64276860d168e0cfe35c828f1695067e2438053033e15da18cc6bb0425081e07e8732810b2e746da8b151aea19240f385671b16193412985d70042135c26d81ed11be02047658f5f08d21194237846b094612941c68e4f1a76156c0428301063e04dc74586f1196a3c3c20d84230f5203b40a48adf089211145f4861d1d4202c46a18bb31546360c5d88d971afe36b44e08dc11b7a0b2c14882f1141a1a0c72d83eb1ce22ebc74c8ead0d1a1a3c35082070fda34a418c86310c52328466582e90bda17c42a28e451cae39b45da8e950bfe3aa451a89951e4e3cdc30483750fea0f742c085051e663c8c78989e91d7e3b0440685f7127607a218cc7e90fda1fc43f985d708ca11bc4b489651342265c52a8319157a211423e85af0ea606a42c5803d10f90c663c1818d0a121dc40a08754840f3a8423284690846109c2248adf0836052478784a30ab6393c1c684a1092a11b4237846b17321e0457c87b50f6e2b0457a8ec3146a26547938f370c120dd43fa83dd0b0214147998f231e2627a475f8ea91d2a2ed47368e571c8638ec01e88310b46012c58b82070a720f5453985af01121d4c3a08367035208741bf41e984da17d20a0c74f0b5d04de4d1831881231d543d84085862a02f2010c081173a11a4232846f08d6252c0f48085028200840a0846b08d22e5c0f48b9d162a175c232846d08de1254250850b0d621abc2da854b171a1ea456384f5042a2c7c1e1850b0bae10e4215836f06ca0e0404a88ff11f22abc46d823f106a119c1478bba80432f2401087f30fe21fb43f4820d047a2ad404880c10c1a2abc09b8a9d045625a452e8735132e1cb44498a1d144607ac0f840918fe6083404b823d0f52119c5e086b9051e083c445873501ea05243ba81ad01222a7c3a982270c29008658a85d708d21194236846f173214242a886110c1a119c35c833f051e083c44580f502921de420d841f09a2008412b8bb9109a290438b8a948043)))) (q (q (ReplayFast.packedGroup 6 0x2a845d88d7f138236f41488a0d0d0234ec2a480e90f360174787821b121e2c542988f5f1d963c7c7508f3f166a18642eb8db51aea001c5468cb501da2a845d88d7f138236f41488d3b1a52152407480ad0ab6017412780b10c8e2ecc6c1864b04a6362c6cb85671b5a370416582f1121e2c542988f5f1d963c7c79f82190c1a2abc4b485c7012a0f5415d817902fa273418f89f303d6393c0c98f2f1e6210f452189850f3208f44a641939b2e159c6d68dc1059628343408e5b1ce22ebc3428d7f1e1e3a843b18be51cae38ec72284910a8a17c42f684631a9a353c0c9847b0aa623f40c6461988ce083c53485431506052434889290c32393c72d8e71175e1a144618f2f1e621174520845b09da2fb434384630d1e17b42f885451c8a395c7368bb51d363ab42ff8a35062627a413f8ebf0bea3aa42f98e950c6a38ea461cd29049e02c43238bb31b06192c1298d971b5a370416582f1141a1a0472d8e71175e1a1410d89291afe3c3c7af8b151d421d8c5f28e571c7639140228545034a17c42f684631a9e074c31a899e913729e44db8a688e1f167c23346359d16154c1f9854a8c332c54473453b9882151228bcf2f1e6210f422e845b0a2d0aee056821b067608f439687350b46299408980db03c70f640d740e983c62fa411b879b02e6175c003890f15ca2b840e081b9166a18640f181b903822fa465a800717223c3c694824f0162191c5d98d751b06192c6da82531b16365c2b38dad1b820b2c1788ca1058a2a845d88d7f138236f41488a0d0ab61a040b985d7121e2c542988f5f1d963c7c7508f3f043218345578969118602541ea8a650ee6030c62489f3062a07ac7278e5b17ca39c471d8baf09221a143b18e571c8a15142f885ed0a760ba407489db03ee07140d7821105762c4a30cc20f08ce150c5348149150629cc0d581ad0b161fcc31c81f7047219fc2eb847504db1dc455e869c83d70b4c5d241e39b6a34a412780b1176635d46c18d8b1b2e159c6d68dc1059632841628aa1176235fc4e08dbd052228342eb80070c8e192c12982f1121e2c542988f5f15ca2b847658f1f1d423cfc69d854900ba3c3c2ad879b151a2cd43408cb50a7617b42f885451c8a147472e8baf0d0a078c54685d71d963c7c79f860d155e25a4461809507aa1d8c72b8e4f05a60b8444d872d047a04140618c3c83c7083c233854314d21a445398635019225541368b1505a6078c0be8c3c83c70b7c17082d3166a119c5348a731506083c2a186910292156c3408e450a3a2ebc3428e5d151a017478785d71ebe2c547658f1f1e7e078c3f98619047a103c0828095187a2ae40f546198fe62cd42338a6914e62a3458a872d112e2e7c56581f3187a07ac11c41e38ab63a8419d81ad18aa08f457687510e9a38ec3968bf90a8e224455f81e30ec509b67278e571cda1d8c5da8f2f1e623a6c22e845b14823ab42768bed0a461a34761826d0c3118d62338b150a623d7c5708ecb1e3e3cfc4b488c3132e1d8c72b8e4f113622543968b9f14461fec0f846198d1e30020f5c83908ea18e202eca79167d001e4878b150a6207ac475879b03d6086c372890f162a0a3c056833b047a001c4aa81350b821ec428487b9160e239a003c79b051e243c58a81eb04361b942e78619015a0cec04b823d0a621ea452d8a5315ca2b844b4827b0b8e0f544cb809504361b9447384b7098212ec02f81e1007e06bc0ef882f1156210444288a314462dbc31a86370e1e001c238403f807e00e406d805d14c9077e046847b0e5e168c2cc8a65042604540ef48e785a6239c61e40b5867602d42a541eb8f3607ac306828e83d736d4650879b0bae243c52d8a53162a14c47af8ae515c23a844618c4d12d22fa43cd890f14b62c545728ae105c2226c44a81eb12d2225416c83d517d21e6c1478b6504f60254580836501860c542a541eb87aa175c1478a1d144609ec56587a3012a1cbc53281eb08fa11d46254c4d9c9e3134147896907aa2fa413d85c7012a34a412780b10c8e2ecc6ba8d830c96094c6c58d970ace36b46e082cb05e20b145508bb11afe27046de8291141a156c3408e4f1cb639c45d78685196a3b2c78f8ea11e7e0704393872514ca1dcc6278f0f18921d8c18a8e571c8a15142f885ed05d2332c33e8c511146314c50e4c4d9a52093c0588647176635d46c1864b04a6362c6cb85671b5a370416582f119420b145508bb11afe27046de8291141a156c3408e5b1ce22ebc34285d711862fa465a879b1d963c7c79f8d3b051e15242e3853b0bda17c42a28e451cae1d8c6268f0e98ab0b4c17088311879314e565835a98a3213442083650a462b4c12c4c4f8bae313641a8ac30d82221442a8583123d312e3f4863e9893030c2a5490f92ca1e6c48780f30dba303c1474c4789ca1cba622cb1503cd30c60bc817d18622732621c0e101ae037c48f446186262ed423089e895b3116c211477b8ef61df447f43ab945e3c9a14cc3c705320eaa0f1cf2f1e6228fc0f18b209417150c5058ad8980328d46004c41919a17c261fc60d0c22119a61ec1ef03da152c4f98c3098771fcc3c0490f94c625944878c398c1a119a61bc60d0c22134a606c41f1716106229dcca11a52303423180050a7530d64f984ee94d71fa45cc48c39e623cbc51f8a3912ca25a4570847d0cee29aa45cce631cca) (q (ReplayFast.packedGroup 6 0x21345ea4151832620cc0da80e90b161904336826d10c101661e480c7046e121c10b8833043a07bc31f81f112c2175c29780c7046e20cc31f863b0b060e8458a81ef07920c444ab8ae515c2294c3e28151025619d40d88229055e160c11b80c70bae014c0e0872900b1070608281c101e50abe4f98b97108a2c7c5b58093055d054606389e707c21bac2d1809511422abc0a88af883e3226c5348a8314e607c40d883e0855f2b1c2d941c1812a09ea0a8c151041d06c62eb867d0cfe2a9a0c9cc1110c6175c1d0863b0db203cc3948059187903ce361879b1402083a074c17303e6205206bc0c5000e0f74062800701ae03a40798c3881d32c5429685d712da0f5407489c318220a3a074c0c7046e20cc1d0846704f602540e0877281af190c06285d7000e29b45418a7d14e606c4064895901e6183430383c9046e035c4198b1503ce07bc0f883e101d22b2c56684750c7221b415787710326154a157c5d7173216dc4f981511072083c157843a836329b45398a7d150603142eb800712da0f544e880c7046e035c4198b150c7e07bc0d889a10bae1dc43c28b99157a27cc23a805307c10f7653184b514ce2a0c53e8a73187e2c5429685d7018e08dc4198b990f6a1eec29c40e98ee602541f085d7049203a43dc817b17362e043aa41f18b462cf402988a113e614245bd4193927a16a2074c7250f59035e2968b14818b175c00380e903e2226c30a852f15c22b944ab8961162a0c4406b89c7149a252c5cb8845018a2b4c0f681ef138e0c4406383c907ba021a062c3cb0b662b1c06288e70f06064c3d18aaf156a119a0c9c46d0e6a04e455d40c5938e21140f681ef0622031c1e485d707ba031c503824d0eaa1c4c3748729018a30f206bcb15062225844ab8ae515c214bc44d80e90bae29a45418a7303ce07bc0f680d703de0c4406383c915a613645b284d1144a05ec4268a0b0846290c0c981fd139a000459a820f04f6171c04a898517de042a0c9c5d7032618643f9855281af18d456580d702fa1a544f9850d031a23fc47d88e710e22e64494864081af2c540f38acb03da29cc18880c707921f0407080d701be20bc3618729187a0044062805510ae20e448787708f832c545398a830bae239c3e081ed03de079c1f9885713e51f06274850d173223fc34e87f30fd2162423d88fd067518d618880c7079228740bd8635109a05f44e6836513e6095c04a87c10f56093438987548c2b07c45318c3f000e07c45318b15062212d4296894b14ce29cc53e83c90bae25b430a896d162a252c5338a7314fa2b4c26889cb02922a642eb89970ee21ebc3c187fb098518561e585b3158e23ec47f8871034618ec3f4861506222a643b88b210f56251c4344abb82aa084a503ca9f0fe61e12422c1ef018e038406b80df0d861ca46188c3d018a015441c883a87bb07f44e683dd049a1d54503871287bb271c2eb87ab012a041408585a316621ccc23385c707ba175c0af8155143e1e0c2db884d157a095c3e0884511410f76109858307b9281e3948c3087bb19ec320408789a22b4c04981ed03de0c4406385d70f520f743748755153e1eac3f980950c7e04ec0434929837a058a487c8c5110123f611e873491cf1e44236875490af29cc2eb885714e6175c3f489ef164208f402b87b1012a0dac08689410cfe16a4436864090af18fc31d85b708ea21dc43688710292215c0f9891d0472168c4504869812a0daa30cc1930676281c3aa44c3957a14e20f8c6e5000e03a406383c90bae2c5418881e703e22b84572895712c2294c52d81ef0c3207b40f780c70a5a079c3d483110792175c049850315a613642688a2502f621a42eb8ac313be130c3c186410b061d52434c3dd0dd21d543d78a9f0f5608f43f98095021618fc33a80868c3318d43e2828f04f618643d188e68c3314b418880c70792175c13d85c7012a1e8c3cb836506d601dc4268a2310d2175c3f987e90c3220bc238819d0342221431985a88c330254109822502be28dc39786190b461904086858b00c22d740d748698f0a16dc286815b13e6084c36180c5105e21a20f8c0070dc607c4306828f08ce1f120f8c64301d22c5437280c70a5a1ea418886e30792175c4b681f1138e293c2338b97043209ec2e38095010e0f2c2d9836b158e13d40c688ff18560e044a387f30fe21fa419d8097163e08a423e41f192da190c0748b150dca29b45418a7d14e607c4063852d0bae2b4c26c84d1144a108c51f81930f6a11f20f8ca9903de29cc53e8a8306220f242eb879b132e0a3c3b8827b012a0d944268a1d14462b2c0f887e90c7e18ec5cc847510da27cc5928a6491cf160c32088c3825e03f439746358bae28744268365012a092411987ab155e0cec3dc87f3173618ea30cc0950276084c51e815f08ea2f3439745538eaa2aec3b8408783da031c29681e70f520c441e485d701262b4c26883dd08d21edc12c8a9f032608f43f9821d010e042c5dc863e87bb124414f842307ba18920c9ca9f0fe62dea074ca8d13a2255c52d8b1503ce2c5418886dd0f96181c4318c11100a0a3c6198823092e0f1c3aa884d0f621ebc04a8ad306c9001e0038ae712ca18845aa4007962a079c4878b150a6203a44758d29049e02c43238bb31aea360c3258db504a6362c6cb85671b5a370416582f10ab6001c5468cb501da) (ReplayFast.packedGroup 6 0x5464148873051e0d2a08dc28f14d1022e1e88316800f001c21c842b0862142c0a8831107920d9404a879b02361e6c04541b7905e250c481408b81162aba0a8c007087210ac218850b0f36046c06d808b0c1a2abc4b4809507aa0d9426b411b91360a3c2e786c914760c045c385ba81172ad41478467041e29a404540c18182303a079cea109da0bdc7618e6d146a2ed44ca8e95179e206a078c5990e6503a60d489771875036e2118b59083900be061802e816f265c4b5409383aa0842045c54315062eda003cb15000e252a02fc5d5129223fa01fcac709f223ea003c03f15ce001a02cc68307d6362c6cb85671b5a3c3c78f8ea11afe27046e182cb1246396c7388baf1d323ab4346868f17ca36f47978f310522290c22e8e4309da395c7618e6d146a1182003c00700b200fc05b8311178e025c37380db00be03a44e183c901e203cc1078a67015e05cc10d8a83038a20245398a7d0c4225b44cb89a10ee2022c2d181b703820a52045c2150a9609c411b8a83138e2e5c0848773023602540a8809309a2045c045842282a31884002801b1506271c1e585b306de24e456383850ad2107c481814910e216dc14a87cd0b2605420e0c04703b105461d9821281e703c45338a7314fa2a0c02f80e901b6001c02c803f015e0f240b985cf138e18842de896d132e268404a87710ee62e640db87df09861a72078c6e1007d025e24784f5012d03a65aa803e812f0eb4111853c80bf036c02c8007007e1b9c40080970d7603a44e1846703960b9c10a80f1167a017a078c59d0af215bc5d08085141e0962074c03f0dc2298a06dc059000e00fc3708b550ffe0f2405c872d0b46036c2cf84670b7a02540ff810481b7270c04b880308cd02de003852d1629025e2f082b280bf1ca405b8c3c807f00fc02f8ab51871017e003803f0f36258430689c8807f00fc00380591e3e35d4750805f162a14b4475405f962a14b4694824f0162191c5d98d830c9636d4129894b1b16365c2b38dad1b820b2c17889b71e1e3d7c2eb80b91e7e34ec02f8cb5079203b45508549176235fc6c989c11b7a0a4450681ef03da09b41578e4f1c76156c55a8e5b1c861a0c23389a71cae0a4c2e38baf1cda02543428bb51d363ab434685ff05b6025c58a8d4d1a9e1e741ec8469129a293c0fe82ba812f118c2f685f10a8a17cc2fa827f060a265479386a70eb63cdc798843d13f6226202fc3af0f96119a01fc03f03ce2c5201fc00700b2175c10d80b9162a017c01f823d067607bc372817d100a29a402e83c913e62534541876b17321edc3dc879101b500fe003805903f22c5402f83110bae086c05c80970bae0ebc0a8800700b207e405c879f01d2011c003805903f22c5418880b903de1e7c074803913e6011402f85d70c8a00fc336866b0cd207045728ae10b6a2a9c5698a73107603c204bc3c90eb207bc0f6826d055e1e6c0798b150eb2230c04b87b902761ec204bcb150eb2175c10d81c1040a2b4c2da83f313e6273401c820d035e025c25b84c1050e0a1404a808915520f641478aec81e719142c1858b0afa03cc3dc85c70b6e1ec41478a8f0292025453485a3020a2a0c22140f3962a07bc18885d7040a077c0798ad30bae02543cb83650f0a16dc426850d0292288c1f9815b139a2fe2079caa912ae03ca0efc79b14c627244e786e50526069c3cb8aa281b72614512405f800e01640fc8b150622086c05c87f10c6e1fa401f805f100a175c1d78059162a1d640a8405f87921d6402f823d04020cec4f781ef0dca27345348001150629cc13689f30ae6077c06d85991162255c45040db836a07bc4f985d701b608f404a87a3132205ec51285a30426057c39940db95521eac1078ad30a1a03d434a818d17b5017e58a8759079218dc18881ef03da0abc3cd805f0c6e086c3dc85c70f5e1ec45478ad317a602542d188511322299403b81fd01b62c6202fc05f01aa0404529846880bf08145698bd310fa2204529882f0e6a084c1d9815f012a017a0efc5c70b12083c07a8a0b09f21dea02fcb8f144500fe003805903f22c542eb821b0172298c53686e51506083411e809703de07b44e883c90eb21ea413684b7098212ec02f81e1055e1e6c14782930b8e025401f81d903be0e6641788ab11010abe14f8ac884db1ca460e8c3c840b096450441f98a5a2c520f8ccc902522ee20e0cac709f22e0a0dac7550f2205ea02cc05903821f6c30787d90c1606d20e0c0590fc6175c00385a5174e18ec2be81c108ce0a4c04a813b040607fc0fc8205035e0ebc1e481050216168c0db812107b21ffc39741c196ae01620dac46714c5064e10780ef151d05463cd85a117f503c635d82590425035e5d58248818b3914062851d1cba2ebc32f8684818b3a847228e5d0ab61d8c72b85471c9e315471d40878ab62f9202cc5d7000e03140b980d70a5e255c4b08b15062201644e389b7149a252c5cb808718221f2c2334087818e08dc41988450742119c6158ac7010e16d202cc0d7162a001c4b0895715ca2b8429780c502e6175c02c80d7162a001c4b0895715ca2b8429780c502e6175c0a88961162a255c297819303da07bc60883110732033406589f3187a095c4268ba1113a03c45cf8bd115a61434232419383261fcc243415194d22a0c539815103da07bc1888399019a032c4f98c3d04ae))) (q (q (ReplayFast.packedGroup 6 0x54c10782150a95052e3c087830c6e093442841458dd210cc494820f042a152a0a0c00914ce29b42eb89b50c160a3c000816708be00fc232887b12de031c06d84250b6a152c3ab839310721fec3918055120e155a08dc3e7061213e40a5842501b501ae010830b162a1dec18b82e300d6111418e8ae715ca2b844ab896107ce175c08d8a5b149a081c224814107ce05240a2840d0f021e0c27187b706120e54196843317c227ba0a0c41b09f200fc43688ff105224bc1c88381084e10c430789b502821f64473820f02a61e0a0a0c9b5083e183c4948a07086609340a08770883f2ad410742078bae0f9c3b5841f16361fa40a488ff0aae1e0c5f385830e9e1904103411b95ca2b844b083e7136a175c2ee865315ca2b844b089b50bae0f9c0a4840d0f021e0c27187e90f6e0c24219885b11fe046c2ab8a730dd1194e20d84f9007e23fc414828f14d229cc43885570fd218ea2eec3e70bae1dac06d8b1b0fd200fc47f88290aae0a3c5398a68888b0c742ee800907c226d42eb83e7088a20a41478a6714e623fc49785570ee229aa328c7ff0dc20b522eec3e7172900264ce8acf100e0022222c3e710b600fc5c94431819a1944065442782fa152a1c8c9b50ffa1da455a8929041d0e061548652863b0f9c18888ce86170c2c58a4317862e00841ee431785c62c54010830b063a2a0c58a83e70bae26d421580db158e13e401f88ff10520a3c53489c5062d0c761718b15061626d42eb8b1507ce10ac58d8423158e00fc47f8829051e17c4486861112d1046e414887302350c6e3e0870882c328940bd816104250b8e010800685bb362c1c042b78bba1ec20e5c2e3056d028638985990fb501ae49e830b00420f7421880a10e5201ac1f38653063a2734055854a8143008449e80b904360c2c1ee80070862266c1c8844501420c7418d89cd14050286185802107ba10c4003893d13360e4422287b70172086c2138021000e1d5a035c3e70ca6126c25680b9012e07bc2a589cd117e01ac16e81cb01422ab2213c3e7119e08f419d81ef139a095c2138c0d0292175c3c144458ffa02e41f386df1296088418e831b06122734219854b158e02041a043918ffa02e41f383930722233c4a5875707ce1edc10d849d047a0cec37285d70f0605240aa841f0e6611142d18323081d252e1f388cf086613e4271406b8172086c106854b00d61f5249ec6e10ffe0b563f182d492730224086435586aa160c04249298f6e1a443c14911836e017c109490f8ea21cba404c32f101123f63ff87c091d7390c5a9875a919f2b1c27148cb81f222020f8c1f11995228e197808490ff2134489836e8e131c2436f486d8baa26fa0a1c14312de240a049c3850125216619786c30b2e2282182cebf0609215e13f83049093148c16847bf8f7e148a185c021061502be05789f0908b283472d483f9d820c12404c59911451f063db87c08f4b04044048acb17451b7e19787690b321e922cdc7ff0dbe166c3964815975a1ec20a7c14f027e1ec2232c5d308c9202608087350f46084a401cccb08ea33223efcad3152621343d3809506d91f6e09987328fb308542a547cd8c0e1de2190ce5716a6391217ac32106560daa167c2cf05e91f1611e89ee8f831ec45d687048f471d143a38b208617001c1ee830b0f451eb62ea85df0b551e8e5618a4710aa24d44b8430b958618a45238855064e1ff4017830b0a951e5e076854888d7396c1c5ce710c8d0e066ba856717ed024e1c58381012510c623584308f2338ec3ad477b88d610c23b1c5171e6d1d766a681d71a9d1d6e2a3855b16e91c96481870797522402218c431000d1b9e6098d4c8d4f273419d469d9a9a11ec6a74317921a0c5a329c31b04f1028e05480a31425194600a854a892f034424b40c181460302301c60317890bc632882f084a7094c178437584a6194a171c37505c50b3e1ba82ce8d0b2ebc3424695975e3a6a323cbaf1d310a2e1458bb2816302c45d942cb9b860b2a322cd5917610fa600583e88ac706342b1426384c61a7231ac98d1619186634a8b148c2b201c43f460f81c22b5a262c0a3098905de1f2817709022162305c7f1059917d646e8c10812f147c04b43af8b960eba08ec11d16cd17c623385f0805f05f401745f1841e134c60681490a8517be46388c50ee1045e08b89108af316442bc45e593123cc22dec8cb0b5109be13782568a8b1e943ae85a307aa04120bac2a502e9149e293854482eb05d458445a598163cba2b9ca391e6115a656887ff0f4d154e3ff87dc8a7b36a42f744bf9e5e3cc451f8f31087a19dc51c84be8a5f168c082451d958e036a261c99b0eb913063068611041d12ee4cd896a896f22c42cc88a884670a3c19d85e304650f8653e83e088db0c9c5234465926a2402230c4630abd110e4cd8aea8863266c4ff43e18fe20b321eec0070512270c3838467051e2cd21d6cad11092270c50e4317841e18444b442f795a2179440287a6857728443d3404b80960842159c1ad166606aa157c7f3035d0a665508bb0852339bc5da42878a5a0a620e5c441039505e610d817916e50a1637088ce800f001c58a426d9a9a353c49d81d706fa0e0c2b54205853e20c2100c2750b7507e616288eb194107864d1883e83bf0cbc31141d9900a2bfa07fc3c901fe0d920e5c92101b5070666581271991) (ReplayFast.packedGroup 6 0x30646ba8d7f13822f24506800b0c960bc47278e5b0cbe156c73886851942237465a80f31c8a0b741748b350282332c66484670cf619d45318543129e1a4436140f38922156c738889b1e1e393c2eb88d51d423d7c46e8f3f1e3e05cc72b8be316ea3cbc798869508ba29045218ead0d1a1a3c0dc8b35028203cc2338e8b14c6150c53488ef12b6253c0a4886f04c62ce4389835e80b338ec0358e4300b23cbc79883131d16290c51f8a4105ba23bc29182e9196a181c4d186230c2a0cfa1cac4eb114106fe23382d902a1033e0248173043606fc0dc879f019e06ba1c9ce710d090e463aa8a9e86972d4c2b3431d85f2213a189ce3b0eb60b8c34a827f1d5a27a434685ff1e261a3c51a89951035087e01083dc82ab13ec2b38b52810f021c46e88db051d054e2ea878282a3031c243408f90ee29b2043c021000e01241ee84b11336212c393889c80d7393c6c58e3b010d012602487ff00d6237446d86d305a901260358b15009214c429588dd11b627244e2814080ff1c3c4e44049804201ac46e8151162a237c18e81ef00923b2c4a9895d14c612d40f68467053e085461e80c5109a2baa024c153162a08f40f78db5004201ac0a8831d011e055459a80491e1e159c6c58d29049e02c46ba8d831b2e36b460c8d3b1a86201465a80ed0a9219146bf89c117922834005864d05e2393c72d865f0922201c3fd8f3f1ebe235446e88db11be08fc23382e10be229a44e4869115c2253c05081b51e3e21bc539807f0d8628943d5813b147e1f220aac02f03de01ac4f981ef05a630c410f40498922237446d88df136e2f742698ac3167e310c4ad894f042a167c4ea89e5014227cc3998295144a06d40248ad30f061e1c2d985d50fe6105c23d81a482a7008403588dd063a1cb40a98ecb12ba298c2cf846682a701ac0478db5063a2c540a8802102a600bc18941538e6a040439685671b1634a412780b11aea360c6cb8dad0016193460c82f11e7e3d7c46a88dd11b6237c78f8d3b1a86393c546859f196a124423384d30be20b840768a6914c6067c78781550a92253c3228d7f13822f245068e5b0cbe01fe5698ea10ab621bc3618e71114e037c3428a05131e3cc403f8be317da054a170c8dd047e119c2a14151962a0c7403581510a6214ac53189c502810b663f9821b0bae0e820cfc10102c31e9c0b087ae82a30c74010806b162a05440cf823d03de0b4c10f82e11861067e010806b02a22c5418e808f0e5a067c0be8312833f235446e88db11be0f4416982d90b3e225c2338a6916ca288c54180410be230f40cf8b9c85530aa45d242e187e6273210fcb3503d70b8416981ef11ba237c11f8467043e298c4ad834b018602f44f981ea86970cec61e87f3043626bc2eb8ba686270b4c61e41519c7636d46ba8d29049e34ec6a1808f063a2a3465a80ed0a9219146bf89c11792390c2b38d8b0162360c6cb8dad1832248c7278e5b0ab639c4005864d06ea1a04342806b11aa236c46e8ea11ebe008479f889b1e1e0544765895312be25744e48467042a167c2b788a082a3156c7388e4f1cae2dd434a8ead0d1a17fc16d8e3b1e3e28d45f183131e5e3cc44f48a4108b609fc5f6815105c50cb60568824863b01ac37186dd047d0c5e3ce87eb11450c2e1d0823e85c7393c2ad8b0e82c304f40b0426d916a22da047c651011d081e00287548297034c25c40c583de07b42a5829f04ad023e03588d5162a0f9c03588df0a1616d427a80c50a5a14040a5808e82a739140a8c46305b9046e541849c811f008446f850b0b6a2b1c29685d70236254c46d88dd12ba05041478a6302a6299c3c18a830a12127404780a1114e1d5416f898e829701ac38d8141956a08fa062c06b162a237c6da8d291d96236c46e850b018a14c42958521051e0d2c25a8a6317ba2a0c2da849d158e0e3427484f1011e3a2c2eb853111ba236c1478bdd1e1e0d2c53e8a7314c63cfc7af88d51d42237c1278d3b1a86362c0588e4f0ab6050455a8cb5047e059c1a980ed12521e0c2a484ed0f6a14243dd864507d211f471d8713114e05443aa826d131d031658a806b11be3b2c46a88db11ba3d7c01083e70a02142c6ba85b509ea052c7878db509d23a2c56380c5040d0b7e4a1866e811f2ddc2eb88d50a16237c2da8ac711ba0b4c16f81eb156a0d94020836f047e0d4c047821f0f020ff461880bd0fe6013419d8211045a2de2136c94311f10316256849b16ee159c6c58d29049e02c46c18d971b5a002c3268db518320bc40f681ef07ce0e3479f850b1a76350c16982df05c205040f58ab5187a30c4020836f117e32d405e8167005e307c1368ca103e238ec2a48c1708c6149c4918aef17920312103cf0f0ace362c694824f016235d46c18d971b5a002c3268c1905e2175c1f3838d00423cfc0358f5f11ba236c46a8ecb1a76350c727855b02822ad43418cb5047e0fac07689290a9219146bf89c11792283472d816717ca38ec248849d133d059e1478adf08ce2eec2f8414b956a222a0a2cd7f138105063e581d9041d01ae035802107b901ae010830b162a0f9c3bd831705c601ac54184910236050418b802106162c543bd82e300d6046c1f3896112ae2b845728145158e036c21283110b6905164da85d715060f9c42d886d10520e44147838114d2175c2488a83028a175c30784910296)) (q (ReplayFast.packedGroup 6 0x83c349872285232dd414889d70be523161e8884e916f286c45348b5865e22842cc86c28c83268c4b441f981620a2c30e8d3b03f1164e2ba85928c7b18f432048a3879a031c184839a91130b3c29a81ca910b0f2408547c781c21f1a331ceb512823ada330c6610cc61cb2332c6650041044608a805102211a0641b887a8ccb20dc47d4521900a148232fc36d0b76025456987a68a4316844d1866489ef34ec2c788088943127460c449582be1cca15fc49509422c7a0d4c3d513462642016c837057d00a6014802d035106060c085ec8927212c57542d5843a148424984f68533197c34089d71cb50a161428cb501da0a640a287ff05a9208e6ba849c8c0b268c423889c850b079c694824f104618143f182849047051414c8c271a76350c60b8a8d100a1aec34e86dd0dc617d411f828f08ce208a43bcad30d5605842f0846690db119c534484f84160c7c5e04549858a1522418c5a1100a1cb240dc7b70a12206a16ac6e105a9206e5c6881e828b36d40a28bc8902b07840b786229013350c60b42cb828a0b2a189c60d0625095e15082568b73237c18885b89003161c52c47f5962a142c1f384e88fc3365c6d647dd9c9e156c61246af962a0c0435747d99a9a353c3a6875316411f264db8a248e8f1d1c39c47bf90c206b23ddc23f12d1194e35b8a2285cb01e417244db91ba136a2cbc5970ca51ece02181c903511eb608188a68f3f084c3aa85df0f651e1e5388a688ef7259c5ec896480e726ec25d402580e60094105476b84c20aa23b4c47f004211da12dc25b04dd1c9e12d8b12869f13e45ce8727069e1d3e0a382108e4f09a456c47238d96150a387c9f304160c7c384c25f1749060e0c182a7106104f63d7813d0f4d1c1e109881d02061cca220c3e708821082369ca43143d1b2634c8c088c431d5419387ad042516ae2ea85aa8773270c1dc456b847a08dc3cc42458bbe24d449640858d760964122808482cf1f843108284813f270c536409d813e02742b58166828b079c6ba8144841b08f43ff820c8d572b4c3d346a7872e177c5688af10202084c35b88431451179658a854a893f127c2f2468d958e16ca32dc49909522c7a329c8b11141164e2c982948c9f08f411b872c85fb0bf444445e58422131c2f246378da2145215fc58b057e220231ac6770861186e569850b15c5182e41788848be3004400785a3017e20c2057c309015d06fe28181be89c700f403243a387920e8a145c28b1a9a02c41278d2916c6353a270c0d5101112d656184e0892f0fb44e3840a86d326e41b4442582fe12d21dcc8d715e9029e03c80a68447088c1dc43fb902a1eba1c0c31509c50ac611e842481530ac430d401f87f60e0200dc0a9092d005e00d80171275007600f801d127508ae4378e3a835b18fc3f9822a80d3108403481ac80c70d6c23e88a0804f01cc01380628a1b2b4c28645ef906e036a2f2c26901b501a601a80688a671d543d543e387ca14cc15683e28adb17442b645dd8b3e22722e6c261083915ce4e383ed14d115be0b8819b113d153e3b887b08a4f0f541e489668a2b26dc53443699056260a0aac1550f7e2d4a1a0c84d10960da203bc21104ce0d02025c07700961f3a280cec113d1041e0188029020d05363ba814c81270e2404944fd822624e227dc557120513c62c488f889d720d41eeca7910f50ee61dc83e884bb0974275424d87ba231412644ed8f0a17bc54a44eb853a2e92271c3ff0a2913363f9821b0c7512d63728a68895b02cc0f7849a8077018401d836a893b35fc6cc8afa8937086c353448f803a005c044833906d511ae0448bef14c911963f687f488c7175c31f43799336212c44e40a786f2022408980a688bf0a0c02040af874e02ba224c3cd018e2c02222c8b1148910c62f28f2e85c738ec171442b91be142c2d9442791ba1b22212c0950cb6041220fc1af00ca2d72206c36b07aa227207bc3390d5603da1f4c48f09f90f8e24088d287bb1dc4463824c861f187c187435f8b0e18e219fc5cd16090c6e1918095021d019e033841a861f20043ee42a9861e0aa2189c5cd13c106e60dc814285c3207439c42dd8b0e21ea128c1890a6611da10fc433064e1c1a0f5c4510999046608c83e2838705640e141bf8a0e2c7a0dcc54f047d059e283825081e715cc79740cf878e0e6a043c92308d501ae4db8c4280b3022431a4007800e1942024c0950f61001e58a8b6900b201242528b15000e23547af88dd11b6021c0358059000e01242528b150856021c44d8491181a052459a82e080d701ac765895d037e298a035cdb50ace362c694824f016235d46c18d971b5a306440781f90aba305c6bf800b0c9a0bc425884a511363c3c2158f2f1e7e01ac59a8166800f012402c84b1094a001c4cd8ad110962274003804913361cac18d4059962a01643bd88dd0a5614c40438a6308ce167c598405980b2087c0108b15010e01241698173046e07ac10a8c3c80b3033c10f8021162a012404388dd184e0164765895d037e298a02ccdb5101e34a42ae8c171b16093c0588d851b2e2bec60c8d751afe27045e48a0d0016192c1788e4f1cb6197c2ad8e710d0a226c7878ca111aa3a847af8f3f0ace3c7c02c88dd01e6181c30189a310c608fc233854314d21a4443b864f0d8503ce6da880f1a52157460b8d8b049e02c46c28d9715f6) (ReplayFast.packedGroup 6 0x1d620acc159088e10fa042c597010a2162166cae105991d8e7878e951d520c1422a8b5b0a7e1a942fb8601161e0b3c5a98341119a150400b8762848b2b441224671948a17dc338463794f618da4d2cf371d2a2cac522480b901626944be42e18b420b82174c2e9165d2ace46a821e914b0a7c4524aaf9e7e1502554cf370a092a8e4f986ac9543181c4b34a458a0a291254cc2ab0de515362a68a44952f14343c14a8986b616a2522c5d914891fbe27c8b4c859b1fbc1664a03908a390c34a8e570d1e2dd4350841314050916425899b048929c678f8b5a895f1edc5a343d387a612ba535c5f70a7d28be3508a2e88ab3c3c22a4077892201da0e1c6a90386084252ccf0f0c9a17dc347850108a90d8e1e88363132126f61a08adb137925fe300897e948b0d041674a3b8e56227251ccea911722fd222acf1308a91d7e343876f0d1e1d7a517c6011e6e25fe4bf82ce9407180451a8761059d25fe2a083408ec31d841a044559e1e25fc40c854106820b3c22a89e78d4a1a8c4cac38d1e3d2636789897e8a6f393c2ad8682860714dc76083028a7f3afc29f45fb8bf63cd24c5ca2f1e511a8e4ca86a292ff2654794468b9d5e3b12326cead0d15192e7568ec48abf157c326400b80161932304c55f0c9518067af86008bb33d7c30443419ebe2aca149c5d905250b9e4c68340840b119c173400d801a081236ac6110da9128607084a089e70c04279490b93ce2c52483c4811215026e368897e8133026c04c455d91ba241a0e8c48903a10ba62ae82e88c8f191c1c5455d858a1572411cad110450b0e24882c28fbb38ec3ee4677808e115a339c6970f0518d631a86730ced227e2c18a028adf227c2b7898a935726ac19c4a1380a6060a2c2ca810b09048604481210215021e71d8e4f0ab6021a3eece430fb924f661185f88db72c54180844c8ce317e454444df8db619c426f45ff8a16221a209cea10bfd101e20984070b6517fe2ff867b1d591a56750868b0d0e3ab42258e8b13d919ee451893d0d29089e11381be8aa7137433185528a3f332c33d8cc889eb2c5428f84f513cd26c61978b4f04251f8e6658cc9038219ec60246138e8626e22a9c7a31361103657387e30c26154a1c5ce4f108a0e2a1a0c341081928360798802940719ec31e45538dc2154a4b9ce451cae25ca465c55b03d11076248841d056a131a2cecda10b3a367a45cc0d301aa22e21c5c55b0715040e08188ca93d338ec3c885470d29208e50182b1049109fe13f89e88597197c41182ca94170c0419c898c856f1ee415b475f946a3d7c3af4a098c9223320ccc0e3033111b646a846c8da708fc3694a058b1606ba49cc9db03820d3a230c46112710a461488e94926b350c49a4a0395a20962214cae7085102763dc85db0f610056180801507e602724ffc83704d6220a4f8cb750d29191e422864693db390c4a5476b87e61daa4f3c50b07ce16ca4a5c7c7129514f6466853c93cb0f541e4896a93c31aa44ea49d787ea2c9a4eac9770f11273e1928476939707bc0f682aa80f727cc211407580ea01ec4dc4473938e1b942398a6292172a0c53341a9835222d233bc677087a19e421846478716242c32349c191aa10ca161c26b058526fe42387ac89e7140c27985b48e17390c38549bb949a21f2491c5a3124526e61b38b8506d90b9e10782e70a85269e11b8af6933f1d5c3cf499d8cea174431c417782d605da4c4c1ef031d260e722854692fb2b9454b41eb8bda23344ed86e683a307440f5427f9d4209fa22fc50b08bd25c61c9893d0d0913de16284f71a51241669d890492970e2c323893d93ae395a29ec53d10211b4e40b820e8d3f14ac1f684768573052434f84f90571191650f86d317850b161628c170c8a2adc2a4448d898e303203bc48d00ed24e62b38b2e926b305c407492d933225b21c1c8cd101d080635482010d520df41c181c69247016c396408b8a160a0c045481d8b122072136c26d0ea9243641a888291c7266c471892c8dbf266c36f49078c1a2aa2232c5d71586119220ec42116e21072076c0ed182e191455b8796920b13146a1864509ee19266948796863b192418e481b8f72206a323ce730c8d1a5673986948d0b39cc34248a39ce21a5214cca0d05311f1e5068e5c8e1f248c14c470b92463972384cdab17910a2e1458d828d570a2c6c2400b8516002a058c0b11b05197e0588d848abf02c400542e985d2157a2f6c2e90bd915761748d80858b0b142ae461d858a1872076c0ed0ab9128606e84a08be32d2432f425d8a5a228a04ec01304b9026604c809c854b0a942f845bd853a1c3a290c6070a410a5e14b87088a23144435544e181a613820c8c0c3054e064404043b58cf216f216ac3b505a9167606a87c686d323841b444a1903a1a64385431d8c9612820fcc1f91b6a0c746c28253183235d424e451987aa22d2250c4a104a51316076861c8227167426240e59b16159c3f04079822601e4072431d8016361432541a588ce298a083c107165a069206bcbed0639021606b8084869714641a547a18fda175c37687a10f0110a6309877a87f322b433985a881f303e41fc4019844a006410987430851240e0a482b291cf019c10848d795862412467c54b16291eb63d6889c918f160c08e86388a532c5418885290b6500ee044803b13d91c8e018897c8be7))))) (q (q (q (ReplayFast.packedGroup 6 0x39460c8349050a38ec72187c71d16252c6948d8b0ace157c1ba870f07d611b41f38ecb0a160a0c75085d711f621740c688ff1052001c60a86730006147c3f584c70bda036c5a984d70f220dbc2098e95070a28d4754821114b20564331467396d207bc0f6811b07ce0f8428582830bae2a543aa87f30fd21e0c0a4845f012a15743d887ab051e201c508867314d225045418b7f06dd19ce285828f0ce6135c18f841b042a2a0c436467386de0d944a3809516421eac5398a1114d1198e69d828c88bf0a0c4dc81870e8605f402a803114c90f8e414846b0425032e1e8801f11ba2c545b481ef03da236c147850b07ce237c346811b0fea11b47878db51c76362c650861d0ace157c1ba8d750162039460c870f1d160fac765828306de0d9416f80950692032c1428cb51c861a543e3868f07c6271450884c10f561a0423343e3869234a455c88dd11b60a3c79f83e11d42159c6c58ca1139229a45728a73100617b45a9879108263a5451a8ea908aa27ac33185590ee21fec3d8411b85560f92065c6070ce5007e58a850b03da07bc5b482830e520c441e3845f06de0d9404a83110bae15741f183e70fea242c2368ac705be007c4ae88db12be306c1478a1108ce1a043d5401f807e217447f8829003e1ac41c2828f0196273410a804d08ce084408d8a688d0315e43aa46738bae201437f87550f6112c62a9855909431fec39a449f8b0e1fb454086d109410d262c386ef150226a41a484c088db175c561883514f218a446b890d0e06146c11f819b0eaa19ca1f0cae107c100de2eb8ac30d7e1c0c2364031806e00c2235c28f08ce286410743cd95a2092404a89b5079a031c22488230b462cc424a8b6c885b18442bc4109818e0f3410a805508ce151c0bd8961042615ac44f8108831f0f9c27c81ed03de063c2a543f183ce159c6c58d751c7608540be805508ce102c14288eb1a5232842f68af513b612c21eec3e709f2030c05e818f861a1864130818e877b127c2638a830d02036a1c8cae115ca26d41d6828f127a0e442338a4d0afa18442bc83bd04250e464da83ad051e24f45be817b14d224ac4928913042629cc3d583b50ee1063e21680da806707bc0f683f1042a0bfc0c78b6907da0aac24083e50ca221dc1e88055135e030c41c803309d22b4c1c883dd13ba1f221c8c46b08ce29442e5860d10761ba4266839088d70c0450e8a25109a11ac1a7487783ce181c431880510ee13a21f2c48107ca234a58fcea108961dba58dca370ccd28c62a984b90b321ce22e8c5d70c750ba665082e8855f18d431e8583055d11862e886750c7d0abe31e858b087a145c2e881c9055e18fa174c2e91462118258cc35b0c452bfe4ab88b48d6f1adc4d98a2315a6185a2abc55715fd2c4e0a4844095af174456b454d931620642fe854c8ecf3a842fb8766907b10f42e8858f9e5e18d4201840503590e961d2821d07d10ba6230858f107a34a41744b0f9082288a270cf31087a27ec270493d8bbe1ee43d547679e3e09fc78988191e462914799893d0ecd2c3655a80c11613151c23386b9051d12267278488960f05fc24080210d3d2c161dc828f0a8d2bfe58b88fe838707042918005038528c66658cc913b619d437343bf9d420efa25aca31096904762c1811d0c792bc602a883886e3172c1b844b1846e12c40e081c28fcf1d0c3f3491b924a246c4b44ad9838201da4deca8114d11d662658a3d0eb10fbe12f83ef0ed11d6661684ca8c8f02542ae444f889e084205fcb530eb100ee1e4803b008209f405f4031806206ba2cec59d16a50efe74a84131d520efa244c7dd0c8d111e244841b084201f42288210877f3c7c7878a3516b61a944de8446873b0efc1ce47158b0e1c520e8c1d1042129ee65a85ec927b114c49e49a582662202181c9e90ebd0be618182f91d16112c29f47098a3e0c0a2cec1c10bd903b60768d7f1942364c59787090b3a2b62049c09306d51dee05886088ccf332c66485230cfa29ea2e9c5d30cce06b2175c2eb15e1151e2338a62824f049c11c43c1875a1dec308860d08ce306a1cec39d07350ef61de83c1143d10d678f8f0f0a8e269478f8f0f1942151c5ba8e951d5227ac7898f231032291479985fb1e6217e45218a41086a17da4d2cb751e5e2692092c44108420494263433f8c1a0cfa57dc83700412be63a88bf295ef08f44914af59a763284694854903d52bc602182c295df2a0c5364aed8aa61cd221ac523051910be21784350841191e7878e8b0c8e3a543268ea90d1e1a2c51a845516b627ac35289bd9d6a3adc4068601129226f416748c983820a3225dc8d5097507ae46688c903d52b8e7508d3b1d2a3aa457189eb0aa6353a4b9c9731d291326368873e825b04b42644adf996a2b7a1a5ccb519421dbc3258ea91d2a0d2c4b94ae3996a328428089eb0bee0b8c1a5c7e306952b7e29f830303823012305c32f0c16084a16ec83515160b720f5cca1119a1e742f681eb01be148a465ce4f11952b6629185ec95af199c31f4831906232d2567c9eb0a0220345ff85f695931684402835c957708843224ab78a42077a53dc67f08e1243e2cc890e89ef187427b4a6b8d9e17ca206c40d162925ee3de897a92ff0a2c072475985c629aa2cbc5a1051e201439c424591aa0912223c68913d61a3c78986a51e463ce44bf440d881a) (q (ReplayFast.packedGroup 6 0x9342eb863d0c7613340e787e909562a7a03ac033003e2c5403087cb100a136c35d807d00ea1f32034c30108ce0dec034407d905e0f8a03ac3c706221ca426d87cb08ce20140b08ad30d76202c1f081ef16d2175c01f85b513e605f4066804d019e01d4402816115a6136c19582f506de025442687b10036288c3da875513920684238895705f501d6392874300d321fc00d8a2308d60d32019cb1503da07bc5b482ab07da2c1c54c88370066160c08187011102295c3ed4033962a01840f681ef05562c1c41b807d0c1a041c00f8b1516d201841f681ef03da2a642eb803309020aac0bf869f0cca2c1c41b872500d20f4403e855d012a01d42ed860d094e11e418880c701961434528896f044a1edc3828a9f047a1fcc015810f144e118a03ecdb51942187458a8d750162039460c801f06920a1471d8e430f8e362c2b3855f06ea1c3c4b8869500c200cc3148f0f03de07b45b483ed1532175c24082ab02fe1a7c3328b07106e1c940348cb515ea2d4c3c8841305b60f445638d3b094e3a2c23c8d2907c23c7c10382d701963b2c51a8b5b0d4a041c06487a900fa295c147887b15e22a4203ec12514aa220c43d824d0336162c313862f19961e240a48421034e01f410e8bed051a1d9a092c2d7157a07b45b485d712d62b540d18b170fd21fec0b089230e6a14340b2831f107218e2083c96512d22954447888281972b1c0bf8311018e14a428687a916ca058442681b5041a1eac10e8095184226e2034cac707c21f2c40284db0c0e202c23386bb02c22b4c28685290b7225a452a8a611332220c0cd87a480c336d4650861d162a35d405880e51832007c1a482851c76390c3e38d8b0ace157c1ba870f12e21a5469483e116d23c7c75088db11ba018476581071d1611b44a58f0f0d1e0d9c46e88db051e2c540f681ef0bae05fc1558b07106e01a4463811d0ad61fcc064833a80d336d4650861d162a35d405880e51832007c1a482851c76390c3e38d8b0ace157c1ba870f12e21a540308ecb020e11b4787868f1e3e0fb40f681ef05562da4379817f09022c1c41b88dd040e089c65a8af516a61e442098a3516b61a941e88d3b0d3e3a2c46d828f11be34a41f08ea10bae0b5c034801f162a2da446e81ed03de0aac5838837040e0b5c6da8ca10c3a35d405880e518320d241428e3b1c861f1c6c585670abe0dd438789710d2a0184765810708da3c3c3478f1f07da1bcc0bf8481044e32d457a8b530f22104c51a8b5b0d4a0f4469d8e8b11be34a41f08ea1157a23942868eb702c205ec3fd81b50ac21eac21a809500ea2fb2034c8f900d20324308895b08d62b5425c80cb024a213413982c91446398c0d08bed086901a641b81ed03de0aac34f83ed11ba236c14783e10692175c0348a550a36220c43d823f09da162c07a87f3165101a641b85d711f20f4423688dd11b60a3c46f83e1069207b44b38ad502b2068c06581f7017a1dc413b825b0f0616ec1b6814909a2022403443679e7e0efc5868ab50eb6256c572846b16a60c0c28f886314f50c0e6c58ca109721d7c798843d0cce148453d42d7959a201c0b0422791ba236c14783e10bae1f2c402860710161bfc11f846b0d76058407a82131596052442f87be820f237446d8b15006623b408389c50281041e4e4810712b60472083c01f162a00cc11383d1196a237446d828f11363c3c79f88ef00c23b2c46f8db5194218746ba80b101ca30641a482851c76390c3e38d2907c207bc5b48f1f1d42175c4e48a6912b62b945418a73020e112c6da8e3b1b16328430e85670abe0dd405880e518321c3c4b885d715a62b2c30c84e9100605f42f6858f05ad041e5128a1d02c205ec11e81b5152a1e0c3d587f30292056c04a86170426041c26c8221069d0b5e5a98302844f237446d828f07c207bc2eb87cb100a181c40586ff047e119c43b816101ea29a44f98acb02922a0c539817d0f7d018646e88db051e257416b801f162a237446d828f12ba018406389530c2a257c1e3872911be0f845b4817f07da120423c869f160e1ea441b811d040e2b540ac8abd0d1a14340b087fb041a2c8410e822685af2ad42a3420794a2146c2334159906e175c47c811d11ba236c14788df07c22da456a80cb024a213413b82d7143a288c2a58acb034215dc41c8a95005a18f43f48812824b0dbc2f88ad3036a281a065c5d705be251c4a0837f15290186019876b0f1a151a00fc3d101962c545b481ef03da007c08d8f3f0fea11b47878db51c76362c650861d0ace157c1ba8d750162039460c870f1d160fac7658ea1069234a41428e430d2a1f1c34787cd196a0564030851f0bda2d4c3c884131d2a28d4754845513d63adc478844480c32c540f6801f16d207bc0ac8ac712160c7c6da87f502363cfc06587cd196a3b2c2368f0f194218746ba80b101ca306471d8d8b0ace157c1ba870f1d160fac1a482850d2a1a3c721894b07ce142c1418ea1024a07b418f8055018605f41f381ef068e041453281f300c200c422f84c70bde1c92092ceb506ce1dbc04a8a3508aa27ac7548e950aba2da4061817d0f5236d41f88207042a119c044809500aa030c0be85d70f621eac11e820d081e286c04c89ef043a006c3c4828f029229a4541812482b336d458a801f16d207bc0f687f502363cfc06587cd196a328430e8d750162) (ReplayFast.packedGroup 6 0x1882011cb5f179624543d5401f9b6a38ec6c58ca10c3a159c2af8375162a35d405880e518321c3c0f68b69003e3c7c2eb83491a520a1472187c712e21a5403080330046147c3818f0f02ca32d42f68b530f22104c16d80251d16009c4e289c30982227c3748a4d149e25942b580c70ed62472013ce3b06920a147218ca10c3a35d405880e518321f1c2b38d290a3e362c2eb8165196a17b45a989e907a21c0c78780d31e7e157c1ba870f12e22da4750844b0602033456d875f1d961ca431280270c8e041a013c301194218746ba80b101ca30641a482851c76390c3e38d8b0ace157c1ba870f12e21a543818f0f1a52147c2eb8165196a17b45a9879108260b6c1e887eb01a63cfc5b48ea10e52031c312810701122b6c3508601059e0d042a08f3716b6215c1468d3b0f3627244d38961113d00963c889e90bae059438185831e7e0efc76580c7004a15743068095113e18f42248885047a230a012c5d702ca031c012861112c22c22012c583023a227c31e8829134e04bc07e8bde804700cc79f801f162a01846da8ca10c3a35d405880e518320d241428e3b1c861f1c6c585670abe0dd438789711a5207b45b48f1f1d4201d465a83d101963b2c011855d0c1a02542ed8969087a009427c844b0602009c4e389b707963c3c56985070ebe05644f48b5315ea17b458089d31996276c0e081f7018602f409483e9021e09dc1238235058e0b4c0e84027887a02541e88cb5194218746ba80b101ca30641428e3b1c861f1c6c585670abe0dd4387897103da07bc5b48f1f1d42112c18086b71e1e1d7c4f48b5315ea2c04061884f112a2d92012cca10c3a02c40728c191c76390c3e38d8b0ace157c1ba870f12e21a5478f8ea11d1618a44a58f0f0d1e1d7c1df8c050b3a1d6a011c023156a119a011c0cb1d960f440198f3f003e2c54030834903de2da46da85d705ae068c27c8301004620dc41a882f105223dc3aa828f152a1e0c53487f302922a0c20c841b09b227cc247817d0186083401a87b1173a185c511402380c2175c00f8b15007e0b5c0658ecb00ea0f4465a80331e7e36d4650861d1aea02c40728c1906920a1471d8e430f8e362c2b3855f06ea1c3c4b88d2907c207b40f78b691e3e3a842258163004a032401184d913e60fcc013806915862af478781b11e5e145c2018405006a25e40f9891c83631d7c4f48b530bda332c401862714e621ea011c3010b6a2b4c5b28a2502c2213411e81b50f56025415889b90056008c53b837b06722e742a58a47028e1732012c01f05ae058c2258061162a032c765807507a232d40198f3f1b6a328430e8d750162039460c8349050a38ec72187c71b16159c2af83750e1e25c469483e103da07bc5b48f1f1d4225a40d884d913e6009c0128215107a01a45618abd1e1e1d7c4f48b5315ea17b44d38ccb100619d442f82130f3611aa0d8cb15060201842eb803f0b6a22545b241a3994218746ba80b101ca30641a482851c76390c3e38d8b0ace157c1ba870f12e21a5469483e116d23c7c7508e8b0c52252c787868f0f362ad41df846b0eb60c0c5a940cd860229dc24780890199059630386fe80d308545b48b2300d215c43e2814e82c7112c0658ecb00ea32d40198f3f003e2c546da8ca10c3a35d405880e518320d241428e3b1c861f1c6c585670abe0dd438789711a520f845b48f1f1d42043c0be80550186013441c851709d621ec7878a730ebe27a45a98af50bda08dc4d38ccb13de06c2087c30103de152c4f982770d59032e03a83d1196a00cc79f801f162a36d4650861d1aea02c40728c1906920a1471d8e430f8e362c2b3855f06ea1c3c4b886951a522da478f8ea10e520c4431280cb0aba02542ed8449087a34ec57a8b530f22104c0b189c7136e3c3c16d86a10c020b3c1a085411e6e2d6c42b810f060a3aa474a8e8b09f20f2c569815882c710f404a83d11e3e3a8435b8f0f05b61a8430082cf0682150479b8b5b10ae041c7458e951d52043c18240cb962a032c41b8163138e119c154878c82c7032c414828f105e1d5441a8f0f00ea031c65a80331e7e007c58a8db5194218746ba80b101ca30641a482851c76390c3e38d8b0ace157c1ba870f12e21a541f081ef16d23c7c75085d705ae2724534896112ae29cc438863d0c76133431a87e9090e156457a8b530f22104c16d86a10c020b3c1a085411e6e2d6c1828ea91d2a3a2c55a876b11e623dc03e89cd07f212ac503415986560ccc1b680db024b2134322410f901a301437388c8820f0cac17a80cd86da21345b240cb962a0c440308b690bae033447d87250196271c233850d0742146c5a087e90eee29cc0dd87af100e2c5a065c033019618444b08b088197007c16b85d700c2033447d8abd0e4a031c58a87290066041c065857d0742146c5a0863d14e606ec0b140cb803e0b5c03080cd0e4a175c47d8b15062201d401983e103de2da4065817d139a10944f9800114e6143423581611442084c3fd85888197031c39483e116d2043c000854b00aa20e443d888114e6032a087cabd07c2175c147820f14d203d45418a7302921df40d681b1037a05944d384a1162d041e2eb89c90dae25b454881a300aa2c5c41c87e90c75033658a872916d2031c019801f07c207bc3b5854b139a085402a846710720b5c43d888114e6032c4b08b088197))) (q (q (ReplayFast.packedGroup 6 0x3c3c16d8b5b13ce3a5c7548d290ace362c5b4831102d6189434f8021106e0ccc2228e8b097217dc29f8f1310323c8c5228f330bf6145c00b81c105e5020e765827f1e2620647918a451e6617ec7978f311482116c29180d680ab01d478f8db5162a079c650861d1aea02c40728c19003e156c7278e3b0ef60dd43418b43072607bc0f68349050a1a540308f0f1c861f7420982db1a5201a465a848107da175c0bf8ea10ace362c5b4805509020fb46da8a3510ae3b2c171831102d6031c1288b53172e121c25484990bda08740f8405596b6028c4f380d501ba1edc21e8f37148a3ccc7918f1300aa1edc112848107da362c2f689db038208442f4808319963324094812b09020fb4188816b018e09445cb8487043a196a041cecb13d63aa474a8e8b0db613e449c826915a6106c38281490e3a169a02acb5305c63a5c13f8ea91d960c440b580c704a22e5c3d484870952126402a821d1d16308c2fb8082814701d478f8db5162a079c650861d1aea02c40728c19003e156c7278e3b0ef60dd43418b43072607bc0f68349050a1a540308f0f1c861f7420982db1a5201a465a848107da0f842b38b6916b6279c0518db5162a079c650861d1aea02c40728c19003e156c7278e3b0ef60dd43418b43072607bc0f68349050a1a540308f0f1c861f7420982db00ea3c7c5ad89e71a5201a465a848107da0f842eb817f1d42159c6c58b6901a6037c3dc84b90a4617b45a982e31d2e3aa404185f71d160c0436d84f300aa2ad45698ecb0f561ebc13f85db0ff6201c3958f1308ce20647918a25148a3ccc79780f3147e018a051c46914aa29cc52880cb16a60b8c0518e8b060213cc02a8ecb04fe3c4c40c8f23148a3ccc21e8ab1088a23b44f280cc8147007c2348a5714e62c541a482850fba01841f68f0f07c23a840f681ef16d217dc0518ea10bee3a54754827f0a7e3b2c25c816b04a22bec22240a39e2620647918a451e6617ec21e8445014620dc765802102d60942065cd8b194217b46658cc90a3e148c16b8475159605ea041c2370a7e3c4c40c8f23148a3ccc2fd85170bf2072476580c710661c8c4ea40759b6a2c540f38ca10c3a35d405880e51832007c2ad8e4f1c761dec1ba868316860e4c0f781ed06920a1434a80611e1e390c3ee841305b634a40348cb51d42159c6c58b690d5e0e347458e951d52020c58a8b69003e079c0f781ed00c21abc745838d1b6a328430e8d750162039460c855b1c9e38ec3bd83750d062d0c1c98349050a1a547878e430fba104c16d8d2900d232d424083ed0bae05fc750856702ee08dc2528ecb146a1a8c03a80d5044a1edc0658237162a142c2eb81e71b1635d40f68b69194217b44ed81c1098e084413a843f0366098c563890b085e0c7c0a480c3106616da065cb5305c617dc13f8f13131620645228f330bfa17e475a880d0b0230143548263158e242c18f8347068a030c0154075803e2c540f381ef03da01847878069196a0d24694838d16d21abc7458ea1050a1f7474a8ea902ee3b2c71d8e4f1b6a328430e8d750162039460c8b431c86104c51a855b0ef60dd434183930d2a0b6c3518075094a08dc1f0817f0ace362c2348a7314ae021478980cb13b6147c0e185a31361032e2f68b5305c617dc051854c810734ec57a8b5305c6215c2fb86a3019612041f6817f062205ac06384f50c4a2e5c34f87a9006e020c15f40cb9d9609fc03a8f13131620645228f330bfa17e440686e70fc6090a051c8b5134217e451887fb0ab1021658a81e70ace362c6ba8db5003e328413f89eb05c612e45a9851f0bd901d67508b1503ce159c6c58d7516d236d400f8ca101ba034c06f84b90a4627ac2f68f1316a6262c40c82e30ce101a600f8b1503ce12041f683e10bae05fc09b86071346136c40584ff00d21fcc03a80c7150a0cec35d80a3070e11ac0ef40759346181c3208aa114ba29545308603047e0cf434881490ba611a2034cb1503ce2da400f878515ae1434042406187c2175c5618a79149607ec40d87850d821e0c2be862f115e1fa434b823f148e25142c48ae50a710156240817f02d6031c1d2839d0d3e1ea432d4037887210dc2dd403383362402012c3331d15007e328801f03ce2c5200fc01f004a26d41dc828f085a119c144801f162a175c0128583006626d41dc828f085a119c1f088d503da2da4524811b160a29a45728a73006e255442584b6806f1dd431e87e90cf2155a019c01f162a26d401283b9051e175c0b2856b0b0613ac0f68a49006600dc00f89b515a2009458a8a490bae05942c184eb07720a3c2b58033085a2e7c42680d301aa1ca4184825d06662c1c0848aa30a9500de4da8ad107720a3c2168b9f07c2235458a80d512562494489839715721eac4b58615076a1fec5908391049a29cc15589ff160d00ce27c828f03da2da42c180030bae0f9c1de818f07ba08540be805513de083c23387a9067625d441380f5043a0f5c1e288511625009e563890a804b007c58a803711aa26d42eb82f7004e271c01283ad15a22714233828f127a130410a854b00662b4427c82ff0ed609841e0891b01b62d2c1c8403397ce1bec3d583cd124e25a2013c2f7162a00945be8ad1108624ac299402587a207b45b488d50bae1abc3078be700462b1c4858359063e0154061810514ca08f43e086fb0cea) (ReplayFast.packedGroup 6 0x7a200fc651003e00b40128b1503ce1d5c40387fb10962b4412485e300c2009458a81e715a200b41248095003e1d5c402823d018e151401d801f162a079c01680250eae2b44124872b124e116201dc8af115a079c56882490bc61d5c3fd880701c203742eb83b9162e11ac14784e5007501864cd8ab5098611ac23380d111c216c451480730876219c51e8ae108ad014e41b851c8077167c399402d803e009436f8025162a079c568893c804b007c2ad8e4f1b6a38ec650861d162a35d43bd83750d06079c05880e518322d0c1c985671b162da40128f3f005a34ec27b81451c861f7434a8413007638ec00f8e4f1b6a2c540f38ca10c3a35d405880e518322d0c01684f7028a1f7472184130ab61dec1ba868307261a5469d85d7004a3cfc75085671b162da4188806901aa03743ce8565087a34a42a488cd16a60b8c74b88571d520c1c0308f1f0a161abc4858e8b158e014c2fb815708aa14fc56f87e90fe213744058b1880c338ec00f8e4f1b6a2c540f38ca10c3a35d405880e518322d0c27b81450fba390c209855b0ef60dd434183930d2a0c1c5b486a10c0201841678f0f0ec101a658a83111c76007c7278db503ce328430e8d750162039460c8b43005a13dc0a287dd1c86104c2ad877b06ea1a0c1c986951a76009479f8ea10ace362c5b4806106923c3c69482db156e32d457a8b5305c63a5c42b8ea908aa01a469d8ea1162a079c2b38d8b1aea36d400f855b1c9e38ec6508f2f1e62290422d852317da0be2034c6a30c020b3c1a085411e6e2d6c78f86af12163a2c56385f70a7e3ad42c084b905be2fb4384403b9d960f840308a35060e2c341a4803b08aa2b946948f1f04fe152435782e31d162d4c57188cd00ab1e7455b40538bae2c545b48a791496206c12a8407082e017431786330dca06b201dce3b003e393c6da8b1503ce328430e8d750162039460c8b4309ee05143ee8e430826156c3bd83750d060e4c34a8a35060e34ec2b38d8b16d2015413f82e316a600ec2eb801f1d42156c7278db51c76328430e8b151aea1dec1ba868303ce02c40728c1916860e4c5b487ed05ba200450b835f0fa6122447b8b60807734a457a8549196a233440286bb062d00b60128f3f003e3a842ad8e4f1b6a38ec650861d162a35d43bd83750d06079c05880e518322d0c1c985671b162da440780611e1e00b476583491a520a1472187dd0d2a104c3478a3508aa09fc1718b53119a2ad401d80d501ba089421e8a031e3e1abc7458e951d5227ac2f481c105a232d426d89a3070e11aa01dc01f162a2da40f38061004a3cfc0168ecb1e1e36d4650861d1aea02c40728c190ab6393c71d877b06ea1a0c5a1839306920a1434a868f0fba390c2098a3508aa34a42eb8ea100a63c7c3578e8b1d2a3aa44f58085007612e2029c02d004a007c6508b151aea079c1a48d290ace36d414287dd1d962da40308f3f1e1e187405880e51832156c7278e3b0ef60dd43418b4307261a543478e43082628d422a827f05c62d4c5868ae50cf60f840b98ea114060c0c15788b112aa1c4a01dc165196900b658a801f06920a140168b15018e121c10e8b69046e20cc0b98217079201842eb81ed03de08943db8a0102ae16dc563814905b20c2c3cd84c1041e118c26d855d024202543758773154a04ac02989f30502111c0df402d8fba38ec00f8e4f1b6a2c540f38ca10c3a35d405880e518322d0c1a482851c86104c694802d1e3e2da411b80c710660f2403081730bae009479f8075162a031c5b48237106600ec65a8e3b003e393c6da8b1503ce328430e8d750162039460c8b4306920a1472184131a5200b478f8b69046e031c41983c900c23c3c0b985d7004a3cfc01d8069003e156c7278db51c76328430e8b151aea1dec1ba868303ce02c40728c1916860e4c75088a30c9a0b6c5b48237018e20cc2b38d8b01a6037c2b6852311ea17b45a982e310ae2d6c4f38601059e0d042a08f370a2e013c5528239012a1184316899c80eb3a2c01d8cb500d2007c2ad8e4f1b6a38ec650861d162a35d43bd83750d06079c05880e518322d0c1c98ea11146193478782db0ace362c5b480d301be12e4424876280d30cbc034877501f22564450406988d229cc54183e10bae084c4d886c3000a0e642d189a1132e162c4ba877113c100ee00f89a30c0e1b1c42c402d962a031c243821d16d208dc4198311003e01840b985d703da142c1e9890b158e15c40ab878108d20cbc1aa814915062a0401d820101d21c8c016848c80ab11541d584bd145d0096750801f0ab6393c6da8e3b1942187458a8d750ef60dd434181e70162039460c8b430726159c6c581ed03de2da40bf80611e1e12040348cb5069234a41428e430fba1a5420982db00ea3c7c02a8d3b15ea2d4c1718e9710ae3aa45ad89e70106035406e82250f3a10f479b8a451e663c8c78982f904fe070476585e9062205ac312853f0d3e17dc01280208107007c58a81e706920a143ee8e3b1c9e36d4650861d1aea02c40728c191686390c2098ea10ace01a465a8d8b00aa2bd45a982e310ae156c3bd83750d060e4c34a80611e1e0b6c03a8f1f16b6279c69d8d29090205fc5b48083003e2c540f781ed03ce0d2414287dd1c76393c6da8ca10c3a35d405880e518322d0c72184131d42215c2ad877b06ea1a0c1c9869500c2)) (q (ReplayFast.packedGroup 6 0x945ad89eb13ce024e75a8eb7101a06ec4a482cf011f2b6c0fd4019996a34a40768e4f1d16328469d8af50696055451a802b004a3aa428089eb0bee3ad40bb89490382147c00c85e8810304b42eb89b71586041c38d84c110aa18a446e823f01fa0a3c2cf859315c2253c53487871142062c1368a9504261e0c3f489e309e1004658a81e6801b2c5400688df003e237446d895312ba089c03f8467113a085442680110a9500ae7278972804b3c3c120400d80662c540f380c70a5a328469482c50bae36d400f83110792024c5638ac315822af4787849112163c7c00689c7138a270c28685b5172e13040f681ef028a35d42838165053e0e6c1d480d1020a00940f6801f03de0a7c29683110a1a124456383c9018e27bc3bb854b0f56097c2778727012a036c033884d00562aec10840258ba218fc2c58121025a009475082650a5e0de2012c02502ea05cc01d81c70a9606ac393874e804b328469482c50c3a197c0728c191d160e2c2b38d8b1c9e32d4012400d962a14b41888093158e2b0c4858f1f1e1e2af456080330792007c6da8ca11a520b1430e865f03ce039460c85671b16031c7278cb50bae3a2c2a88ea103da07bc0a2829f071635d41cd808f003e0f2418880c70a5a07b40f7829f07360ea42a88491047a08b411d823703fa07cc062816115a614344f98081007a003415284e3035e03ec17383350775023e0988033162a079c2968311121615447508e8b1942187469482c50cbe18240728db5183204dc1c581ad1e1e159c6c580c71c9e32d42eb80d501a6000c45c87eb0a3e17b45a98bfd17ea3aa432582db011e34ec41988270eea2564389408f803e12447878b150a5a393c6948db5194205dc2fb883f04820be429f82c10bd22bfc15e88b5011e051c033847312b213340d3413185ae04c40be82a513de05444b089590c1a227442389c882a305d4012863e826307bc296854b13e613bc2868c06825b268430a41058a5a007c0ea877504be27bc2a540d1957a2b042eb801f047a08b411b81fd0f5e234406287b50eee1d54114863f108211f450f88a712fa204a012cd3b15ea0c847458ca10c3a0b1432f860901ca306409b81ad1c9e007c09084bf09be32d47458bf51d52192c16d86a103760b3c1a081c316b60c1441f8581180a17dc49d81c1004903162cc81510e5e2564099871281272c54019801f07920c440f380c70a5a175c42e88fb031a024c2eb88ff179624541bc859906520922049c0d1138e27144db89c3098212440f681ef053e0e6c1d480c5003e12442eb818d11fe08f411d823703fa04e40a8875504261ec43d78263044a02545698092818b07543aa8a950f061fcc4f781490676031420d86e5109a1344096895715d61c44082412d803e21cc53340d1962a007c1e4831103ce031c29685d703da07bc14f816507360ea40f28ae115ca255c4b0812d0bae063447f801f047a08b411d823703fa04e4098809501a22b4c28581bf0fbe1c140b082290966166439740d1839a03441b541318b8215741098599137e2fea096c2430e2604c409642438bae063447d801f152a1fcc19d88730849079600f85d711f621cc53641d58a5a007c2cc87750fe627bc419833b018a1b94426873302661c5a0a8c8c3121e0542082c10506ca168c426889c839b0dac1b28389109a07343aa874303aa098a0e6c599188e1c5a019c0331629052e74589eb0296393c567418b908215ba019c0330da21fb44d486070bea202c0ac84630ba201cc233823f041e29a440b86f509961d6436440338066236c2d08063803e12442fa828f0c0e20143968739039a05cc0a8866d0cd6062c0318a688317202c2eb81e5162e03a42c584d50ee2098a0a8c4630c7a1fcc50240638daa119a019c1e700660ebc17b89d100c605443cd828e82a3181c3bc831113a22b842d0880b075e20142eb872d0e721d1c3a2815f02a219b44308b1710b623fc0c583df128e17fa0a8c4630fe60542031cae10b42202c30388050bae181414785970e8e1d140c58abd00c508d63488542831724a456e820e80670ebc2eb85a10a4208d41098841168a062c01942358b42181c4028865046a11bc5a24241931a279c0dd82cf0682070c0e8838d1e3e1fda11ac6690b2a18f40918738844f23744ae89c8842f08fc3e642078ab627c2100c55b030107ee0e18340802300440098c3483e3090428983d283d32414262893483bf3ce42ec41d19e722aba0e7cf390a09072679b85d883873cdc55741bd9e2617f20ddcf3f0c0106ce1c9864c83631a1432641ad87d619320d1c3930d0d063e342868883032dd474b417785da232a0b2c39f11490266292809882c71204577400f87060602006c00f00190026572800882b329fc166415789e62c5209bc2f10a6d04be18e8536813308ec04c4127818e047614f83a2823709ac27c849113ae00bc186410f8aea164414a40cb8fda175c46f88db11ba1a3406541098b1626ba083cac311b620b207ec28f17b9022e045802f0b7903ce6ba8ca11a520b146bf82e881bf152c10a84d281af23e4251898681a3122c61040cb8f021e8434984c08163048c35e40a3818e03245de40858a6214b425d4083898201ca03ac9db15b101ce2bd86ec80d31cf43a0881c80c30adc57c8212809f030c509403b809e049a016c7ed0b0e0dc2012cd8b0ace) (ReplayFast.packedGroup 6 0x288a007c00d0ace016c65a8d751b6a328430e8d29058a197c24e8c1900220b440218e4f108a36d465080fd16a6003c6c58c4480872c7c7878ea1089604bc727884502121fd478f868f146a2d6c07389e704421ee40dd80ed0682070c0e88f2f1e6216943fb845b13d63aa400f8043002e34a465082d11aea12440f38d8b03d62d4c5fe820102ee34ec0b986a90f6625dc3f985b681cf1fd478f8b5b13ce06ec076834103863cbc7988adb1486138445a83d50199018e006801f0a5a049c0f7401180221ad461b871b156a05043c740118e3626dc35a8c3700222ba443c80e68023175c35a8c37136e04b400687f50602004457080c700c62b4c4c784e906f60fcc06f88dd148d04262ad81a281fb393c5fe8206818f26dc4d98a2514ea265c45d871280c7288c3298a2b145a29d43d6820908f9004635a89b7001a007c00880fd018e086408e81ec80b7042c03187ed0c0e007c5648113162a016c064811f08ce08642e581ed006a061414e81090c75047e00680630fda047c4d187f5100a16845438841026222a2085c10b00c504c60ce8a22823f181c36c410b900a1b4440a852105c1018e00f8b1500c600bc01a406393460e1c2d0806281f7201418082190bc2144430c40f38ede1a8451a8b5b0376070c1a080ed859e2ba40e540eb93060a42073cae90a5a2a72064c3f3062a0a5a062c18f15fa06c2049c83f16b6090435280930a7d01ce79989950bf500ce4d484c100e627d2006c00d0da226a406288dd00650316062800d0fda0cfa062c00d0d9e1e6c4fa40899e1e0c1401286a313d606ec76582cf06220d044858a71038502060da85b6806700cc039823e80fb175c46e88ff031a1fb42eb80750d321edc3c540758c1a0534189403b95a208f42b5899e801b007c58a800d005e00d60f681ef0b7900ce4ad861103490066423889717f5004606089c8801b2c5400680110a622c32008c00d025a159c7658b151942187469482c50cbe18240198cb51d1636d40088d8b01ca306409b80811e1e05141c58d750032237c46a8ea1035a1a3c01a8ac715822af4472890b1d6e3c7c3b78a35004a2d6c4f589e71d5206ec01582cf16a60d042f68a0d038500d60408f0f001a3b2c6da8ca11a520b1430e865f0022039460c8e8b162a05141c58609026e006446a8ea1035a1a3c46e8d751b16159c0198cb50bae01f46da8033196a003476585670022362c0408b15194234a416281450c3a197c0728c191d160e2c6ba801911aa3a847878609026e06b4347808902e600ec0408f0f001a3b2c6da8ca11a520b1430e865f0022039460c8e8b162a05141c58609026e006446a8ea1035a1a3c46e88db051e35d400f84911b16159c0198cb5046e07f40f9864f15ea167c03f8b53047e119c235894f0a8629a40a4803500e900ee46e88db051e007c24885d7007636d458a8ca11a520b140a28d751d4202240b981ed003e124474581f7017a1ecc0e285e90ede28d401289eb1d5200ac5a985ed03d633244ed851f01ce03ac062403b90661e043c28149056a032441988d51d42237458a88df025a159c2eb8e8b15c2253c4ad803b0eea26fc419828f014100ee01d874304da13444c788a68193298c03f86d508cd01f675b88f90ede28d401289eb1d5200ac5a985ed1996332428f8675156a01f2044ce4f1a523a2c6508d3b15ea2d4c0158ea90c9628d401289eb0a023ad475b880d0bee252437387e302ed006658a8ca11a520b140a280810c3a197c304801101ca36d460c81371b16003409685671d9600cc2eb808901462b4425d884b06f226d44cd844309862b843d685a308ce09b42a883fb00461eac51d82b1158e00641ab890a81132c546ba8db5194234a4162861d0cbe00440728c191d1605141c580811e1e182409b8d8b001a04b42b38ecb006632d42eb801f1d4206b434780ed15822af407980ed15822b1c6da8033001a3b2c2b380111b16328469482c50c3a197c0728c190c1204dc0408b15028a3a8400c8173046e3c3c745838b035a1a3c6ba801f092204b465a85d7019223c419d88330f52087401d860d0c22119c2e484c108d60a3c4e4854314d225540a482b501f612441f381f1083a110404483c3023e042a07dc07516a617b42918667161d03ce75b89010ede28d401289eb1d5200ac5a985ed1996332428f88030cfe19d455a882f10ea01f43aa852306e21e8c51b877d0b4d01d6745802b1d52192c51a802513d6052c602822b0e2500ee7878b15196a007c65087750c7e00ec31a8c050ede28d401286a313d606ec75482cf00560d045a981c30bda2d6c78f83e700e903b60198db5001a3b2c2b380111b16328469482c50c3a197c0728c190c1204dc0408b15028a3a8400c82371e1e3a2c1c581ad0d1e32d42eb88ff031a03244198c2b152a209c3ba8b890e261844423895508ce0a3c53140c982e63a8458a8d75194234a4162814503da007c2488ecb1d1636d406481f7017a25a43d981c507aa17a43b78a35004a27ac754802b16a617b40f589db0a3e039c062c2110e8609c44dc40199e1e3a2c1c581ad0d1e35d47278b151a5232d400f8ca11a76031457a8f1f16a60f9c0158ea90c9628d401289eb0a023ad475b85810bee250c5f6817700322b1c03a40c59a52328469d85491e1e3a2c6ba80f315ea0e2c5a981ad00561a3c754864b146a)))) (q (q (ReplayFast.packedGroup 6 0x103410d8b1509d2007c56980ad041a1cd409e86f70e6d01ce29a8ae714c229545708ae514ba028c52e8a6115ce14d4206807700e61612051c17f0436028c20680ad041a23045798705035e2b2c33b40a3890205fc10d840d0d7202b4196856b0c9e0834287859f0e6a1ee409e87b11596176c10780f50292246415980470e9a115a041c7b902fe086c10681ef03da1ec409e82ab012a2b4c05588c480fb20dc4178381042602d411e810080ef208411e832c80eb20c448240738f7205fc10d86b9015a0cb4327820d0b3e1ec42ed89f480db01cc41788d9047e01b2039c2130e0e1c62036c96f0e4900de787803680c70bfc2f24061881a086c2c680ad0419015e3fd838e80ab34ec482880900aa32d2027c249064d00864028a8d134613fc61985e10f61007e0be84f9092e06540cb841b04c2152a00cc3ad15a22ba410687050f4e1d940b0879f1256178c5268b9f143e0664547400f84362c5420687f5100a28cc2d08a5b0e5e003c420801901f62efc01c8061035d003e4d185a1100a2d1425b8a231156057c18c400d962a003c00f800d005e05fc14d852b0042152a007c00f0146212c006801f009e007c00682a302fe14ac0078379054a00842a5404f897623541bc802d1336298452e89690b461664261860d03062b441228a29033a084c11a820f0002152a01bc1bd03be22241a08073039d00ce72788450211008600683ef003d003e58a800d003e003c15382a10a95003e007800d003e12140c4869f0042097c027854a801f00342958037003e015c0318ac700662b4c5c2850b001e09ac2858b8515a61b443f6873f00d900ce01b8063001a0fb42748ac7003e00341f681ef03da0c943f685d7019612bc2d98315063e26243b4883700662402036c01f001a07bc0f6832507da1da403a8988801f007c00683ed03de07b419286d10fda175c257800f00ea152c4c48769106e26a40368033120101d62eb801f001a11fc12f84231732095c3dc81248067085401985d70fda01d41b881710336162c59289ae8067119c2e4803280c7007c00686d10fda01dc03182b90f02175a03bc00d07da1b4427487ed0bae032c007856280c71fb403e85d7001e018c3f685d70a162b4c0bd8a9480db236c041823e80c7270c019405788ca00de00f8037019200bc2a540378ca200da01ec53b005500de00f8037001a05fc295848500ae007c01b800d025a00f42858ad302fe0c04295871b0c361f244268847098213640f781ed064a1acc2a580bd042a222c2e589d913be281c3c087b90fe2031a02bc3ed09f209ac59381ef064a1da201ec037001a0c04295844c806f1944006817f03ce14ac00f8485006e2b4c28583ed03de07b419289cf0ed2097c133854b017a085401e8191135e168c031806d0c1a119c549817b108e130414785431606015c399406d957a2b0400f800d0a5605fc1f681ef03da0c943b4825f0a9600f44d785a3017a1ea410a8b850a0e140c03689c514ba297c11f8a9d0e5a18943fd88d1045214e2036c01f001a14ac0bf83ed03de07b4192876904be152c01e89af0b46064410a80bd106e142c5c285070a062b4c2eb8a93109a211c0368a610dba0a3c2938a9d047e09ec31280d1020a240404a861280db05ec5128abd158204b42eb864f0e5a1ccc24a89ef0ff602c448484631026084c58b847d157d018e006817f0bae14ac00f84850cca281c07488db11ba1ee45cf828f10821d2202bc1d317d500de096800d02fe175c295801f090a00dc006817f0bae079c295801f090a041c56181ef03da01b403189ce806f0fb40f781ed064a273c3b4883704be152c05e8215007a26bc2d1803711be135c332890115822af402b860d08ce172414784c1151e11ac39985430ff625dc3a98b1708fa16241ca40578622237c3e685a3003e00340c8803d07da04b40bf85d70a561214459896914ba29841ea899700ae193c39987fb13de02c458b84630ea604844ea8077036900de00f800d0a5605fc1f681ef03da0c943b4825f0a9600f44d785a3042a20dc24289cf0bae16cc563803f082a236c46e81a7051e2a3c233846b0fe6003c3c280d7006e06d2031c66511be018a036cac30bae1afc0f681ef0e3613044db800d02fe14ac00f848507fe0fdc20080bd01be01ac01e88dd0b8a30ac074891f0fe6083448740639586175c35f81070e36130400680070cca20dc46e823f01be0a3c036810f01ae16ea02dc1e90d55010e3b7864b1d6a3adc4068ea912921b9c29e8bf4801b1944006400f81f202c4399400d801e2c544da801f001a119c10a8035005b266c249400d801a003c3fa8550801f003c3678043005a119a021c00f0da226f2008c7b90eaa2104322400f962a003c00f802f0069003e142800d0fea3c7c27c801f092209ac72782d50602328430e8d29058a197c02d8cb508963a842b38db51aea12740978c19108a04240088f0f13ae018c765868f001e332c66489db0a3e07040958675025210f435081bb01da0d040e18b5b146a2c7c07e8b53161a2ba40f38d8b15ea07bc02189c707962d44033844f037d010e0b983e10bae332c6648129025619fc33e851f025a1fd400f849105aa0c040218ad30a0e140c0df817b038e08a43aa8b1704c5010e0b982370bae3324665867f0cfa07043fa801f0922186401e80c313de03dc553898f1636) (q (ReplayFast.packedGroup 6 0x2c54007801900662c5400780a907821fd200cc4c31336142400c807f0bc61eaa03fc99b005a260403f846711c210ec04f4019815a14ac04c8019066d02a610d840d015a2b4427c852b014e02a41968481013202c41d6854b047a07bc06182610f321e7c386807a814f14ac1f289ca80c7266c46a896a806700cc58a81e68067003c5868063081a00cc37087ff0e5a168c58a83ed09d22b4c28881ff0e0a04f404a81a88067018c2ad8e4f1c76103469d85671b16002c6da83750d0602b43fa8f1f08963a840078ecb162a0c042958033162a14ac056800f14f22aac372821b041a206c3d78ad30db500ce787844d15a603e46ba8cb5098a241406982cb0e1600cc408868f13e22c7c51a8b5b0d4a086c0bf820d153e1c1409e87bd01ee029c0e486e703960d045548f330fee27ac754818105c616145048b5280c7003c0318b0c81f3201456985110bc2195432c865d151e05a44b1406380c602a207bcf2f071a2b6c2708c030a3203d6053897b129900a60148a6481e3103469d807280a30144446400f801e2c540f3405d906a2b0c53c805d01aa1b74051c6e3014503a61068756816329e410d89b7084a10344db836915a202b4061820d0d4d003e00780b101ab26dc25a40b1801e1c6c53c80b1158620d40a1851b047d02c60078a7901621b940bf851481631fd400780b1003e03a406a800f00ba02c400f882b051e086407340e9815a037e58a8301043608340f780df136e29e40b0870081cf2c54180821b13ba1f2406fcad309d21864203840906e503563fa8a5d14c2103410d801f015a08340cf8ad30db503463fa89b7158613a456987c91366277c0a940cd906a1c04486881f0a12175446b813f0f6102c624f8b1503ce10340078ae115ca1b44264871b0162033406840d3920a0512068cb15092e1fd42748c4315a6084c3aa87ab144a015c09f813b145628b41ed835b08fa16a2066c9b7001d02c65458ac3106a06e2051c23f0285026610d817f041a1d5a039cdb5183235d44bf403180a2103a00fc5311629003e0078b1503cd004e4148142801f003c5de80ad00262c545738ad10772086c06189b5156a130423386910a85003e750801301ba035421e840d0f3a1edc11280731c7634ec2b38d8b00162b9c6da8375162a2b945708ae91e1e3b2c0188d75081a34ec009879d00e62ba457080991a52093c40487f51e3e112c75080dd01aa10f42ad8e3b0ace362c0058ae71b6a0dd47878ecb0516039460c870f0e3e2cbc38581a30d1e1a840dd82cf0682070c5ad8a350ede27c440889831c9e2d4c00f88cd0dca1e5c0078cb480633a2c0298d290436093c6ba88090516039438f8c19165e1c3c4f681ad0d1e028c37286dd0dc6296c11f86b9015a0a3c10685f5153e0ecc65a8ad31596025409a879712d223341ea899716a61e8c075872f1d52168c32587cf021a135c0188c050111028e2b38d3b0f3a093c404871f165e3a8471d8ecb016223345a980eb1d52192c51a802513d6154c2588a73115e28dc2d740538da2102c4d4873b0bd6015c4e18a3d146e27e42cf847d13ea014a04cc6d1081626a439d85eb00ae270c51e8a3713f2167c23e846b00a708fc4b481350491004e02980ad13362354122884b0dbe12dc287821314a620bc009821e80a71034574821b00a61b945298a5b0d7202b4147820d013a032a029c0a300e62b9c6da8d8b081a34ec5468cb500b6039460c8d7515c22b940648e3b1a76159c0058ae71b6a0dd43878a8d196a24147458ea10ab62c545748f0f1d961c7c597870b13da06cc347805315ca2b8402b85850baa1c543f688af115a2a9a029cd290f2e1dbc51a802513d63aa45fa80eb10222d4c72788cd07a235346a780170fd61d743a6875303ba145c2eb86a303760b3c1a081c316b63c7c1f382830a16026402082210b1224ec263805311be10ac4c9837d1241032e197850f10fa166458540539202014c47f40418d3a1b9c4178c150082237c39240c98aa603c425c40a380e62b9c6da8ae515c22ba476580a30da2296c69486b91aea0a3c2fa80c8814701cc5748ae715c22b942068db51d962a340658b151502125c05140cb9a5235d4064c40d1a7632d43cb890504462c5418085671b1638ec38f8b2f019a20444c18e4f16a60f444668d4d1a9e005c00e875d03ba0ce40648221127609cc2dd85070a0606fc1d880ca819311a406486e6819b3c3c2258ea10ab638ec2068d3b0ace362c0058375196a016c48280e518321c3c38f8b2f0e16068c3478797015a1fd478f8b1513e22c7c51a802516b627ac4f38ea903760604167834103863cbc7988a4108ba116c5f68323119a2d4c171863507a2033406987b90a2e01442078a65029e02542d540cd88d2032456d40cb85de0462064ca4d0199031e27e8af71299030e3728232817b36d45978d750e3d02d654089a900d90066568893c8027103417b83d115a2086c58a84f90fea0c0400c817d0a96004c1f9826103fa186406d893d06c6253438685a3130a084c3998b3b024604cc4dd40b19a761e5c65a869b0156198430382350f75007e58a87f5081a089400f80b1138e0fd41f98a69095a2a0c11e87f90b821cd45698095141607f40ed40b1844a2c5420684e903da2b4c12487d7012a08f42568277015a0f444dc81110671007e00f8060815717d434d84668147) (ReplayFast.packedGroup 6 0xb60038b1503da07bc14f8a9a80532c540f3401f828e120a00bc7b9027a22f43d88ad310d100562d185a10fa1003e0ed8210800f1944007801f002a001c321400f802e1fd40038015136e139c056821b0dca0834206800f0052011410d8015002e01ac1e781af0812243c3aa80d08053001c31b80148043103431185a1102a2014014872f0bc204cc01e8090802b2c540078491002e13e413589d7008a086c1db80ad00f2005408d802f03de152c14e89f304de0bac4734015802e2c540f380150fea007200acb15001e124400b84f904d6275c2068037009e2b84572802d00a6008400a84ad0069014e0078b15000e005c027840d092209ac00f802d006e07bc1db8045043602b403c8ae515c21fd41808ab500a6007c18084f9138e296c4e189c50796119c06d8067098208fc569827b0b8a25a404a8c2907aa287c42688931372193c4d540538d72014c0078017076e011410d80ad00f210343fa8b150602124437286dd051e08340d78065047e130413d890f12d202540b083d515a6012c30c405394d229cc4378053126e015c0a485430281015e0be8937041a06bc0a487350a860f6410784c10b89014e58a84f90c3201ec5698a25033e28fc61487fb08fa2afc5904035802a02cc2488045043609ac1db81ef006a07f414e804d09c60b0c17287ee809f001c586403d962a079a01bc0170fea2c54180800f092213e41358007081a00dc00f85d70fda1b4439f803d138e0f2c06d8b9915a6004201eca690df21bf40408734806f1b4453186cf0182119a016cb1503cd00ae617828e802f001c00b86b50056109c147402b936e139a00bc017081a2a340ec86e3042d00a654689a31865005e0148b15010a005a014c017001e00a403180ad005a0de4261859915a2002410d8b15136a175c25d8bbd08ce2b84318862b10a609b40ce862102b603a43bf817d00c100a658a81e7001e00740178034803b2b4401683790aa2212c23385990bc6013c4714017802e007c0038b0c802f103465a89051a76003c58a80531aea36d40bc80170116159c10d81e71b1602f40038d290f2e02b4022801d16a623343ce87eb005223742ae860d0bb625a437389b107aa00da014cb15156a175c3f5879d0a160f9c24884670d72083c147854314d205244378873126e1554030831f1276035c02c401d9e1e3b2c7508e8b196a241469d805b093a2c54045812f18320e2c0d6868f092200ac754868b146a00944f5880d0b020f8455a801d043223742ae860d012a25a41ea8187126e05f40a3841f005217a200ec12d08ce1ae4107828f046a032200bc007002e007c5864017881a001c69d80531a5232d43cb805b120a003c2b38db5162a079c0fc8d8b01ca02f460c82991aea005c0178034802f3a847878e8b1d960e2c0d6868f00ae00f478f8ea11e1e3b2c00b801d0fd6145c2f480f280af3c7c7878ecb1d521a2c51a80570049018e58a802f0069015e5ad89eb0d4a3ad475b880d0376252404780ec80a7001c2068b1503ce05644d484c91502102c02989c30d9e161c0a084c108ce17143054007962a079c02b806311ba236c4ad8b15001e103405680070afe29742f94063881a2c5402b8a5d14aa2984007879b00c613244d48587093e29ac26085c70c15018e1f6847f0a5605e4022817f065a193c0f785a3064a273c03689ac80af2c540f3800f162a018c02b88dd11b610340568007162a27d410a803480af10340078b1500c602b4003823111ba236c02b895111ba236c2bf89f480af259c04d86cb025a27d402b80ef0bba228439989fb02de283c45688af06620d6c0348b17045d001e46e88db07da11fc2958179043601140bf820d03de0c944e7800704be26b42d18bfa80db097c003406392ca02ec58a83ed001e11fc295840d00c625943cd89a90981018e0bc821b008a05fc10681ef064a273c3cd800704be26b42d1860d17f5018658a8ac712160c542a5400f8ca2003a02acaed09722b3438240438e02087a007cb1503ce003c58a40378b4613f200cce8b13da2044745876f0c9628e425c400f801e2c34206817f043614ac04c88db11ba0064056820d0d8a11aa00cc40d0032026446e88db051e003c0368f0f00c635d424080611a52093c71d8db51a76159c6c5800b06ea14ac0bf80f10e1e086c7508e8b1d9600dc00c809911ba236c007806300c21034147852b02fe086c05683d1041a020c5478735124601f4546889109fa2cdc0f140379c9e021c02a855b015a2a34096832d035a02f438f820d196a15ac327868f10221cd43cb84b90b3e2fd40ed8043047e119c7548517146a150c56a8a6f13d61a8c0a48a7d131a00dc0d382b30bf2011c3a685f707320b8c109875516a604f42c487b1119a2b2c09d87d908fa2a2204cc40d02fe086c295800f12ca02ec10680990b8204d43cd8193014a11aa04cc52b0032003c05d840d043605fc106896b12ca1204030809914ae29445398a7d0e6a1e6c09680b70ee21ec43d781351596064c23e833d0e9a240a04cc52b0176103410d817f041a1e6c06587b90f62176c0c989c5162101b65558ac3106a29e438d80d501450186206817f043614ac3688a8106c226a4030806d0f7202b4106835d0f62167c2ed846680ff29e406a80cc80c7003c031403382ce0d8200cc019085200ca00cc019162a079a00cc03315a2))) (q (q (ReplayFast.packedGroup 6 0x1c3c0f780b9047a126c1f9831104b6201410d820d0dca0aa441b80111d4232d4482814513da06b4412805d1e1e0f1c4a6893b172e09dc3fd8807012e004c268850710ba257c46e895d14ce1c842a38a7314fa34a42bc85590f2e1dbc46682db0011004e206800706de22f4009895f11ba25742a3857905be084a004cb5301d63aa4044845300a2145a000cb1503ce001c0028729127e103418881ef03da0f1c05382830a16242c563801d162a079c00380050e5224fc05c831112162b1c28583e70506029c0f78287078e086c206823d041a201440387fb0012126c4a686e5110e0d94000825b04f2025441b8015117a2ae4009895f11ba25741138a670a8e284450a89fd14e629f42bc87ab049a2c8410989410b59007600c888706ca025415d83b30f4e286c00d822712221e6414785cf007e20dc60e83fc8033079c46a8ad107721d5c3b28432802b089419180310421004e48881430e4a040c5398a7d09661cca004c005162a001c05c81e700121ca449f88d507ce0c440f78287043608f410687fb093605f413c88370e4a245448b87ab0f6e010c0308a7314fa13ea008cad1000e2c540028729015e235405c840d0e4a24bc499893100760044112831b049100460048043156629cc53e87990ff62c82002c6510009003e5698024800b2c540038311162a001c05c840d000a07bc014821b0dca0834368800f01ba038411287b70f821c142e08ad3012a0054267872f08f606bc01c802b13e6172c54b400f9c9e2c5400380b9081a00143688285001e38ec408855b00223a2c5fa8db51a7600a42b38d8b00161b9403982530a6e21144f880c500263c3c10d820d0dba1b8c00e823f1d42006475482db07920084096879b116a032c1478959132e295c5398a7d04f61dc404a87af15a60dac1b2884d113212e421e821301122b1c0db40218f36027414740118052103458a800701720014368800f0dca07bc10d820d06761b743718011025a08fc3cd828f013a22d40658959132e2a0c5398a7d04f61dc404a87af15a6008430c803900c9004e0118ac3001e29e400286dd0dc6109c11f828f01aa004a011c007001e02e458a800503de1b9436880290d5e039c06f4021874e02e41e486250042123c1b2804b00e2152a010c1e1109a03fa008c6df0f720fea007c007162a07bc0f6829f1535001658a8007062200a458a840d0436001c05c81ed03de00144e383e709b215441e48a8d001e08f40fe864f0e6a168c27e89f30ae6125c01c8a83035e01941ec87cf0f720122007c4ad07e500160168db50052362c2b3840d1a762c546ba828b0fc230640108e8b010e004471d8e4f1686002c1ba855b0d06001c03a8145102203145fa80231e1e00747508ea90d160b6c0078027005e32d401a843d006e10340038db50052362c2b380b9005a2c546ba801100423a2c0118f0f003a3a842ad8e4f1c7601d40a2881117ea3aa469d828b0fc23064043868b00160dd43418b43018a0b6c0078027005e32d401a83c90a16242c0128ac7000900de78f86a103760b3c1a081c316b60f8402a8304806b34ec3f5876d0b32255c4d087310e9600da012c2250e5a05742d180950f9d00167508e8b09721e4c10983051a52001401287970a7e17dc1718b53119a24ec2df866e805f16843964027801e001c014801100420f2458a801d0f721ec409e809515a6143401a836a801f001c2068029017200b4008802107922e5c58a81ef03da086c0bf882502d6120434f87a904762ab40468a8d0e5a1e6439a85a310d613f42a58727001e1ee42ea813d0a1a098a007c02702fe089403b800e804f02d41098377008e0e6200ec7fd0eae007401389c080470044010802d005201fa010c01100522c5420680070172008458a800703de07b4011816b1721008e00383a70d990086357802109d22b4c28883c90e5a1e6412c80f5012a1ebc09e85a30eaa2bfc5328841120e04541a78a1e8023008c0038029100a0f2458a81ed047a12b405c8825074e055c17e806f002208f400380b9104a2e42008c0970d5e13a427c8ad30a0e036c00e802f012a0d4412487ab06861ee400888b515fe254c4ac82930af22c22017c3c9110a091c01781168047393c0168e3b162a10340148805196a24140a288110ab63a2c5fa8d3b0ace362c0058db506ea1a0c6ba828b0fc230645a189f1018a08f400380b90792253410d820d02fa20943fd880717223c3c0118ea11d521a2c16d803d1c9e00b471d8b15081a00a44028cb5120a05144088d3b0ace362c0058db506ea156c3418d7505161f8460c8b4313e2031400380b9100e1fec11e882503da12b41e48b911e1e3a2c5fa821b041a05f40118ea11d521a2c16d850b04fa01842dd8035008200dc4ab895d000e02e4206802901422c5411e8825043608340be88070ff607b425683c900c209f4011850b0b7607bc0c38095036e1d543d58a11116e2ae45348a6303ea0d6a01ecf1f012617dc1718b53156a0f842eb803d12a625644ab80370a8e171c373403d9aea34ec050803d01ba12e41828b5b13ce06ec1678341038610c431a88ad0b8500f637386c3119a1594324403794ce179c5398a7d1a5215643cb8305119a02fc12040358f72017c2ea88bd12ba257c46e878314c6299c1a988710de1008e3fe801d11aa018421987b70bae008a017c4510645) (ReplayFast.packedGroup 5 0x33c11c841101b2107a004c009081a001c00280010dc2002c62280030f320f1c58a80b9002230740098ac7002a003c12c4015878e24442f882770a95004e370872d0b460f1c0f781ff0a9627cc4c882770b660d442f840118dc21cb4573880b0c3e0c3c055892d12da1f9456a86570a9d002e0048003081a000437088d5188a23f42b487990bbe27da004cb15000a001c49f872880071ffc000cb15000a001c20682870622079c0f787290002000c0058ac10022002c206800701722c5400283c70e5224fc18880030012079c0f781ed0436170412c809515a614344278497007205f443581af0b462c72008c01112a6237446d88e912fa0a3c54785a3117e27cc286813d0f5e2fc4126846701c62202008c00300022c540f38007000a1ca449f840d050e00440098725029e25bc5278bd70426040c397812313490046005840d000e2c5400283c70e5224fc18880030012079c0f7872d0f32168c45f854b13e609dc154850d106e1e9c09e8725012a084c4a189b8801710340038b15000a0f1c394893f000600240f381ef03da004446e88db151e168c45f800b162a079c2068007000a0f1c394893f0622000c00481ef0022237446d8a8f0b4622fc4f9854b055220dc00b8277051e1e6410982df0be100460018b1503ce001c05c800506221ca449f8287078e04e400886e50dc61b7400a818d0f2a173c52786d2802b004c39288fb002a103400886e50da2000c58a8007000a1ca449f8287043623ec08185cf0e5e00ac3a887d4802b173c109828f0056119c12c801b009a2b4c3f34013800e001458a81ef002630744f94013800e001458a81ef03da20dc1548c1d0415004658a81e7081a000c003800506221ca449f8139078e002400081ef03da1cb43cc85a3117e152c4f98277055220dc392800b042624440b681a106de2b4c50f400b8b82096404a8ad3109d00260f388d515a20ee41fd80190eca2ea45f34003962a0014003872903de0c441e380b9047a201424d894d07e6096c00a8007000a2c54394893f1d160a1c71d8db5081a34ec0f385671b16002c1ba8d750516039460c870f03de02e411e849b07e60c4412d88050436083437282a9106e00447508cb5120a05144f681ad104a017478783c7129a24ec5cb82770ff6201c04b8013158e2b0455e850d0b66141c004883700061f0c081824b04222a0c3998b37003d002625c876f05b600744ae87211a521e5c4668008803b1c945d48ac1000e0f1c05c801d06a204443a1401d86da02543d587550eee217c5628aa68027001c0028b150e5224fc74582871c7636d42068d3b03ce159c6c5800b06ea35d414580e51832)) (q (ReplayFast.packedGroup 2 0x2c52000c007162a0c44001840d00021b8458a80050436001c05c8ae700160f1c39680330b46003c00488db11ba103400086e10006001c0028ae70e6a00cc1e38b150172166c0558547040a058c156817f07da11e423b8149172e129c15981d71559003e0638c1d00262e2c05c88cf0e5207fc10187270552) (ReplayFast.packedGroup 0 0x3400380010a5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x448801820a40000a480402000000000000020008000000818200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x448801820a40000a480402000000000000020008000000818200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19 j20 j21 j22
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x448801820a40000a480402000000000000020008000000818200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 51, 52, 59, 87, 101, 157, 166, 175, 178, 181, 183, 202, 205, 207, 213, 219, 220, 231, 235, 238, 242] 0x448801820a40000a480402000000000000020008000000818200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j20.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 83 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 18) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 18 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j21.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j22.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 119 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j19.mp hpred)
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
    exact (j7.mp hpred)

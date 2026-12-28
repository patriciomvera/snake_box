import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b855) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16228448889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x110197) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61d439863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21a433865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13623445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbfd782ee)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xba16c2581b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433847) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043e879) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb6d66234)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8bd)) (.fork (leaf 0x1021842f851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee35c5b897)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e234467891)) (.fork (leaf 0xe21b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2444788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622a452889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ca1d432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3b472865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x102151) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1962ac45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0x10c16f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba16c2684b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f470881)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbbd702de)) (leaf 0x1161b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a632c61883)) (.fork (leaf 0xce19431823) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744d895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0xee1cc33857) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1da3ac568ab)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e635469853)) (.fork (leaf 0x1da1b43584d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcad8e240)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b819) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c17827)) (.fork (leaf 0x15229c52889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1822fc5789f)) (.fork (leaf 0xc217c2d857) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644b889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1d239434865)) (.fork (leaf 0x1622b45282d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c728a9)) (.fork (leaf 0x15623c45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11e80c)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744a815) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c63897)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x14622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19631461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3945a8a5)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x15e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x120810)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x720dc1a833)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1be2844f88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb4d62234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2d44e895)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca12422843) (leaf 0x15222414809)) (.fork (leaf 0x1662ac51883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13a2344580d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f80e)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c63857)) (.fork (leaf 0x1021c437831) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be3446784f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10b13f) (leaf 0x87)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xbdd742e6)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619431843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1b2354698c5)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121892)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21642b855) (leaf 0x122814))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a22c448889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10c147) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe619c31823) (leaf 0x129822))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43b839) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x134838))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19623445883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc0d7a2f2)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613425843) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d236464889)) (.fork (leaf 0xde19c31847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220430841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842e851) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2ec4f89b)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b21642b819) (leaf 0x123816))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a452889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3785f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11a804)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b45288d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc35863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12222408809)) (.fork (leaf 0x15629c51883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2444688b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4581300)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742d84d) (leaf 0x12589a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021c437869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x85)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c53867)) (.fork (leaf 0x15224444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbcd722e2)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcbd9031e)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16626c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0xd212423809) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a453889) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x101163) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x102a03) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422644a889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023e440879)) (.fork (leaf 0x1da2c45688d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1b435863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11620c05803)) (.fork (leaf 0x14227448821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15626c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc2d7e23c)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3646b857)) (.fork (leaf 0x10616f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c658c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c63867)) (.fork (leaf 0x14624c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb9d6c236)) (leaf 0x3642e85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19631c61883)) (.fork (leaf 0xe619c32863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee39c5b8a7)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102145) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc9d8c240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 6 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe1742d81b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b232462889)) (.fork (leaf 0xde1a433863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5d64234)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x10aa13) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17e2dc4f897)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4b817) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1d439863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda13425845) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x5b036)) (.fork (leaf 0x1c22844f899) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1922a444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11d88a)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac33863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x2023846c8d1)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235469855)) (.fork (leaf 0x1da1b42682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcdd94242)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45a899)) (.fork (leaf 0xb215c2a819) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3582f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x106a0b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1b235c6a8d3)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x115197) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x20238440861)) (.fork (leaf 0x17a2b45582d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15623445883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2581b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x20220438861) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021842e859) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0xea1942a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c4e89b)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21e42c857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722a452889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19231c62889)) (.fork (leaf 0xca18c22825) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1be2844f897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2b45282d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61b43584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x18620c21803)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc3d802fe)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d855) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c43786d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c6584f)) (.fork (leaf 0xde19c23827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c63867)) (.fork (leaf 0x13224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbc5712e0)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2844e895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63ac5d8ab)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0x130830))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63ac658ab)) (.fork (leaf 0x12223c46889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcb58f240)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b21842c857) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a453889) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc217c2d84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644b889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x17a2c45682d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x19623c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e88c)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13e2644b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c63857)) (.fork (leaf 0x10116f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239c638a7)) (.fork (leaf 0x18622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb956b236)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a631461883)) (.fork (leaf 0xd619c32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4581b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17e2dc578a7)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120890)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xf21642a819) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4768b1)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5563234)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2744888d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c658c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5702e)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11d80a)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619431823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcd593242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642b849) (leaf 0x122894))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc53827) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43a859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644b889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622b45288d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21c434867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x13623c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc157b2f4)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124898))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c658c3)) (.fork (leaf 0xde19c31827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x12622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb8569236)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x18e31461883)) (.fork (leaf 0x1021842c851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1da394568a5)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63b4758cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21642a849) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4768e9)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1bc3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1d432845) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da39452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb4561234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be33c4f88f)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1322240c809)) (.fork (leaf 0x16629c51883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c54869)) (.fork (leaf 0x15a2744688b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4d82302)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2a84d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021c437851) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10613f) (leaf 0x7)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce31c53867)) (.fork (leaf 0x19224444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbd5732e4)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619431823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121812)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a626c49883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235462855)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea19431845) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4b88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021f42e83d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2d857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722644a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b44682d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19626c45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f23c)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c4b857)) (.fork (leaf 0x10a16f) (leaf 0x133836))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62b45588b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc70881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c53867)) (.fork (leaf 0x18624c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba56d236)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a631c61883)) (.fork (leaf 0xce19431843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622bc568ab)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xca58d240)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2981b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4688b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1a433863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f861) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6565234)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021842f85d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d432835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1be35c4f897)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21a433865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6a054)) (.fork (leaf 0x1822844f891) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11e23445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbf57723a)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e324638c3)) (.fork (leaf 0xd619c31843) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1be35c678c7)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba354698c5)) (.fork (leaf 0xe21bc35867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xce595242)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29cc42a8aac865b1cb454f8a00864b196c30943218dd6067218dc3d316560f5218ccabb0a2a06ca18bc1e30a910c5679181b11e490c4e3d587a903290c2647a830886232a64556430f906e197c341430d967e109a185c1f504f50c264798194837306e455d43078d062d8c3404303957604c428781ae859b0cb416642ef8f36297452042eb88060ffc0cc41b383662aea172ca5d14be0f3a16cc8ab11950b3e4a382ce85a30ecc1da8190859f252c0ce42cd864a0642165cabd0aea022411f42c9963e1f0a163c87b138e266a162c8e711d60652160c3b1075e064215fcabd04922c2c12242bd873e0e6c0c842b9864e086a15bc37506f6066215acf451ea907ee0fd8da6855f07ec6d242ad83f6368a154c1fb1b410a7e0fd8d9e8397072c65e428b839632ea142c1cb19710a060e58cb684e7072c65a41d383a632ba138c1d3195909b60e98caa84d3074c654426783a6329a0ecc1d9192109960ec8c8e84c70764646426183b2322a12fc1d9191109760058c8084b707fc617424b83fe30b211ec1ff185508ee0ff8c288473075c60641ef83de2ff2119c1ef17f507de0fb8bee840307dc5f641d197be08040e88bd0846308045e6422f956e0c0a116cab305d501ee559807a80972adc025422994ba189c3e1421d911e26e210dc437084d08561d58190841f1afc3608aca841b36e44488dba83f7366c0008d9c835f06bc55d403b86a200ec1ac41db980a301c03cc62900f22afa046c08d1579076664281a5190d074e6518ca502672aec0998abc839f324c5818c9482b732fc0ad8cc0839732c40d48cb2838f31cc6388afb1891035606a8c5c8017002c6368c5d0392002c0fe81ff18da071c60f8c2f1882002c0ff81d718da071c6378c5518ae312461e8c2d041a30720e4cc3315f230d20e3cc5d182a2bb460b400b841e072c0ff8c3103fa308c0fd8c1303de300c0ed81c9039e074c0ec81c700163d4c7a88b928017002c5d041c7838e2eba0ecc1d91771074e0e98bc6839f073c5eb41c983922f9a0edc1db17e9072e0ff81fd03ae07bc0fb8c45188e30d46178c1f1842305c6078bfd17de08540e881cb179e2f445e58bbf01fa2ef210acbdf0d3a2f6a107c1ff03fa075c62c8c5b189208146208c2f184208366068c0515ca301a102cc4918662bcc61a420184022eec0d08bbc8403072c5df41ff984a069c61341fd83ae07ec60841d783fa07fc0eb81d103962f845f18bdb179e2f445e58bbf01f62ef20ffc1f717e107f60f78bfe83f707ec0fb81db17e507ee0f78c0083ef2fa40018bea83df2fdc0d18bf883b707240eb8be48393073c0e48bd4839f074c0e78bc483a707640e98bb683b307640ed8f511e9e2e420edc00b173d07660e38bac83af07240e88bd28393073c0e48bc2839f074c0e78bb483a7074c0eb8f4f1e9a2e3a0ebc00b1739074e0e38baa83a307240e58bc08393073c0e48bb2839f073c0e88f4d1e962e320e8c00b1735073e0e38ba8839707245d881cb039e3d247a38b88839f002c5cb41cb838e2e920e4c1c903963d2c7a48b8a8397002c5cc41c9974e071e55b8ba280172acc5ca400980122d4400541c580122d3c00541b180122d3400541ad80122d2c00541ab80122d0c005400780122c940054005800a2b6c00341a9800a2b6400341a7800a2b5c0034003800a2b54003400180022b4c00141a580022b4400141a380022b3c00141a180022b34001419d95722ad45634199956e2acc5624195956a2ae4561419195662adc560418180162ac4004417f80162abc004417d954e002a0b9caa5001505c6551800a82df2a34005416d9432002a0b5ca17001505a644f800682cf21ac001415d8e36001a0aac715000d0516387800682871c2400341418da6000a09fc657000d04f632a80068277193400341398c8e001a09bc645000d04d630780028253182c00141218bfe001a086c5fd000d04162fd8006820717e400341018be6001a07fc5c5000503f62e0800281f716fc00140f9800e16f400240f3800e16ec00240f1800e16e400240ef800e16dc00240ed800e16d400240eb800e16cc00240e9800616c400040e7800616bc00040e5800616b400040e3800616ac00040e1800616a400040dd8006169c00040db8012169400540d98012167c00540d78b2a0022069c593001103462c78008819f162400440cd8b0e0022060c585001102f629b80088173119c00440b788c20022059c45f001102b618b800481570c5400240a986260012052c3110009028e187800481430c34002409f8616001204ec3090009026e183800481330b440004097859e000204ac2c90001024e160800881230afc004408f828a0012043c143000902060a0800480ff04fc0024077827a0012038c13b000901b609c800480d30414000406782020002032c0fd0001018e052800480c3028c002405f8142001202ec09f0009016e04e800480b3026c00240578132001202ac0970009014e04980048093019c000404380c60012020c061000900ee02f800480670174002402f80b60012014c0590009009e02b8004804b014c0024023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0xa061408285041a370a142c4b11ba10a062568dde84db09b4140820d1b810a062588dce84db12b46ee426984d209b41068dbe84db12c46e64269895a376a0fdc1fb04d2134c6c5426989663662130c2af04c2134c6c442618966365a11dc2ad0476134c6c3423b89663652119c2a90466134c6c242338966364a118c231050a02c464d826c8463056c663420184020a041348261193108060ad8cc483b708ec24a81db0466080411884b888c33a042208e7e879b09441e643eb914e11841e581a30c3a23bc232861285a700041ac803b07d60b4a234c1d7079606542f5846887770eec55e4107834a0584095810689930a3408d82248843397472f8421099110ce21b84328acb06942388111020d150621f839888cf068c23343e98346196c23343e5849e04541f483e4877b0684234413b834a04ea035c1a300d50c4655e8125077906ae0d58957130100260048310874b198c1d2451192ee0d02192c1a306490cd6004833485ff0bf417f89be89d70fd459783f68987144400484530b3107163428b5b0d15051e21e81c509d61642093c1a90986049c0dd8117028d14ee0c38aff0311029e0d380a6800f001c43243cf879e2afa29cc00110e506b60d68a20836306c45484537838a164229ac1a70cb114ce48e8abe8a630004169452d923e2afa295c1ab1301149e0d2810687a30f4455f43d387a62afa1ebc3d7157d0f561ea8abe8a4b06a438e402b834200aa280c1a9028d0b0e0d286da8487090c55e4245848a2af2120c24115790a9e00382c2848f091c55e4263838a2aa211ec009155907de0d18612839300242cc40b184c602c463d8c710d7231ca058c501047a31740e4823d18ba140405881f7189e30dc11d849503b608cc10084b904622f2456f8bca8393312462681c903ed02c661980b11869030e0ee82a7050d02fe06180bf0321148e41a86270d0d148655d8161025606ba28fcabb024a06ec0dc407b80f201ea28bc39305d60f62285c477032112e625c8bdc847b08f4632449f893e3c62282c49f1e2d140611e8c6683b7076c6044495892a306227fc03500860d4a279c251049e066417183cd06b113a655e808b056208fa0b6ca0302da234208cc119011e0892272ce0b06fa3832270ce5d129a397a051c35101460d4a269cd8103a635fa266cd551a7234c2264c9591595131e2128af1085d13161ac8add06a913061688548897f283450044bd957e0bac25dcabf072610dc1eb41b7836e2aea225ca55149e2b2a219c39308550aae2158b31084909761e589fa849725244a28aca847315f411f4205957a093412341ff8866112c21741fd82b20a3414141d98a2a053c26f41d78e521cbc0ca41d385562af20e7c29304f9072e39f8741032903560d085d28017073c25d81cb03a607bc65081d9049608e400581d703fa07fc6408c71190630cc10280d5186a31cc3378c0681ab303461080d5186a31cc3468c1681ab30bc60e8c2d1886315406a8c68847308e461e825d038e3142125c25d038e092c62a8c6b0016320a25dc15b1995073e66e8cdb0976073c66644bb83de3274138828b04cb056c66441ef84ca12ec11e8c6b03de092c62b44bb98fe08f46328c5d18fa31cc57e8c70847b07bc6298c51040a07de0e88c3883df074411c8c3e83a308f425d84bd03de07dc25c81d0897b076c60544bb892a306a25ccbd90be22f6a259cd8d000e363a258cdc7000a3722256cdd50656375a253ce8b12ee3a32251ceed09fa3bba24fcf1514b63c4a24ecf35038a3cda12dcf3d00123cfa125c2391886096c24a81fd183d08e6125849d03b608e224ec495183908fe11f8abc892f049c0dd81b6892b30540468c16892731c463986cd0d8e0672248ce051c32386c7058e0d1bfe2ce46fb448f957e0e5416d83d688fb175c341446d833a069c0cc446b80020c8c16e82d28733110421b83990d0d11a632e85d70ba5119e477861d0c251196348868688c704cc046823e88c3196c32e819488bf22ac213445b8c46068c477862b064911664ce8b7d133d09661c683830331095e55e8247047e02140cc825904ae2b2222bc035071a0d4a22acabd077610c604281988843397472f835b12c22afa20fc83f02fa0c1a07ac6b901e9106651f8b85148908561d382148493092455e441780a60154110440d94f228fa04fc3ef013e0fd2205c15909de061a203c6a902721006359819c879b0934127825303320dfc1e68ac883c3077c0f0819087f7295c52343eb813a06621f4cae704490f961278115044d0f36271838106b101ae0f0806a8797229c4548194878f12242438190878b2afc48f8b7d124104e635481390d490f0e15b8352878309f41438b23105d0efe48d8abe877b093c12343bb847e091403b83b984a206621dbcecd13963b3a1d8c95d12c6067218bc575062d0e9630e868287470cec4df439f9e36160478e41b5960e06d21cdc309147d0e663118abe871733e468743879a8a09546a343778d6a1adc19d437196ae1aba1b3c923157d0d9655d81b9161206ca1b1c72702771b9436d4137826e04ec35543619dfe06b4780435d963a09f2185c2a506150d6e72e84051cbd0d365218b7b148d0d167178e4486873a5c0d58e98867f3c7c19f43418752109218ac3151e510cfe18a8f2686370c6c55f433d938a270c565433b94e629a456543359536)) (q (ReplayFast.packedGroup 6 0x30cc3308c3483a32afc71a835b03a11a462f989bc8d1f023455e858104891a362f9899e8b27164c0ca468182ca19fe15282828cfb0edc76b467990f60672339c131036d19c618a8589067e1432337c1cb13f5174e193843f061b0c34214459394ae21e44cc400b856a164c005864b19bd002e118800a856b324c08e8c9483b70ad401c81da8a1b3ccc12d41358a1a137a01ec13502521a92016c03d005a00aa07ec1bb0ba503ee07e80fb0d4919ae03c862707a9197635a86b71595196e55f887d0c4e0efa1b3cb5b06cd0c6e03c8627063519660ce85e5080d195e28784de82c72aec0228abb0a3604c40b181ae85f70bec2984447888e25a455f4655806200aa263c44d098d194e52b8abe8c6b38ac7218e550c6919462b9854884f70a9413d400994ea00222aec38d069d13de27b855d0a6d08063258cfc83a338f47288e64838f07440e382008c9f0ca419181e48c9b37ac6ff464b99e6070c67a46499cba105472f46479d623b021d8c265051507ce2aa854883e339741d88e5e83cf07c40f9819083cb07940f381908c8b1b8c0ca46438dba0b0a31ac5ab0b2216b473b85af055a18d2320c2c3032918fe72a8e688c7b36a41748daa84f7059413d463b9412283c56546358b663aa431a8eb51d8a3b5a31cc88f11a518d62dd8585062a1624132833f051510ae2158b35084d18ce6918d388c5f186c0fb4155933205544d0462d8d5e2d7c35446298d6218c435546258c6e07da30cc627107a1a0a309c8e311be2b2a308c60507dd0e6621f86b107310ba643e82e9157d183e5038a028c1b13bc01b83508487090c58382448c1707d40374609830e2c040c64465814617140c343258c3a11941924607957a093c09281b48c0b023404586a48c070a9414346018e561c9c0ca413f8e8e1d344cc413d827a04fc003447188e211bc0c841e1832207842ff40b5821e04b4293406b875602d403545ff821e052429345fd957a094404282428bf7188c35886868bf31bb40ce4169933e05a44cc406f817601ba2fbc5750b0228fa2fac19103c2041a2f9c9c7139206722f7c1bf006a14ea2f6cae707a906d655e824715de09220d9cabb036a06ca2f4c55714b629022f3c72d141a2812285c4750a150a8e15182b31591178e046863707e5177e16d85308bb30bf429845d3822e062a2e8c1f51579173e01885c285bf0b7c29845cd837606fc17545cb8256149a2e4c485090606422e3c4f90236060e0c18b0d030917160dd81bf0331170e17384f906a101be152829302960a1a035c08900de01aa2e0c035037e062225fc72d097d0a6614c810f030916fe52b8a408673199c0fb4337866e0ce40c845bd911214e22c8ce691cd60d6c7288e331c79125676884948b1b3abc76145839d5e3afa154cea51d060aa22bfce611ce515e671c8e528aef38e4726456d9c22389a2b5cde71bf512ce6f38e00895b12cc25645699a96357a269cd4b1ac90e0e1c18d348963347c69a44a39a3e34ea139c2731a1d056e0ad8cea893f3344675429f82b63392134ccd119c908ce10684d31c25083610684b11bf90836106823304d20a7c6d8420d841a37a2119c49d046615fc6bb449d88da15e46b0446d88ba15dc6a6445d870615b469b4383870615ac690438384e615a4688427384ce09cc67d426782b6099c673415b84be056c6694363871a236c472838308d90aee0d287a906c5014615d8050809f1174027407d8b0601f21c8c58d07210bb62c682ec83a307442c8420183a2318410084a318f1097e0e8825f093a318a1b0c361093d161e2c3849e8b170d842c545bb8b0e162a2dccecb1db916de7648edc8b6b3b2c76d45b39d923b6a2d8ceab1d7516be7558eb88b5b39ec15745ab9cb639ba2d4ce591cdd169e72d8e6c8b4b396473645a39c5e391a2d0ce071c39167e7048e1c8b3b382470f459b850a37ca0fdcd6d03f516666a08d568b2f350c6ac45959a3234b2005c00b1a0d164e0058d048b23318412f41d18b22074461d4591986e313a12dcf2d04b50a2e795825a84e33cb479842659e563cc2058c0b119dd08c60588cec801702c40058cf083df08c466a40b18b2209941458271016207bc64f4591846233622c7c23119ad096e797825a862b3c8418a449f9e22127a2c5cf0f093d141678685048b133c2c28243619dd60d822c3cee906c112e677384b88b0b3b9425c44959dc61252253cee109290abe74482ae855b3a1c15643439d0a0d0c2538e9086870d0c74e44d39bf212c61068de4850b36dc14242819b6a0a02136cdb304d912b66d78268841b0a7c25684b11b5a08346de44b18962372a256c4ad1bb107ee6be81fa84c335ec130423b9af208ea259cd7504650a7e2bf829f096635cc2698d82896712cc6c8457f9aba15e66a485779a6615b668e856b9a1a15a667b827399c6099e0ad8cce84bf31dc100415b8946056c1398267192e31d412f415b82b6330a251cc5f093b30dc62541db9796076a15acbc903b5096e15a825b093a3cea12dc25b1e850ad615a84a3093a3ce2251c25b1e810d861b08efd09463bd21b0c3611e0d12e625c8efb09463bca25cc3611e09125624a8ef909463bc224ac3611e050abe15784a71d290abe1a18ea0855b0ab42538e92855b0d0c74f42a98552129c74742a986863a6a142c285055208346e242a98962374a142c4ad1bc1) (ReplayFast.packedGroup 6 0x1ec61dc824884bf1a4c12f47839a4a34e43c147af8ea2380a3d6c079043d1e9e23983a903e5097e34a825e8f4b1cfc16147a393762e044de402f805e01041aa47a18d121a1c33e8039053a06123afc4350ebd1186207895d08c11e7e70582591c191e7611d8d4f1ac51e6e70584f71c191e5e04381988f27019c11f43f187de2cec1f8476f9c160e34706456583ba0a0a02ec3cf00ba0f5a097c12f0ac908ee3b7823a88db1dbc23642618ede09820fdc76f03f508363b7820c84671dbc1194791949619723c7cabf03320bac17083d48f1b1bb4200446188c206623c4c39505e30bc4298454f8a16139c26f407180e201b40c5454b8a96153c0e045378a9e14da3c3c3f900ae0fba0f2c28d0c0501ce08d828d03ca01cc10f47858cbe20d44174783870e353a3c0c5510a6d1dfe52b86d886cf2afc4a383668efb094c1268ac88ef71e6c3ce81948ef3133c5004777875a28fa3bac1b5049e11523b9c67916a617ea3b8c08b08a20fba3b7cd71053a35ba058c0b119c233a23b6ce23075a3882061c28d018a0564061453f94b6295c1e94091843e024411044ed94b614fc52244398ac210e427685368ed7074c14381dd15791da62f5819485e70bcc29846699576053c0d746678cce19a40ca41c1838206f456440a78626292202cc61d03ed014e0cc83b900ea016402f8053014d1d9e0b282868ecb10dc173803a8a5b0e4c226875c86bb333424f8cfd19fe192c66f826884ff0d7413f4441888214b23aec31d0eb909f614681e504f9180e0ee86028ec7197c41744e19cca399c2708e490aed1d8601c80d486cf21ec1b343bd81c60ef23afc43d15910a3e14780bb04f91d7621b842e8eb71a7c38d47578176174a33cc6230d621a22240ca570be61a3437c86eb0cf111fe23f84810e611b2676984b88c7b019439843bd83ae0ef22cbcabf07aa2b9c1eb44e5957e0d6c71a84b31c3638b47208e551cd21cec3808ec51dae162c18a83b1067e162425c8ed31d823ac412181d11c56385427286d4802b165c69e8d30801f003c00a821505f211341f7461198ba1a4c0e345b1867a2b2c530899a855f15d4308426d855e16c211dc23b04d908c61188d00816302c468145b18d9216c2142c6c91d6d0a06140863d050a37d23a9c2811be11d461408dee855b39e41564731818e1cc2395c0ed0e551d3e07483cb05d214e23a6c28f01760594301474b8cbe211435a86a88e931e5c30f8338816b052405a473d94ae2902198c3310e7913de46d825911ca1182004c96f001111be22184f688d711bc1d382fd08d51c9e3ca86e30e4e0b0a116c2e90459127e256849e8e8f29e45234745890206423a1c79914811cf623f82fa8e7739dc1564739808a00aa39bc4fb0a6d1cd608086888e67295c523473181920642397c5dd06a1114e229842e8e5717cc376899a8e4b1b9c1614723957a0a9409582488e43239c446871a88f707d4328447988f211ec0c845af8baa03522c7c58f0b5d1b2e13382730716192c66f405380a6015411143439cca090e3658e750685020e00e8017157a0ee404182428e3f090c55e405f80ba018c111405980b2017c111467d8d0e2d4c344450d9d5a3ac476385b90b760c54286833f0b1219f42c2471d94c6098a38dc8790a7115fe7058b391c190aa62bf82a88dff2aec0b286fe840312b46708ce904022aea38cc73f13f51c5e44782d8831b0634570818a8e2b054c0ab81908e271bbc50689988e2302a40cc470f843e016c112470d9a72353a24bc49715751c2e0df818e8773093c1dc4709873a155c2a4470794b21a32382ca7907f51c0e1aa8b2706a513fe05184ff03311c063648eb48dff14540d746fd964e0f4a37dc3f5165a0fca37cca570de11bde41a86270d051bce3cc8a5d14911bc64cd8b6713411ba64b185f30dbb000c207819887870c7c1e146db94b2292236cca7914911b5e03a83d28dab37dc70b85ed9bc615aa0eac5730b0229120e6ccf319ea07340ea8198891f0e5416d85ed091d100635884008da7087c04082228da30b841ac46358cc21a1a2d6c11b0062055c0c2434f869e2ccc1ab4461835206721b3cabf06ce14ca15acef708c23a8c70d8e2d1c2a18d20f7c2b519c22aec666864b03de33a467e45879dee161a2c7c4610b590aa675184610551125677b8494894f3bdc253434388c20d0a256c2b50b1d11b631e84ac84db18f413641db856a076c2368d64850318f4140459b8c7a166a118c2b504611b3e15a81ee82b7076c15a815a81630ad4058420d856a18f40ed820c87070ad40ed838288bb0ad40ed845c8467076c15a863d0466389a14fc1db056a0a7a24ec2b503b61272366c1db056a11b46af4273856a076c1394267856a076c133425f856a076c12f41c7856a076c0e34595801616522ddcef70b750d8677b83608b173bdc2c544b99dee12e22c2cef70b0916c675185b08b5f3a8c2d742ad88c20ab2157c4611cfa0aba365cea31d4d1b267518ea88cc7198c33281948d8f04bc29346c5830a00cc0c546c3957e0b9c21b8393079d1b0609882468d7f13e40c2803700720c1a35ec3871aa51aee5038a0b15951a8e22684248d4306742f9888513751a7e47688ef0329102620480a503311a7670583631c191026204841115911a6619183290321073e0a981ce8d2f0f7c1f0823e8d2b31cc35c8c708d27))) (q (q (ReplayFast.packedGroup 6 0x16ac2c785b301b60c4455e83871a6233342f7849d08aa11b403d80aa840b1b7434e85a51c32163c1e485b31c823954734873b0e023b1476b867109723b4c7608eb1048639947288e3d09e638546ff8deb0476134c25883831a3633343f3887b0e25024e3e78abd04ee15d418b82a50aa215340498205026604ac4dc88910a621cc2067c3610a0a033a07bc64900f6066207ac12b0321036e506848080fb282c503837680f739742078e5e805f2af42c085130a0617d454f866109aa133c26b84d91466078c18b87090aa215343de828d054a08cc04980db037a093410282a70e3e04cc01786b9011a021404487e507d203d407b807d00f6089c08e87a50796179c2f086cb03291ef655e85810a26140c26784d713f21d0439f86cb032a0fa40468093049a1c7a25bc4d509ae136425b84b50a6209dc3de47c783da15623bfc8e90efd1ef62ac8730847b25cc11e476d81de1962055cdf71bda12446ff83c90daa390405546c99dae3b0436486708dbb397472f86490dba07c22fac5f515751dae07680f10dda1a32351c87b0f8117d62fa86a28dc717ac3b046cb90f2222c29c46a383d62af414686808d2716042ba83fa8beb2aec5bd87ab0f5207ac33084cf09ae136428185130796179c2d787410bc32af42f587610a760d440cb8193087a10d43be81b48b5f1ea43d583cb0626222c3ad458b853a20dc3ee458996be1aba1dac3b3076a0b4408785f48abf17840e585af032902ae72a84f31cd238f40554559821e149a24dc39305710d1e0e28039031f1f8c3434147875a1a8a030c06103ba2af2030c06115762af415281fc823302341f440d386b638ca067c315067e0ec2055ce510e76399438082431d8a3ac476b8ec10b163b4c18a84b9076202862c4833e812702443af8358812302f43af8ac9016e10ba030c65f051a018431388350f32297454f811b09aa133c26b84d90f7a2aec3fc83ad11de23b40e5882f01221dac0e983c1019211a437180930e4d02460c581850d8a065c0c98031068e109c13b80c7157a06d404881e081270b243e3409185e20ee2030c28d00c2140c55d40618f961a4c04888e911da23bc1d6811b099e135c26c80610abe15542ac8093106e1db455d409383962a7c26a84cf09ae13641e08abb018e09d4064851308320efc0de8abd0c0e063c2c085f5006a0bc422a406189aa133c26b84d90936051c08c82250e1e087c0678079015620dc0c586c5012601840cc83bf0142035c06983f88157133c26b84d90f7a2aec05586ca8ed720dc41782770ed51f2e0ee8abc8edb144c3fb83be8d9706642e28035031d1a4e04888ed06261ea447781cb02361a4c0d084688d270a3426784d9030a0f2c2f5876089cb1f2c34986ca873f0e7c3b684e48a1b0e7c28642b58eda0e7c15a456d8eda15b20edc6930f96076a2d1c76d0b450d163b6834482b71a4c0ad43838d261f2c1c1445d8d261f2c22e429f8d260a7a24ec6930f961272366c6930f961b32139c6930f9609ca0e3c693038d0e2e3e5838a80171f2c0058d171a590c561cf8314867f0e7c19f44f38eda38aa265c7cb1a29105e3e58d1287931db471643bf8ebe2b24224842e812302442818aba8123105c04884d909ae133c54f829d023620dc0c581eb0f521eac40a8abd077e296c2af85550ab20f2455d4417953e13543fa84f287932af428981970326291c20b8581048d0efe26a84cf09ae126c112821f099601e41e4844707960efa048c7f901222aea3fcca9f09aa13cc3faca5b0aaa2902279c73d07520c5c55e44cb86b200ec05583b8882f09343af803b09e5024620b807903d62af43d387ab0f520f2c26b8233153e046c26a84cf09b2144c3e6809114b6157c2ac8a4714e629a4265872d140a1d645078a090cba0712265c7f70ebe2b241a884490062085421740918a26135426784d709b2126c110821f0122179c067829b0ebe1704279441789ae133c0f58abd0f4e1eac3d483cb153e046c26a84d914ae179c523858115761ef455e85130f9a17043fb87f9093602ac1dc871f044a105c14d819909961fd23fdc0390eb206123fcc55f0ab21fd23fbc297037a062a3facac90ebe11241a88031042a10ba1dfca57140a26541df47f3953e1ea43d583cb039628123f4c7e906b11ef61ac844704661ef41aa47f183820a9a3f2c8350a461f940e2437186e21aaa3f7c9710bd6232a3f6c88f137d1fae2138af7085d1fa622387bc8fcf189c41a865f08021a2c29187e580721f8e22383508c1b197c4b886290cb108ce21f860c841b1f2c3b68693041a15b43e882328ce30e7c2c586708fc31f2c3498d1b08ba134c0ed87df870e34ba3eec115031a021c11247db823a266a3ecc7cb0d260a7c325838a8faf134c11d47d58f521dda3e9c4fd13f902b652c8742811f13e40c24061815a023c0cc404180c20104388412382460424293457d8afa2af23e8c57f1bed0e7e1cf8abc8b2b1f2c68a8594899b34fc26647cf953e29120a8c151157519162eb86448f9b04442e547cb9a1207ac68546bd957a34c469e86bc8f9302ec21f84268f8f04cc0da47a78aea1e9a3e2c03906a11f064e389a08ad315a423647bd80721a0a3ddc3b9033201d411347b9938e1bc23dbc3f715de0fe2386cd1b070e348c38647b5822e0622274c57509d11ece1dc81b484cf1a4c62e869504cd) (ReplayFast.packedGroup 6 0x18c37d40d78752131a067c031019e055c0a982c100d71f2434c806b1579033e1478030810727fc5b98a02806320340188082817f2c641204083953e2082018c0830aaa0ea455e83171576203454f81e30062068c26789fb1402229c45489970b5e190415280be806311e4018828d0b8d02fe09982ca81072aec0a58abd0aea0ea452b81e3033e3ab455d880d1ce2020c55d8abd03c60ea421b80cf08a213a43f582ab02560c8c05f40cf901a0ea455e8a9f0aae2aec0cf857503c6033c19589fb0e82133c2d781a307d21a64046810f025608fc0cb828d0319033e6f18ccd0d9e02c42ca84cb1892097c1ae84171a52005435e81fb0b3634c4325826707161e0c6b482610ea237dc701859d0d2a317421b835b070e0edc7568e711d7a392476f842f06ae035c22480bd04062bfc08a87370efa1c7c04283e104b20f646708e0d042e386468d87e10792127411d85a308da37ac2d284b30ad6163c70a856d0b6613cc71f80d31c8639441218e551cd6033a101c437085e035c22480bd04061f8a041ce330416114415884e901161dc40418311026604ac40a83f51122000c4dd86e90be6188c15580bf08820c8c3f5420b9bc6333436780b10b2a132c624825f06ba105c69480150d7a07ec2cd8d311bee0edc3258ebd1c92099c1c587831ad209843a88e030b3a0d14111820b1a620e1c269878119c1082e11d8deb092237fc1e48e411caa16ac2c785b3153e045408e869518ba34c41c383b70c963af476f82a519c20a5c68d820b0f32091c099871f0f4a02343a4825c852f37dc6f18e49199a127423686d509e638f42c88e510e761c047628ed70b0a0d8418a83b1067e14142538ed31d823ac41218e6509c21dbc07b42239bc6333436780b10b2a132c624825f06ba105c69480150d7a07ec2cd8d310c96099c1c587831ad209843a88df71c0616741a283871c923b7c111823b1bd612446ff83c91c8239542d5858f0b661f8c72481bf032606ec2fe80f71cd21cec3808ec51dae16141b0831507620cfc28284a71da63b0475882431cca394471e84f30f3e3852111c64b199a134c3c08ce0819f3ac439d8ec10e023b4c76284a71dae16140674203886e06fc0cb81930376145c0da82030e6e1df20cfc3a915761134284851d06de0dac296842f088e10f421a8abd03c61df43db822305460a5c0cf81b4852f14b47198de3199a1b3c05885950996312412f835d082e34a400a8abb0c960ea41b78abd0aea1dc4133838b1a4a13340fd859b0afe0e1c1b5844d06821984406842f088e10f428e843503c614243be87b7044607043af829705460a9c35c85231a36128c6a78d6904c21d442cf834518ba1e1c7388d310d2a142421a843d0a3a1df41c38447076e3ab46f1864b18923af47248ccd1dbe1d7c0e082a310660a5c1538311023a1ae42918ce11a361f8424e823b08da37ac25984911c2a0f242798e411c7a395472885ab0b22163c39d85b30e023b1476b858506c20c541d8833f0a0a129c7698ec11d62090c7328e5f01ee1ba441d87bc8447153420983c500f2189c110c22115fe088a41dc4fd08b120ce21a843d0ebe070414b818c905b0e2c6924829810a1c7a410c73d0f561ea412ec4cf04b908be448822e902b1c7c04f83b8899f1cfc26781ca90230e2c258443187260bac21844619cba397c3248460901f114406282aa901b0a3455d814b157a077415282829017129c404c505067d07ce2ba81f28fff15ac3cd856c8ffb1aec50047f99bda37fa230c96308c11fde00787308feb0cec52447ef88b606723f1c28d029606322d6c479051a16b23eece51068510c61fc83f505ea10c23e5ca5714911ef601a837b06a91e066248c5d0d2a0e0a3a1ce550b5616442c787138e7616cc3808ec50ce33b5c2c286708de70ddc32e8a4d148d1b7e17c853085370a6c3c046dd8e620a1a1abc35915c20d5a0f9c47903e513866668e6509c2192403d856d039a15ac333c49d08d9195654f85e681a738fc72884e101a6399206ac667032a17ac06a46118dbe1bd43d245f5832a178631b87488b7b2a7c53c86f28b3315ac2b6428f83d20a3a2a8c43f06a1136652e874289af0f2c3f744cf87961b2a1dac3b5167e08ca25bc60708a910e60028454881f176c35981c4854316cc1a2840e85130a841448282885310040e2440f8b4a163a082c1050d0d00be55d802f157a13640f243cd813e0eea1dac447084d066e018865503360622119c4470851081643c85bc840312e433840f5823a149a017cabb0bea00bc0648abd09aa0a3403083ad153e16fc1da8abc81b7187431b8338812725d44b6833c805f2aec017828d157a01860ee8680805f17d452b84b709aa133c26b8abb0a06144c04980c519c22aec32582310b2a34c455e83870b32132c28a8df7096e3af426b8c5d0c221a5410084171a521af40fd802f1e1239c46f182330b3631243ec87831ad209843a88e030b3a09dc26b8061153e2aec28a82330bea2af433082a5051a1604325851319c21dfc72484d5099e136418880c70192036c7198439086e0d6401d83cd08aa06d43c480f481b72af42c083111bee380c34a8c490fb2378c1c38d31153e295c1db8ead068a081434a8c490fb2378c55e8581070e34c41db8ead01da03c406d8a570ed601f43f240db9a3612c4269823b1bd612441e48e411caa)) (q (ReplayFast.packedGroup 6 0x295c09e83b11482291c0f58abd0b021dd420782a50c0e1dc417a845506f61c441a7477181ae295c54f83b1148207ac55e88370f02291c3ba82a50c0e113409e85150ee220dc32f840f000a0dd41a7478394f2291a388c87b0f710d3e38885dd069e0d541cc87828e23197c41b81c50e2204fa3c1c4f109011c461bb8a110e211dd62ae8abc876320dc32f83ad0762103c2268a0d0f051dc655e87750ee11e0e3c184808f7b0c4c52047718772066404287708d730e9c35c47a781121b023c4ca0d0e21035e06b878914ae283441b840f089a0ea43c182368f1319b41a047838cbe20dc1cc842e8f03284c2c44779957a078c2b3825304891d161bc819e8e7304940cc433186621d12388c6eb1392116207dc08d01f50df61be852a885323e447d86f086430e644bb842e846f17cc4cf86a3064104fe41b8428827b0ccc11b813d08ee113404a81650e621094186821506961ce209eca9f089a1c441748a570de204f42ae8abc827b20dc32f840f0f7227244e185f30802188c3b98399038a259c4b2813f027a0eb4217413d87f60cec422813d0a5a14ca3bac0170e910f0e01983c28ee31cf434981eb0e3d1dbe3cc8a5d148108de54f876f0f561ea41e585e6846b08d411b82248d4f1ab45b286a68edf1c4454f844d0a2a1cf41d6875b069210ba3b1c8370ec51d6e0b284de8e9f02543a2474d941a266228bcdeb09223814265859d1caa0f242d585168e0b23a4382474983320adc01f83728beb06c456542c5858a17d23a1c133035d02d60f680b48e57192c12e47218772190a38ec5d7061d082e4e189c504151c4e2f880470d491b0655e8573026208fa321cabd0ae61b0224ec49d1579076627781d8867f1bd432142ad9c92034c2c88243055a0cfa388c3a9157a1c44199865f106e103c2d78a0d089a120421784470ee51c4619980d68df7299c37387250c4e20d409982c9048d1b7e6a782608dab13f404146cd903620644fd45ed8cba1aaa251cded092237fc1e485ed094500c601780308bdb17b41e2467f851a19fa35cc32f0dbd19fe08d818a83e303ac0f840cf9d5a132c72a85a90b1e033a167c1a50e61066e311819a84e30cbc167425b84e2096a332c6650bfd19c669881da8ccb043c0c9818a86171cc418544d3854a134a083c10f020d193e41886868c231d4c70145a39cce0ab22b4c3870fae12c406182c0819b155c1cb8316817302e406642c38dc20b0a145ca790fd90996132828a879b1cc40f242b18562022c22883cc8a231cc428841e186460ca40f0455f9c32132a29ac14b0cfd128e3018742842f346c69184a3042d11b672b8e68870b346c22e85690fbe11b20cfc77d070a067a1d9c56b078907862e481e082a7054c0e740cf9c7a033a1a0c44d06810b3e1d982fa833706741678534829b05340cd40738cca03742af400d80260034039459b81c603a43ad42818f2a18420fdc1fb05010c560fd859a84e30c541384265862a09921e4c3c90b45180e1e48e4289970f2472042318462132a058c0b1099509866b48260882f33fc20b45f98b022af20f9c1e303e5029e54f80a68b8f1dd455e41cf83be073a102c8e7040916e627e87fa8b5f078c3d343bd81ba0ef22cac0f10e55039e073874e891f123c55f455d83ba1d32147c4fb051d154616b87888a1313f43bc404b8be2012a274c4e91579034e06981d089af1e0c55e40db806a1572018c4d70062036c26b80311152142206dca9f13f6209406d85508b13259c38e45658f4626fc543846283cb052c0f24149829a05240c8446d8d9a11b22aacabd0aea0912067ce691ca2033a2a8c9fb0e42072a28ec83910620cf228bc58f1cd21c4a286c6ed0591142654f85af0efd14163f4835489e7353c3eb44e99a621e0a0cfc19f077113864b286ba84772a7c3bf421b873a086a0edc1db0475135e55d814b157a0a94269c28d0ac9133e44784d6898f0f942ab8052893b15d425b442d8c6214d2209c4010b12101a1f4c14508010cfe3808eb11d8a3b0476b8ed30b0a0cfa0f7c1ef082d0f86259806a878b385c27943b1863a131a1d5c99701050dfe1d4880e819b0334564436f95763384325820c86d70e4c21b842c867f0d8425383150a0a09c419f825a86bb05243e642cb953e1362160cc49199a317434a84e4854f271c44289be854717e422c40f981f203bc07986a08537090c14282999d8a16e41db8670852f0a14762428380721a0a082c1050d05065e6668abb19c2192c0cb408f8526023a13fc4f30afe1b5210bcabd070e353a047c037011d00c610b8a9f00622af413f814b157509fe0ee828d04fe12a40e7820f819208541074217852e0a0c10b85bf104a27ea14bc217050616fc3d587a907950a0e0188abb05050a3e21e829a85072c24146814b0506180c55e428383d20ea406380c90b9217fc107427d83962802021c0430e21097667e8416842f085c0a58aba844713f45004217957a07741468283054a2aea107c0c70e621a642ec420386ea1b420e7c10f0d8d033e39d8e650e02090c2864031819e00c454f882082a30cac2a8406b9c2a13ca018c031017610fc18683290646193c13e8715039e0eac03540cf819e00c40a88031065610fc05d830c82a32a7c04184fd006e27ec0a882028417083c2f942038532133c0d186990aa1067e1bf877c832f09a41c5415780aa) (q (ReplayFast.packedGroup 6 0xe4c217835d0e620b7c1ee859686bb0d7455e407f888a00dc2e1406d80fe01b41b544c586b2111c262418f89b2063a2a7c0390eaa0612262c3550072131434243af875e1dda216c35d157907ce273802f09bd044e55e80c7019207cc08943e98d62252c21642f1820207120f9c3a903e5016634f819507d20162089c11b019209e413b827504de13e40898a5715761e9c398821500020b7417888a906261f3c2fc84b7006a1c2a089c0c7019209e408984f90236032413c866d04de20943d587a9157a1e5c398800108d20c4c371818482271ec454f854f0322044c55e47b58bae00e40c247b1953e1d0439f869f14ae29023d3c5cb1579044e0898aba8a9f0b744fd802f0a9d1e5e0898aba8ef7223c53f89be8e5f1e9c55e47299caa0ab228bcabf1c6a0d6c28b43818c4e0e02213c28d0305075e0448238819723b406588ef084e075c50689fe884f23b447780cb03ae28342138a371401109e3778a59107a189c1648abd03ba23b447781d71152190409981b5054a2aea065c0cb087e20f42238627060e175c34f8abb0dde2964476877b059223bc394877b0c8204cc55e82a5059f07740da40cb875a0c9c21386ef14b21d5c065883d081e0b3c50a84e70f2e1ec434642cf957605943ab83ad064e109c06488ed11de1ee441e80c9018e032c28582c70f6a175c397869f012a0b3a3dcc4df08d200bc0d282e90e620b743a647b58c4e0c1c34588ff0b2a10023d8c8ff0ee51e5e50a899886d72aec0db8ae303710a86228836a815737dc701859d054202aa1cbc39714811e5652c87708f270c9c3ad42cd89de0b340cd479183ca2af20b4c6ef141a05a23c0c82b104a1dc2328ca5b14ae19441ce8abe8eeb13f45024717863a1c5a05fc0bf047d1bee07180dd0cdd1b56121835b1cc9115622a80710b8d081645382048ae323a43e5449d8bf215c44dc43b187621272074c0e901ca0474320467392ea0cd230bcabb0a1e19ca26cc0390d15072622781c8899f1a7c26c44c3861210320fbc6170c5607da0cdc14f0cad03ce07980eb01e2066a118c23119e602c43678ccd162a33d221cc7950df50e2e41a84c285630ac455e41e18262078201fc03f15750cce0e58438826b0ccc09a427384e60e2a039c0e300e5090641b824088ef0374267431f88ee2aea0ecc31f03b1077e27786d4820f077c083422389de088a2dec8e90b791dc65228b8714811786421878084e3120c13845cf91d617821e8c4370b9d01d603a83d08e9f038c0748a7907351d160e9823e87ff2afc17083ff0b2d193e35a864e8e87112c3fa4235846a1f1a131ca1314a2098a2c0c1f7157a02341528581047d0bce1798abe80d301a43c94739942219721f4c08d047104ee09d86e5133e05a41f4472b94a21e42198c74f06611bf60db80270f2d156e506823684c7210c13142d585aa0bc2100ced31e12080214ecead0ab5090614e806080af018c02b8240824f093c093455b9d62156a2c5c401033a18c4356413588fe04d2261c8370b16130a379c79914b22912169c2db05a51b5e55f82e10da202a42cb46c982ca11fc32b455b9d7a0edc36442f385b60f3a16bc2d705e5106e55f855b08361b5a0d9cabf0aae0e741e7403f836606dc01f8738804f06dc01381ae8db7017402183d68da71ec455e463b95762af428d8131035e00fc38983b9011a0afa110c07504410f561ad8e68872b2afc1ca82db07a917d652d855714890f960ee828d07c9057e0e2868b0d0a01e422383ce822707740af81130b9517760f485570da514e6448888f07e5148616a82f28a0b15b415644dd9cce090a1c4c7990db50e062628504833f093c128819f07020e240cc44c38bde066222ec19900b7016c22e4477837604940db43d980c60662141c3cf06a201e414141db9576053c28a81da80bf01d402f83d88537132c72a8e690b4a1cec1368e3d1ca2399414d43d1957e1bf41e8445d957e018c37e845c88eb12b455d8ce119d21caa22ec06300b60f4221cc3cb01a900960df80250a750e2e12f84ad19d20974274437d957a049412782a504810d1e55d86070a2a2af455f8521025600fc0da82eb07720b842cb433f81da272419f8690841717cc10585e50d510cfe0a1899a864b113c22481c084672af40f18543048907ae1fa89771195076e0df803f0365051e17585cd0f6904f644789711195035e1ce8776808b112c2fa402d84be12b4674825d04d20e2c10b8d1b08ba076c3ef87d680570ccc396802d0f561ea40f58a9f0de62af43b8813d01ae197c41b8b45054a181c015858114e629a4261837d038a1ad435b863a80571bcc0a38a9f0e86291c226802d0f561ea406b847708ea1dc441b865f09ba0f2c39883b5055608540d0804500560c4c2ee888b0d06245c29c41478de6035c1d6844d08ee11d43988424805b1bcc3b880d70cbe2d1423b84750e5a1d0c54f8419089a29cc55e8581106e0a940b2840f027a20bc0ee8731108a08cc30381470ee60c94520842514a60d1c10a833f005a10e40ce46f381ae1454273875a8c7718ec1e58a0486fb2af42ee872f06aa10f415b874510510d1e52683cb140a282431d86f312ca25b434283470bba24441be835484732af409882388ee3157455e474381ae11cc28a816509ce137a0abc15704890ec60f18abc869f074c3a140d78cbe2a7c41b878101ae) (ReplayFast.packedGroup 6 0x17c55f80b9000a03cc10580fb10461dfa07dc0c5000a03b430640f3957a017c55f80c70192172407d8133028a0954079828a81f702ec06280b9000a017c55f80c9018e0f1c2e4866d01f6067410e860d047a25c442a8628847b29bc40f8813104621142fd84e11401082e35980ed103a205c1788412828b09dc13a81b481f727243d140b980be03ec0cc80c70192172406283c7157609e413b827514f202e40a28575157905161238133022605144de41718a3a0cf42fd81710b1102e655e8003157e172412a80f3017105a60df87e281e7271c4e485f3080218c40794145938e272430640fb957609d400b83b0816f0a9c306405f80b609dc1378557073a02dc38780650e62025421b805e816f031c06485c914f202dc07d80c70192172453c839d0aae0f1c0a289c9111e26fa0a2c0c5018e02ec13c866d04de100417081450656008c04186cd00ca16e40af414585c210dc200860d103e204c4118a0102be13f43e240fb833209e455d80c7019217241e38a79022602e406280fa8227207c4118077140103ee4e4860c8173223c4df40b7910e271c4df40998cda02ec0628065018e008c3988095013203242e483c714f22afc153888f043a26fc0a284370c1a10040d9881f1026208c03c8a0109fa063a04cc0c500ca1cc404a8001018e008c55f80c9057a016c13c827704ea09bc04c8115005225c454f8a5b04121e0c3b888f5103a1ea418982bf01f60cca04cca9f00ca1cc404a80c700462afc06482bd018a02ec3368a79054e087414581450c1a100440f881d10261dc42fa898302be10dc5008039013100a655f84370b2e0d5c0548abf00be1b6c0cc802906c9026626883508083165c55f8357056e0104089837900c6106c2b087f1017101de27e8a0d0bdd01b6036822700ee021c1b5405b8f32016a048c383070e1f5a02dc0c9018e016c1e38a5914f21f3a02dc05d153e1e5413782790132031c06485c9016e05a455f839d00b610dc21784fd141a0fb4048417392e2082c14540c1817609e4336826f09b2063c0c280950c79024655f8437073a02ec41a827904ee09d4336826f02e60d6401d824880b7017454f879504de19b413c8099018a031c06485c9016e05a455f839d086e10bc4bb805b0182207c04881ca81832a7c50040918c6e1aaa02dc0c504f209dc13a866d04de00043988a0100ce019455f839d086e10bc4bb8abb103e1cb435586a9031a02342f881bd0e4601a455e81af018214f42b7873700b602442e282e106ad05a6062805d02d202ec04c88350cda173c29181c512ce25940b7823d067a21143c282f310f2072a11eca670b9e11644d086e710f20b140e580ff13f905be27e816e816f05a435886b30d6a1adc05b85f314ce0dd45058a070d76092c53781b1100e0a9c20040b7957e1adc35a883502d202dc35d8a6114de10dc3b8823d054e100205bc6b30d622aec1bd86b30d62296405b437b88021bb4383423d94c21bb440385950f860ba403c81b282d329fc42a823c816f17cc55f87710f82267c0b4839d05d2047421b818d085e0d5c0dd80b70db6113c2a5437594ce1a8c3c6845885e7299c35186271342055419e8413020217cc40183e88493063c33580a900f20f3c29e823f048a01c41ec4173957e0e7413c827704ea09bc16d82e10e62019403380690d8a062c124853d010e11720b7c0bb04f219b413787e5038a025431e85b88133026413b82750cda03143988a9f09b605bc242879482df0cac4b8860f111e1c5c4fd80830bca207c5058629157a17cc3bd89bf0aca29bc2f640498b920124360416b83820632089c37506f6014a02ec0c701fa044c13c82770cda032405d850b08e211e454f83e1075a23d447988e903962afc1458a010ce627ec45482ef02d613f419583130ac6069455d87710e6210dc173816f02e60bcc1ac805d07ae197403c80a90716063a237c64b00590f862858a9f08f2103441287a90f560bba07ec0c701fa209441381130f521eac064850b05df0f2c4fd429b80d21cc207ec27904de0a6c3968abb05de13e407e42ef85362aec396827909f20bbc0df867e85df032408980c708f20a6c3a0873f05de2a7c34f85be85df2afc1c982eb05ce10dc2cb429b8176031462e80c90226031c23c84711d7a142c13c827704ea19b413786090c4a0b043718c490d2a2af46668e71153e378c27c875502361b140c28039053613e454f839305ce10dc23789fb11520cac2178359089e158c1f084cf0e160bba1f0c19f09910a6e719829b106a1bdc31384d912ce0ddc5038a00853703dc12f84ad016211d46948d25099a34c426b82610ea2002c00a81fb157a3c2476f8e491a360e1c25887d71bd61244702859d0e7a0d1447788ed053627ec4548a010796265c3208abb19c21bd4325866707c11d5627c8a9f157e0e4c173843713f60cac01d82eb0b2d1b8e13a82770226031c064850b08f2182454f84190f9e2afc52d82e709f212f437189fa8863113421843e18d3a0f82385c9010ded1b8e19587648c4b032408980c70a16283419646098c0e2aea2d6c6fd0369003627c8b47001a16b22e6c72d0ec5008e04c8023032110b627c85cc8227044c13b80c70d322aec21645cd81fa173417580350c110f76063832b0e620cdc000866e86bb199c05542df91ea1892089c27702262aec55f843705ce))))) (q (q (q (ReplayFast.packedGroup 6 0x62a036ca3f0ca22922029c8f311ea072c5c38a9f157a04c415f823f09da09441dc806d105e088c1c540338176031454f8abd157600a40988025001209e413b82750cda09bc3068401103e204c0298971153e04c404686a70be2179402081af06ca0c0c0ce832b0a1212fc0d3839908ca00cc01c84d90a3e071403c83e70f1d014e15f86c1047e014c3ca85f911d20eb455f824f04a2017c398832305ae054c036c6fd0a1e044a029cabd02621b0411f85f9147d01062f8830313f500a607f8abb157a0094004827904ee19b405d80c500822a7c53c8053005223a447a88f30396017c398832312e20a9c10e80b70b16100440e88130be210dc16d85f5069e0f3c284806c805303fc0048abd019a00a2036c079031d00a653c80c5153e19b4523840d14a22074014405381fe09dc00480c915762af402f82bc808303bc0628025008220743064041818a2a7c0808a9f01fe29e43368277157a02ec0628141000609bc020811500f2014c020811500f229e454f866d04ee2af407f80bb018a0504001826f086e01b407f843711ea23cc0e58a9f0d6602ec063866d106a1a142ea803906120694398869905b6088c1a8406d8bba17d403681b280a71b641c48a5b0bba014c21b80d68203103435989710bca24dc35340d785c206ca036c2e100a5010654f866d01fe02ec06281411576111c02088f502022aec07f8009157a2a7c2238a7901ae032413c8275063a07fc229813d0a960dac095806d0e6104f618e845301fe07fc0648abb157a002413c827704ea09bc2a485670e6e07041b5812b00da1cc2080c971111e179416c813d119a0f2c47281a506ae0b6c398404194f2035c07780c50176031c55e8025001209e413b866d04de1b641c48a5b0082204c30640418a92111c3598003028a04042ed867b0c5a136440f84c70082007434c822308c90516345815f00f217741e980a500a50506077820b0475045607780250cda02ec062810510261acc39a841281ff031455f802501fe2afc52b8abf11d20d9a07fc60d103a208c3bf40fb8fb61bc44d084fd0305026604c8aba81e705044cd4025804a2af204cc51b035d009607d800904f2073c33682770012032404c80c7157609e413a826f0e62009454f879914b21e540ea864304221302012c0250e7e1ea402d4025953e06a40798145004a2aec30b833702ee066a012c323004a20943d583cb13f503ce54f8abb01e612fc191850f022903ee4e4828a804b29e454f8abb026206a40a98571037e009c55f836501f6009407f850882a715c41d78abf05ae17d40294145953e12fc0bc861681e7000454f8abb01e620943a081cb00b20c2416f8abf0bd21eb2079c0010d8e2a7c55d8323022a143c28489fb0bde0f2c45480f30f56016455f411580021b1c55d8131004e03cc55f88e914ae29e423b80a681e70af416b87ba81332aec13c827502620dac28d81af06da0da40b1800904ee026407986c7057a1cc416d82fa81ff2a7c412873f0e820e6a07dc5730e1103ce0ba81770e05026613c8009157e073c004805d14ae09dc474827904ea058c3988a79069a054c18e865105a209c429082e902aa13f45068abb0bde1c82036c31d086e0af416d85df0eba0d7c1ab405f825617fa02dc6f5058501060878234807f17c409986fe805325c4339862902e50026014865500b6017c01f8abd157602e413c8a9f0052209407d85ef0012111c13b826f13f61c1426d8abf01321eec00e86d1040609644b88638807f016c55d80b900be2a7c13b826f0ee2296c52b8abf013205a4387819905c212f2014c029007e1eac1e5403f84de09dc02f803f153e1c1404c8029157e29e41958abb00b609e413a85f509861ddc112874108ee07fc55e824f00820b841dc8077140100fe02f89ef00522a7c45488a70fe6130a014c05f153e1c1455f8a790f5217d408a400980be2a7c0048a5b0ee21ea43d583cb00be2a7c0048a5b0f0227ec02f8a9f0012296c3c080fb0ee22af43d4805b04f209dc13a826f09b613543828747157e02641d6830915ce10dc23b82270dae01b412883b9078600fa004c02900be2a7c079847f0012026452b878113f5002602f8a9f0012209439f87410985002602d802900be2a7c079847f04de09dc05d866d043e01e413c80fb13fa1e8450385b90d06204c40b877100121caa079c029018e017c54f80bb1576016c13c82770cda09bc3828a79157e026421b870f044a087c03c80f3102e1a1c08286b10be60a2a079c40d0e9e0b7c3bb81cb01f603fc55e81a5049e008c07986d707160a0a07fcabf086e2a7c2618477063a1b5c3da838b0d0503ee26887d28053017c54f80bb1576016c13b866d04de00a43828a79157e0264112821f00f2045407d8817060e1a1c08280ff0d620c4c2f9888d137d03ee21b8a7906562a7c3bb84c308ee03fc0ff8453061e2af43f1825301f5045602f8a9f0e0a2afc21b8a79065606943ea8731085e02541f183d680832afc21b8453008100a602f811506562a7c014840d0f521eac1e54115953e23a452b878281f71cdc0e04029957a2afc1d6827704de016c04c821f00f20894387827904ea093c01480f381762aec04a82e10e6206640d281690e3a0c2205cc01f003604542e287e280bf09bc02d8abb00be09dc13a8abd06220454127853d0449017e05d80c50cda) (ReplayFast.packedGroup 6 0x147c2f980c50802008c0338069035e023426a806d0d55008e06280c70cda1cc4011809503be0d8c1aa84c506b200e44098447026e1a22053c44d06e5021e3558083811a1fda036c81f13f5011e01f89c713922aec015827904ee09d4336808300da029c25484af035e17c446580470802021a053c02b007e26e4099806d0106271c4e48a9f04f209dc13a866d018a100409e85f1035e13544fd881f0d56118c55e4099941a0cb2036c02b007e020c19589c713922a7c13c827704ea19b40628401010e26e4099806d027a12fc2f884d5035d01b64e3866d1392031455e840115762a7c13c827704ea09bc0998463027a014c35585f10bca01b440f8813035e17cc28480c10c460202043c4a9095e06bc2f8813c810700ac01f89c71386272425589b90266021c73880c5017612ac75e85430012392402e8ead04f209dc13a866d0106031419a8401153e150c55d827904ee09d43368a0d065a135430381af004e17c408a84070d5a04a440e83cb09da10640d284bd012a1cc2041cde30105021e7388ce10462002c02e8a9f0056150c3798d1b1a4e005405d8c4904be11d435e803f1392271c24980c518ba2aec3ec821704c207ec25589b902663af478483b70012392475682790caa333432586710ea6378c0ef85ef010e031455d802b04ea19b426a86690be2232c203881d083203e2043cedf13f6145c412841881072a7c3798d1b19c208c46938c4904be11d435e849318ba2aec3ec821704c21d44005801503f63334325867101063b7c26a8669036e17c4203881d00a6106404085c481073c2454f83b70a2e0fec20c88ef0f520f2a01fc03f1382020c55e8a7314d217e4062803f15762a7c015827904ee09d433689bb08fe12bc04c82390be204f43a586050d6e207c3fe4083818a00fc55d8a9f005609e413b82750cda09bc4dd847f095212bc11c81af011a17c4352881f00930514500403f809200ac096800900ba09e413b82750cda09bc06280a702662a7c1b58abd00a606d411f80870106280426a803f004e1bf409e8431000a1acc3588abf033a050c22c40a782662aec02980a7104a1cfc3968152814f04cc0da8a9f00a62aec5008a0509aa229c0d786fd0fe617c4002813d0802016c06b4083903e181401f88c30105012609681331576002413c827704ea19b41378a0d1416281c024881f104a1cfc3a089ed018a057c1b581bb037e2af42188463157e1aac52b869f0b360ddc0534049828203140648a0d005604b40998abb153e09e413b82750cda09bc55e805300da118c0a289bf08fe01244fd88a711520c4c20c808082bf2aec029815381ae01b20a2ca0d153e014c55d806d000a0cd45038a0b14d20ddc35686ab0be2179440e8845035e035c04086bb09aa016c38c8965033a22c40d54141818a03245038a0b005604b40998abb153e002413c827704ea19b41b581bb037e2af42318431157e295c0a08133157609e413b82750cda26d404c80490e2620743e74141937e0ddc356803f118627ea09ec6a90d5a02343a2412d805617e425589be822b291c51f872b103a1aa2019c00f053500ae0158aba805b346c6f18667005a37b41cf402b819209dc0158215022900ae019827700120c74015844d04f209bc2178435087a2af408a873101de1ae417c834906961edc0c385c508221e1c2bd81c0822b017c55e41018bf215d452240ff824a06ec1b5402b80662a7c07f802b097d03fe2968abe81f32afc21b839304ee09d4303834705d6123c398403380ba09e413b82750cda02ec54f80330e5a20dc55e80f90256149c0da811d0bce19cc19588a9114e0c4c3b1884501ba2afc1c98437085e1a5c2cb82e901ca1d3207cc66d04ee00cc06380c904f209d439880ef0e5a2a7c55e84bf141a00043f98337042a20dc16682230eb6144c28180f90266049415d89b9137611a42fc89c9096e000c00b86a108b60e641698abe81f31cb454f8223157a06d402985c5037217c446683b904a609343af845681cb081c29f40dd941a295c2f0840f004a08dc4b2845b067a0f2c372899e806709d413b866d018a00cc029827904de01b42ac80ee81af035c54f80e501ba020452b869f0c3a160452440d781ae0202077c0c701921cc434c821505a9035e1e588cb0b361da2040cabf072610dc1ff406d836a2a7c2e2818d0102066401a818703be088c45388250082072a029c1b504a22af2020c1b5157a2a7c2e2818d0102066401a81870446207c0dc85f1007a18142fb823e806704cc05d827904ee09d4336826f153e19cc55e8131024a04ac4dd89b901f21cc44e489c50bf21004019881f103a204c42283230446010408e87a500a6088c0e28039030e064c3ad89fb140213841f54053957e0b6c21b803b0aa21152020c1830d8a00e426c81c50d0a01e455f844705d60e52019c7310002031420080c9042a2a7c13c827704ea19b413784070cb21aac2f5808d0c560c4c1ee81cb0c82088c08e86c505aa0eea014c12d036e05dc29340258bf61202004c0c5153e00a4012827904ee09d433689710012207441287ab0f5218341e5800511062af4020863b1195002654f8abd0052002413b806d0066001454f8abb0052002413c827704ea19b447488f511e60eb455f81cb00a610dc11180d7064e195a06bc9fb06560fb4217406d94f201b205bc081010e)) (q (ReplayFast.packedGroup 6 0x9e413b827504de02ac0398de31bd612441e48e4906b603342d285c900bd01ce55f8a57016e01cc2d2805e80d3031c06482770b921944039405f8b1e378c6f584b309220f247028a9f112239243368ebd00d23c242ba828f0b6602d472488b7118e38346fb806b0ad6180c02f40b58c0a1de405a8605051e151406082af046617bc227844909ea1df2060c6050aea1514157828f076208cc1f98423083a113c0cf80a506ad02d61d48549055e15542278449041205aa055cdeb096612441e48e051ce20edc7568f0900d23af44d98419157e38d41ad852d019e37dc1d9407d953e20943d587a905dd01ce06380c900ba09e413783a90b9211ec0f0854d051e02d410782e90fb603ec0c6834b064a10ba034c4a30fa20ad202fc56d0e5100fe038888b110a27242f98401080e1aac45e85eb0c561c640ca402d84ea09e401f8023110a39c405d805d08fe135418f84d109b62a7c67082311576192c66686cf19d209746948c5d038e065c69284cd189213a413086951a6202443a98ebd018e03241e38f09001600540fd83b7001239247568de31bd61244702859d079200b42bf81db0a5a03dc55f8e330b4a132c2c78e550b6639a439d87011d8a0a741218e651ca238f403584b301de20d4313807d08020302016c0bb18922aec3258ce1199a1b3c674825d18ba071c0cb8d2509d21a5402e8023007e11fc6988091046234a426682610ea6378c6f58491001600540fd8e050b3a0f2413a8279112239c426a831f153e3af406380c9078e3c241db80091c923ab46fb8dff005a09d413c803f004639c405d805d0cda11fc26a831f09a2136c54f8ce104622aec3258ccd0d9e33a412e8d2918ba071c0cb8d25099a312427482610d2a34c40488753018e03241e3800b002a07ec0048e4904de295c034805d14ae378c6f58df71bfe1244702859d07922a7c75e8f0901761a54624888b18ba192c66683b70012392475682790cda09bc02f82e9086e24141a887bd115217ac3a0876080bf38cc2658e550b56163c2d9807311f2397c0558e690e761c04762829d048639947288e3d00d61a741c3807d00bd01a60348e33086e03ac48080d7034e19e401c846481af017452b80bb0046221433982790cda241c48080f913920cfc0aa87db14d2282c50380d681f319b4200865910260302075c88b0e661ef44d288a90bd61d043b080fa80d3295c6f18deb1bee37fc2488e050b3a0f2454f8ebd1e121a5462e864b199a0edc75684cb00e6395447785ab01f2163c0df85b301ee02ac73480690e761a74380806b1d8a38f43ee829c805b2afc71a835b0726132c2d28e550b1e39a42d9873b0e023b1414e824303a201ac7058e0d071a09641c382eb010a00b407583f281df346c1c3866681d717e437940d78cba1e82039cf091116192c66683b71d5a1ccc3de80ad134a038445480731a3602dc1c3835c80fb017452b8a9f106a1dac0b7807d0de501a61c3859500bf346c333403f953e008c4458abb04f209dc13a866d04de01a419384ef0eb6017c40e87ab0f520c4c19985eb0bde041c01c860501de00fc0c3405f84de09d413b827900da008c55d805f01920174448827904ee09d41378731042a03bc2ef8531157e0ba452b8a49134a03ec3ed8035031a06640c9805280e303ac038406981ae108c0118abb04ee017c277875b075a0174448827904ee09d4137873101de14c42ef82e9157e295c47780f9032601a207cc88b0816063401c811d0fb60ccc4d587a90f49035e1d68abb00462244004827904ee09d413787b7064e13bc217875b00da10f421b85130a062afc017834b030e06fc0de8408816f192403d84610b8a00d40c68187023a20ea053c73f0871025641b86f10f121c44207813f080206742eb86230ee6065447f862b06722074355402980522aea020c0810081021e2968abe8107002413a803280e303b43b6406d816e01c40da4049804e1eca023cce115763334237404386762b2c5258a48807f064c369402b8d760dd2011c0bb008e00fc2fc89c7139200ac01180430802230c024406980a61712024c0c5001209dc336813d0d5a019c041404380460cac0238abd007e17e44e389c915762a7c015827904ee09d4336826f018a10040348731012a010c2f88407027a233440f8813024a0d8c11184c4808700ac137866d04ea09dc13c8009008e00fc06280231392271c20080690e62025c04a80c9042a22a4453831306562af44d385f9153e010c015826f0cda09d413b8279008e00fc06280231392271c20080690e62025406482151152229c1958abd134e2aec54f881f10260124092806d0be6179411188cd11ca1312024c5f9153e08fc0d7808d0091010e35585cd0cb2023431581a707de0fcc0e586410a3e088c20e811d06b2010c0c6406d902619b40d3839900da13440c7803b00f2188c3c7406d9026207c1898a9f097e280427e89870182185432040698bf22a7c0338069027a02342f886ab035e207c024c4d50091008e0238abd007e17e44e389c9153e00ac13c82750cda008c0628abd138e272454f800904ee09d4336840100da019c04384db09aa029c2f886ad011a1fda053c27504f22aec07f831901ae02142e282b705ea029a06bc0090fed021e54f80090cda27ec40f808680db08fc09e808d0be21aac37f806c8047232c46985f10206) (ReplayFast.packedGroup 6 0x29c3ac84bf0eae056432f8763051a0f040e2869b0045029e0fa860114021d5c0ac83270cbe0a342d7840f0782008c053813b00ca0a9c2a0819d01e203b42404055851a015455d40a7818e069437280c90b92083c174874c812b025412140a586560a8204dcabf07260ffa04cc14b09a600240f240978216047c2448526812b39240e8408784fe01aa041c06b078a1f442b5401386920d2c0c140118026004436e4075938606b2033c32709bd01964bb842e80a7184c381402983ce04bc0c84027863a0d02012c03709de10fc19380a2801f14b455d8025157e2a7c0ec800f075a0ea403e85be801f003c01180271416281c01486b10d660ddc2f988c5137d00a605d8abb004a2afc011897703b20c742178447153e23040148053118a23042cd808680a71b340e5861d0c69009e0118abb004a076454f802680670bac03a81988063397472f864901ee1ba400180b6804b008c0128abd006214b455f8a571576145454f88c100fa27ec08081cb0232020a018c0010a5a2afc4768abb001e002455f8a9f00ba2af4349802509aa0264018802312ee09e413b826f04ea00cc2a2805300c61714116818d05da0194246848a80672a7c03e85be804b009404b80330e61014e55e80850a8615140ab403380ce009417a827904ee09d402985ac804b00942a185f9004625dc0048abd15de025454f802507b6150c2fc80330a5a2afa04ac3f7075a0e4c329834c806702ec0078023054e23144df89c9080225b4339851d12ee19b420c83fb038a1ea434f831d0baa10bc2a085f2804b03140128a9f103220e4418800f00462314460867312da01645038a04805323044fd4025812a00945038a0b001e008c13a80090cda2324462867312da016435a88450d5e0234019402594ae032454f802312ee19b418e8025088e00a2012c66d00ba02ec54f802304f209bc012840f0d660414342861d0072175404d873f1182281204dc593023a06142688026804b02ec33685fb00ba295c3518a9f004609e413780250d1a067408e81550dc221e401384d1030a00e41d28332812b14b455f4059867a0e8a014c42f075a0ea410a8a41034a020c3d5881d104a023446488c10d5e1b2c33b80d4804f2304501400f953e003c13a8abb04ee008c33688c511821cc40d280271576146c13c827704ea11fc0148134804f01f437d852d157e166c02c400f804625dc00483a7000203240638301012a0cc425484af0956003c1fc808d004609e413a866d004e125c17588c100fa1bec55f871901350256011832f00120e9c13c82750d722aec04a857c8137119c0ca40958a360c044bb878700c6125c3a44073852a13ec29b40718b3a167c3e88e0280d3097c1344063813602941fc405f99d2097202ac1f50a690126376815d100e200435d899e808334f46a9403b80aa018c1fa402380462af2016ca9f00e1008e54f805d005a008c33680c5017600ec13a8673106e03244458abb04ee178402088ef00920aec2344049881e295c09989ab136206d437c842904aa23fc48181b1004a1ce433e4041906e103c44588850d26010445e865480831d2c024881d0c0a1a943548139080e08e423180408093295c52489b1134a0aec04a403b804600b4448803a80831bac2f986b70ce61a442fc824504aa14943c5833b0e562a54131817d133d00ee55f839301322aec5068655065610dc217804109aa00ea020cabf086e0e4c02e827904ee09d42ef87310256172c0da8697023a165c17480e5133100ee55f843707262aec13c827704ea010455f80c7013209dc13a8697024a04ac1758731157e0e4c19b843705b6177c268803a8083165c17082db0e6204ac024402d818a00b201fc1bf006a102a016cce104622aec3258ccd0d9e33a412e8d2918ba071c0cb8d25099a002c00a805d076e008c0048e491d5a09dc13a888b0176312434a84e904c207ec738802d1dbe2a7c6f1875100fa017c52c810100e6002402e802d153e01f402f8a59020202ec41a8ce104622aec3258ccd0d9e33a412e8d2918ba071c0cb8d25099a312427482611bc61d4476f8e71001600540fd8695004619cc1db8e491d5a09e413b82750cda09bc01f8023157626b4034403f9d7a34c40488deb092238142ce83c9007e207c42289fb140222fc45688a91416281c6fb8e0d1bfe01ac3018e550b5616442c7873b0b661c047628ed70b0a0d841328809094e3b4c7608eb104860744053869f07d625943a1403f906a01f454f888b110a1e1401f81cb0082186c52c8a3303ee18bc32c850d0d1d01061c489bd11de04cc029804080e73c243e780ad1a6226cc0488ebd0a2e029c477807183960bba02fc02d00fa33841188abb0c9633343678ce904ba34a462e81c7032e349426680bb189213a4130805d1bc61d4454f8edf1ce2002c00a81fb0d2a008c1db80091c923ab413c8047017237ac2488e050b3a0f2402f881f022627ec69880f7117e22b407785a51bee383425980ab0b1e15ac035856d0c063954734873b0e0216d41568ebd135a01a202fcc5d0176312434a8ce11576192c666805f01de34c202fc66d00ba008c05d802d153e00fc0388c5d18921a540238ce104622aec3258ccd0d9e33a412e8d29038e065c69284cd09d209846f187511bd61244005801503f638142ce83c900fa3b7c73880c701920edc0048e491d5a))) (q (q (ReplayFast.packedGroup 6 0xe4c34a807f140638d41ad84f9106a37dc3cc8edf1c9204043e78d3101da39c403883450b4a02a4045808518ba02446f581371bfe02bc0d481bb022e062401c809d02da02e4310879b00d6025475e8145063502e6075841f06ed02be1738563097902a61c980f505d60494135823e813b197c41a8a9f110a222c200866f0c3603aa047c2e7153e13e43b285c101b60c8c194811111a2064444581a30cdd01fe01e8553000a10dc3618213027d001601e8a9f09f200dc41a8abd0f3229743138101028601fc1958765086e00142e182a500720c1c48083b1148101fe55e82a5026a197c54f879914ba0044313883507560464164866f03c61a3c233403d953e13e401b8abd0f322afc52e811b020200f445485c1054a01fc55e8a9f157e00f408d84f90b820a943cc8a5d020200dc1d48005076101fe3b783ad000a02e40cc8085027604cc05f40058cbe0cac27c88350f32001417187e707020a0404e80a90796178c233403d953e1e6455f8a5d0022189c01b88350cbe2a7c501811b09f2183c505837709b2109a01bc103157a023c01b807f021202bc4538a9f09fa09f452c8223072610fc19587990c16290440f8065007900de0478abd02061e6454f8a590202050c08e8abd011e2a7c01b860b026900de501803709fa10ec04d85c50a75023e55e8103153e2afc09188a701ce046c04740e781e613f413e860b01cd048e55f8abd0c1604d2057c0af014904261958a9f0f3229640a180370202054438182e90b2a048c00d808508060d8c0844123806e1114195829308c90476042840301eb14e40f540f3887e0cac54f879914b22afc0088037020205441a982e90b2a14ec0dd84ff06c6021407a873f0e4a269c07940f591522afc54f83cb01ea1a7c30f83a90a661054084c539023a0fd203fc32b00fd02263db84eb05fa0bdc25284a1011206640c88109024608ac2804145824e0baa0a1c3a1072d0506442816c827f052c09e40879bda37fc043413d957e0b9c1c9842d0b2d006600b80190f3d04ee3cc88ed11de1a7c0e58724826f378c06b412d8f3204b203aca0700e9047e08f8d3880cf053c0334135953e1c6437d84ce81ff1adc35a80fe825f020c71e412d953e1e52095c2c902660b3a094c31d001e0d0208fc64b1059040e55e8b570046079207cc2a500120a1a076c82d01d9038e19380e281af37ac06b40eb8a7600dc26c40d781ae03aa04acf091c6a2afc71e8e5707aa1cec13681030f2a025207ac69f0edd039e477876e81c70cac4fd40e1801e356a06ac0e101c603e2008c4190022292204bcdeb01a901de6f684b28003039c0088abf075a059c5148abb1116126c0008327157e10dc217848902c2155c0f680970e12026c08f849d00660b9c099807701e90006000873081eb03d44cc40e79116000419380e7114e1c6c55f839d086e086c2178731091207e408fcabf073a1c241ef8596823b25dc466411980221b2a08ac14f09de17ba033c4ef00cd044e128822081d7157c07587d11bfd043e32f8772816f02dc20b8ce100d1042e27c853a820f317434a829e82070a1414c40ff88960cec52240fd8c96204207dc14b09a503e6331883708f903b655e8d31070e34e436f40a7814e056a075ce1b099503a670d860281cb386c1e440d78ea63812038c75100e103563a88e0481a708c4694400b8462002a058c0b11a4d033e0588d28819b02c400540c189ca12c205bc25f093d02d612f84ac806700cc55f409184e60242014c715005100962ba8024812f058404b40ab823a153a039c44300e501564548054814f071c25640a3953e12fa02ac5eb0779010655e8d31070e0102013c3cb13f500962fc87ce8027151c39785c88023029c02a8a33147a28e447488ef11da0eb4009869f004a0ccc55e85750e820bbc1e58a05034200e455d82a50ba22aec278828d02b2060c008810f078e086426040258e820f2c17783330eea281401c83270e8219cc2f5865f051a39c455e857503c616bc75683b7140e282c0138df70156378c66686cf0162002c68d8d27002a34c469e8abd070e354c18a83271c92074c4228abb19c207bc210864b0c0e053c38685ef04c212dc1588751003a00940518c5d00e2380c3cf8c490ad210dc70c86951bd638cc1e484cb01de37fc2d28e55010e15ac2c785910ada1cec06985770e02090c15485b51d6216347638ed31dae12e41b0825b101212542c1805b1d7902ae4178159018616e408788310cea0dc4354808d12ee144404982ff07dd016e3648766804f003c013401380262af40f28aba80272af451c8a3d014e23b447780ab00aa28cc47483ad039639c46f18abb054a15d43258277199a1b3c058800b1a36349c00a828d034a392405d800f018a031c01180fd04f2032439880b9189237dc62e82c104ce1a644ba8ead00621a544b6806502b6105c1db805b044610dc35e82170d3a17bc719831504c216841a287510b4a380c2c78e1909963954734873b0e0216d467080471bd637fc03580130266171c69882d501de121c2e4856b1dbe3af4282401380b6038432f80e9084e004c01c80b5054e26f4200851d038902d62e485d88157029c47688ef157a2aec0e58575054a174421c40a79576052c2698abc80ab23bc47680550d3e06842344055957a015455e8a33147a28e45c288ef11da0eb4300883703ea) (ReplayFast.packedGroup 6 0x2af41c38d311a3601dc0978e51005e1cec0228036805715dc154802a801300f4004812d009d0026027803d00122aec02c8437073a086c21582ab065625dc44788cb0205016601e804f0b7a2afa027c03d00062aea026cdf70136378c32640219bee1fe4010403d957a03ec55d403b9d5a0edc026402b807a3ab41db8059005500a60128037012600a475e40379d5a0edc01d8037009d00ae05380a5013d009614b85b70056096c01283b7014d020e03b812e80bf3ab41db8082808b0d0c26e864900f6017c2bb403f807a00fc0224057815a03c402b406d9bee01b2027c02b014e013a056ce33157e0d0c0f880579bee015a055c3cb0d95020e01d8037008b00ac0538044809b191c76985b7009a02aa010cde30105004e1478483090a2af40f183a9157604c42b982470e5e004c1298699029210bc186844f089200840e081b88143004408f409f813e3b4c050825a8157028404f825a800f0d6c00340a9957633843258384811f06040bf808e809302d40248aba809b3b6402640a79dae0132052ceb10b19028676f880a80573b7c015409f9dbe161a01ac0e5006902761a28034813703942d24083810603a2035c06b1c7d025603a80fa808707ec0214069840a01a2049c32907a100a62358abd054a024c014401180222aea049c1e703ad016e19384ef00b5023e32e896d0a550236724835b0c7d022e6248c5d0d2a030203fcce100fe2aea044ca7914ae23a41a640878cc2197c13d40858af21b52040c35b08d9007607081e4802f005c55e801d0bfa2c1c25b407f80e603f200fc513003d01e655e82a503ba181a034c65f0e82072c189806880eb01740f240158162005202fc1cd1892317402f40739892041a036c0871c7901a630e82de80c715341df402988d600a200dc3930035017e34a820c807b3acc01e4059876e00ea02bc34309ba19243ff857680a33b5c7588ec100760802027c02504b5013676f85848097140c3ad40498c96017a008c64b002101160128264806f3ac401b40439bc601c201fc2850b6900f61428ec680771c042da40378e023b1a01ace550b5100be72a8e6a802b033400a400b80160052015cf090b75009678480a0803f15ec00f4011814e0972003c3450b4d000e0018757004a2afc0018007064e00bc01180c701920f1c01a802f00061e640128abf14ba00ac32f802312da25d413784ef0c4e20d40b28399088e1bdc2918105002202ac16382290092100201ac065075a0b2a017c1e5157900ae0128abf0006001c239805d0cbe00ac19383b5157a0a941658abd0c4e035430c883514ba1e6447788ed0d3e191409587268057000c02e8025157e189c41a816502360c9c1da828d0d7d0096001839300370ae41938024800f000c00380bb0ba5001e0038799005e2afc55e810300060c9c01580c3153e2834002801a805f000c19384370726019401182b8804b10dc0328022800f000c0b2879914b213bc3c98a9f157a0a94012803504de09dc011803f00da25dc00383ad075202b2003cabd000e06640408063005d00d60f28abc805700ac3ab80028057197c55e8a590f32000c152883500ba0594015800300ba126a015cabf0c4e0c9c1da868300722a7c273879303e6040400285030a26126417182dd0cb6032c1868425021617040a68183016603440c981e704ad007e15981c880371bbc32f883514ce103c22c8237021e006c4b28855108a05c200dc3210271004653386a30be60a8a003c08500761c7a001c003000e0e4c226831d086e10ba003ca9f00062afc00d844d001e0aaa002c3a9075a16fa001c0a302961e6454f8a59000e0cac0018143086e0194011845e80072af454f8005000e197c15286731152229c1958a59006e20d40818799157e189c0088a690006006c0158a9f157e006c52c87990202022c228837d07ea027c0cc8057082a04cc09d801e805700ac0e2852312ca111c4b380350d760cec3b5827d0d46116c0ce8121021a01d201ac0650e9500ae35886b30d6e1ad42f9802a803f11043f5401b87520eb43b7400394b21e6454f8003037e00d429d84fd0ed609f435187ee800f001454f8a590f322af408080370206280c38c860f03be282c33982a5000e2afc0a184370036077c0df80350a75006e00d81a9003e04940dd851f063e0274465897712da00f44bb80df086500f602184b500ca0c8c194822f007a012a021c3f107f202341fe8405008603fc52c81010d6a01640fa85190a0e01cc12b404392da197c33988350f322a7c07586af0c362114016804301260cec0b380450f7e16c201ec0510609006e55f82eb01ea021404d8198800f2a7c32f82a51406282c0ef860f14b220d43cc8627002204d41bb81190d0e03ac33789650386119c19d808d108a07d400388050489001601b8835157a13e401e800500d20cac3b283d105ce10dc1ac83510cbe0a9400d8069007a0174052401b827a05ec03c807f0726006c00f81250a3e0c7c02580bd009a013c1c8852f09ee0e3c06c83fd08920224294407f85ce158c25e40798d6218840c74069807a2a7c1c9865f0ce6001427c8037106a040c1738437011e01a452d8a55149e0b9425d84bd00f2051c0d484d90cba05042004069820600f454f865f086e023c0028037027a333436780cd189202dc06780150c963384034882d099a378c18a8abd054a)) (q (ReplayFast.packedGroup 5 0x10436f80131c6a035c55d864b0d2a317400680fb153e007467086670106020400a81fb00e2001c738873b04da29e421b839307fe005c042852d07ca01f46fb85f50b320064019401d9576002455e800d1a3634c46248ccd016e18cc1c3808b09e6378c05a80b100821b7c0098e3501ae1a5462e801503f601c432580111ce23924046835b013a1cec13680170686394404180ef19c1005e55d8abd01f62a7c0148010801b2af455d80fb153e2af455d8099002200342968df6801b002468d8d311892333405b8633157a0e1c04584f31bc602d405880410dbe004c71a80d70022023400a81fb00e2392404e8e710e7609b40064013957a2aec07d801100262af455d80fb153e005a009ca9f14ae007439f87410d3e29043d58012803b19cc54f8a570cbe038c4fd8223140222a44538a0b140e0c4c3de841911fa24044838a6906ee193c35d8689011e00e40294017957a2aec07d8027002214b4008835b1ce239240048d1b199a312455d864b0d2a31746988abd070e33843338de3016e18cc04584f31bee02d405880410dbe025c010808d0e7600540fd8071009a09b40064013815600b2006c0091a3633346248abb0c961a5462e8d31157a0e1c67086671bc602dc319808b09e61934008835b0aea39240f1855702260e7421b8e71062e003455d82a51579003618880130f3e3af42cc806b1ca20d0c14b800d007500460088abb157a03140f24011802e00c46f18c5d0056113418e8e71006a192403d8e3300122afc0448e49189202d468d80b10082005418a8abd070e34c462e8695002218cc36f8071157600743ce80d7013a2a7c0518ccd19c202a41b780830af215dc01784dd0b4609b401b803d004900d655e8abb003a38cc0048abd070e312405a8d1b016201046988695002218cc36f879d01ae2afc0448e490c7e005418a8071013a1cec13683b701463334054836f010600d201ecebd0a36049c1808748806b15e42bb8343055200fa015c01700122afc01880891c92378c62480b51a3602c40208015062a2af41c38d3118ba1a5400886330dbe01c47388e33157637dc05187af199a3384023864b01ae1934077803501063944017802b0e7609b403a805e80632af407d8aba805738cc02b4017802e00f455f802784761eac3d48a9f00d2009a00bc37f007a378c0948e331c92312405a80091a3602c40208015062a2af41c38d3118ba1a5400886330dbe01c403f84f301ae02746708a9f1ce22aec6fb80a3199a192c07780831ca200bc39d826d15762af40f18575002e39247388e33157e0a3403c814b012a00c43cf83430b3200aa01ecabd01f62aea01bce490012) (q (ReplayFast.packedGroup 4 0x2af4000828d00062aea002c007157a001455d400383ba000a002c1dd00dd000e0b280f90d01000600180011576003c3c8400395762af415281dd03fa001a000c001157a030c0034001957a2aec0038001003603ea000c00715762af4000824103ba021c1528abf0006001402e828d0ecd00162078a57000e0c9c388855b021e0ed402a8023081e295c00383270caa1e2454f855b114e10042a08313000a0192001cabb01f62af2000c0071ce23124670800b0012010455e83870d2a2aec62e8d3100e6028436f8043054a077403c8df7000239246668115051a192c07d809101ee016c001801b00ea18440268ebd01de38cc756858f004201b431f8e510e760d0c54f82971d5a0edc028400180022a7c0038abb02ca0034243848906162af2006cabb001a2af2005c00b00130124069400180122af400385af00020044009801b157d004e41b865f141a1cb42f387f3105e19cc42280dc80232aec0088007090e12241e68abc8023001c033814f09de04541d4832703d20a343328abd054a0f3416a83b0801b001c0b281e9051200341d4832700c2007c18b829100c50036003832709c6012a004cabb01f62af2003c00701462af407d8aba800f001c0088393101d001e00880091a3634c46248ccd016e18cc55e8387011613cc6f180b50162) (ReplayFast.packedGroup 0 0x1576001455e855d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x848a40400900000404000a000000004000000088020000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x848a40400900000404000a000000004000000088020000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18 j19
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x848a40400900000404000a000000004000000088020000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 77, 87, 91, 122, 157, 159, 174, 182, 204, 207, 218, 226, 229, 231, 235, 238, 243] 0x848a40400900000404000a000000004000000088020000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j19.mp hpred)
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
    exact (j18.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

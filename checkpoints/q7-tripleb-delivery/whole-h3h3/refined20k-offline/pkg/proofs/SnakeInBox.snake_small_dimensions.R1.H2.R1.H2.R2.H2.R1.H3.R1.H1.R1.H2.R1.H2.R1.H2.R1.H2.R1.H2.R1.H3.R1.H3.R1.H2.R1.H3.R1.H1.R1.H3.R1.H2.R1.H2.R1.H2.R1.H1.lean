import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822c457831)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb6565234))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x1021f43d85d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346584d)) (.fork (leaf 0x1d21e434867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3945686d)) (.fork (leaf 0x12e25449883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba15426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d44a835)) (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x19623445883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2b45288d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b819) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220438841) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61bc35863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21d439855) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde1ac33863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1021842e859) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11318d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1131c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1be36c6b8d3)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c456831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a432849) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744681d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x17a2d45689d)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1131ef)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744688b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xee1cc33857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xc21642a819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce38c63867)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2402803004003004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x18e31461883)) (.fork (leaf 0xd219422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d439835) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3345688d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xce19431823) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239464869)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c434831) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629451883) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32849) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d2394718c5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea39452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21c434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f460881)) (.fork (leaf 0x17a2844e81d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738af)) (.fork (leaf 0x1a625c49883) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1722d454839)) (.fork (leaf 0xc217c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xba1340e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca354628c3)) (.fork (leaf 0xee1a433863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xf21642b819) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61ac3182b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x73066)) (.fork (leaf 0x1be2844f88f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1b434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x114195) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xea1cc32855) (leaf 0x110619268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45582b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1021c437869) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d232463889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ee3cc738e3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x2022043e879) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61b435863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219431845) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa25449815) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426849) (leaf 0x20238440861)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1be17c2781f) (leaf 0x121812))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44888d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f899) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ee39c6b8c7)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21742a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de39c53867)) (.fork (leaf 0x19226444809) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e636c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11620c05803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x110197) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d432835) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be35c4f897)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0x123896))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433829) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea394718a5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb4561234)) (leaf 0x1822c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae15c23817) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021f43a86d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3346584d)) (.fork (leaf 0x1d21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2844e895) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1c61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1a625449883) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23646a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742681d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19623c45883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422644a889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635469893)) (.fork (leaf 0xf61bc3584b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x6d05a)) (.fork (leaf 0x14227c4b88f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca19431845) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc568ab) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842c851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c64869)) (.fork (leaf 0x15e2444788b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ee37c6b857)) (.fork (leaf 0x108a0f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a232463889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce39471863)) (.fork (leaf 0x1021e43b875) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1622b448831)) (.fork (leaf 0xc21642b855) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043f861) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e234466891)) (.fork (leaf 0xde1b435863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x10c163) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1aa2744a893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1bc35867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2744d88b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023846f8d9)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1da394668c5)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19224444809) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d42a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc5582b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1662ac51883) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d81b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da394718c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a432829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e460881)) (.fork (leaf 0x17a2744a81d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1822f45a89d)) (.fork (leaf 0xe61ac31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3703005c8b61682a04c038)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2444688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39857) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17e2ec578ab)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1161b3)) (.fork (leaf 0x1b21642b819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee39c71867)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2844f81f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2644b893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c436831) (leaf 0x105603262))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x14227c1081f)) (.fork (leaf 0x1c22844e891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433865) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b21642b855) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a4738c7)) (.fork (leaf 0x2022043c871) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61b43584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x4e01c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1a432863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a452889) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2744680d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3646b857)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4c821) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ce19c23827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x2023846c8a1)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21742681d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c63867)) (.fork (leaf 0x11e23445883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x14620c11803)) (.fork (leaf 0x1be27c4781f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c632c61883)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10413f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13225c4a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1942a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619431823) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23646b899)) (.fork (leaf 0x1e61ec3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xf21a433849) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ca38c52865)) (.fork (leaf 0x102a03) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb5563234)) (leaf 0x1622bc54831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e22c457891)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x1021f43d83d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d21a433849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2744d895) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625449883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1c23646a899)) (.fork (leaf 0xf61dc39853) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19426845)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfa1742a81d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3544a855)) (.fork (leaf 0x1da1b435865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21dc39867) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x20220430841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xde1ac3182b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5d03a)) (.fork (leaf 0x14227c4d897) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xca18c22825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d439835) (leaf 0x134838))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61cc35863)) (.fork (leaf 0x15e2b4558a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842e821) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ee37c6b897)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c48821) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce394718a3)) (.fork (leaf 0x106a0b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e22c456891)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f879) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234466891)) (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238460881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x103163) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1101d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214427811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc53827) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xfe17c2b81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f89d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba354668c5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1722d459835)) (.fork (leaf 0xf21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c53867)) (.fork (leaf 0x15224444809) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x640a813024043084)) (.fork (leaf 0x13e25c4781f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19631461883)) (.fork (leaf 0x1ca1a432825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf21d432835) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x16224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c428831) (leaf 0x106605262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee19c1b827)) (.fork (leaf 0x16629c51883) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d234464889)) (.fork (leaf 0xd219c32829) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e22c4568a9)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023e470881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1a62cc49883) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a899)) (.fork (leaf 0xf61cc31853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2b452825) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2444688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c31827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10f1b3)) (.fork (leaf 0x1b21e42c857) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c71867)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xf61ac2582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x79072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432825) (leaf 0x12681c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x115195) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc32835) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23a472869)) (.fork (leaf 0x13e23c4580f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021c436851) (leaf 0x131832))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639471863)) (.fork (leaf 0x1021e42c839) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2022043e841) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x87)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219431825) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744c895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1be36c698cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd219c32863)) (.fork (leaf 0x1622a452889) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5989b)) (.fork (leaf 0x10aa13) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc33827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba36c668cb)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21742a81d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x114197) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2b45588d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619431843) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c64859)) (.fork (leaf 0xf61d439853) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1722d41c835)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x12a824))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1da39462865)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xe21a432849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc60881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1131ed)) (.fork (leaf 0x16625c49883) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x1b21642b849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b635469853)) (.fork (leaf 0xf61bc3582b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x72064)) (.fork (leaf 0x17e2844f897) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca19431825) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfa1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x122814))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c54869)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e434859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ea3cc728e3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c456831)) (.fork (leaf 0xb215c2a849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2022043f841) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x85)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432863) (leaf 0x12589a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1131a7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17a2ec5989b)) (.fork (leaf 0xfe17c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be3646b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4e821) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31847) (leaf 0x128820))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ea3946a8c5)) (leaf 0x17e2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x16a2cc52835)) (.fork (leaf 0x105159) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15226444809) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1b432825) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0x123816))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61dc3a873) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c62cc51883) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433849) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x110a1f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1da39471865)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11a804)) (leaf 0x1622bc56831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822c456891)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d21e434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1822f45689d)) (.fork (leaf 0x1c61cc35863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x16a2644a893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1141b9)) (.fork (leaf 0xbe15c2781f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde13c1780f)) (.fork (leaf 0x14227c4e899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 27 1 3 (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1722d459895)) (.fork (leaf 0xc21642a849) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2844f81f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea1a432845) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a472869)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c434851) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xea1941a825)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e62d4598a3)) (.fork (leaf 0xc21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de3a473867)) (.fork (leaf 0x2022043c861) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ae35469853)) (.fork (leaf 0xf61b43582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4f01e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822fc5789f)) (.fork (leaf 0xea19431845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21d439865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1cc32863)) (.fork (leaf 0x1d22c454889) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1021842f851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844f891) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742a84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c53867)) (.fork (leaf 0x13623445883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x18620c21803)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ea1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe61ac33863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1cb)) (.fork (leaf 0xf21a433829) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744d895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xb5d64234)) (leaf 0x1822c457891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf265768b2a878311fc1dfc5d30b250ee64e489cd166d0ebe4b883ae876f26cc4d68b36875f25d41124325864a08221d6c5d3013a08a21d1c79113de1de21cfcb210fda2f1c3f3436788fe2ca4239848f164e2b841b34395827204ec10e438f8baa0284114436b96f6210a1b4c5d50b250d9e4678a55141d0d962c98355876a0ecc104435384662dcc117434f88f227ac593434d87620ebc104434988b22c9448b89a4868f0e041c3821c868b3f147ea427184e2381a19ac2711c090cce1388e02866309c4700431b84e237fa08cc1191a450c6608c8d20862f046468f431582323472189c1191a3506660cc8d1486230664689430f83323442186c1991a1d0c2e0cc8d0c84bf097c67c430984be33da17ec25f19e90bc612f8cf285c3097c67842db857a324216cc2bd191d0b5e15e8c8c85ab0af464542d384e631ba147c28f18bd0b461478c5c85230a4462842bf8522313a136cc41057e09b461942cf857e30ba166c9b716490b2e17888d3164d0b26051844f02550b1e1908536858b248c59242c38f1e1faa160c557060a0dca14ec7ef0f061f2a145c2350d2e249434642799c360c1c70e42719bf600046fe41e183c22c82132c12b006204c2131c07f00ed09861ac805906c1097e676824119dd06666848d0b032f065c3c981991651065e0cb8b20837f3494693819f837e1ea459041199a2e091c68c41118222330a005c00b19a6330c0cf800b05760af4669811919023244651800b19aa32e4656419f992a2da464b4119998631dc5ae8c7880170b0408c82bd19260aec642829d18ea0a3c632819f04c2098c132827104be002c7e98fd117e9002e0058c0284bf097c608427184f2306a132c2711851098e1328c3884c30984624419f8516315a08cc2bd057609cc1478291194e32a464a8c97192232046418c7718e2317c628811904da098c6188c33185a30840cf8c1e8233310461d8118858332f465642bf857e30741138c1e857f098c61042bd990e091464442bb84e60a74639427385760af4139826d04c6310c6228c3d186230cc6168c21033a307a15ec29118a50aee1478c60853b0a74148828b18a90a761478c628523312c0018c4c851f316411a8c5a851709841398c4684c309941308c3684cb09c41328c2684e309e41388c1884f309e41458fd11f9e2fca145c00b180109e612f8c0e84e709841368c3484c309941308c2484cb09c41328c1684e309c41398fcf1f9a2fc2139c00b17fd09c612f8c0c84db09841318c2284c309941308c1484cb09941368fcd1f962fba136c00b17f9099612f8c0a84c70984609826304ca3f247e38bea84cb002c5fc426384be301a130c26104c63f2c7e48bec84c7002c5fd42619812097e58c8c0480172c545fb400980122eac005425d80122ea4005425b80122e9c005425780122e94005424f80122e64005400780122dfc0054005800a2d1c0034247800a2d140034245800a2d0c0034003800a2d04003400180022cfc001424180022cf4001423580022cec001422780022ce4001422596362c5c599421d96322c54598420f962e2c6c5974209962a2c64596420780162c4c004420580162c3c004420380162c1400442019602002a0fbcafd001507ce579800a83e32bc400541ed9532002a0f5ca97001507964eb800a83bb275400541d991d2001a0eac8bd0005074e45b800283a322d400141cf9166000a0e6c79d000d072e3cc800683931ddc00141c38ee2000a0ddc6cb000d06d6364800683671b0c00341b18d0e000a0d7c683000506b63408002835719dc00341a98ce6001a0d3c66f000d069632380028347191400141a18c82000a0cfc63f0005067631e80028337001c31a80048317001c3198004830b001c31880048307000c31780008303000c316800082ff000c315800082e3000c314800082df000c313800082db000c312800082d70024311800a82d30024310800a82cf002430e800a82cb002430d800a82c7002430b800a82c3002430a800a82bf0024309800a82bb0024308800a82af180c00441538c0200220a8c5eb0011053e2f48008829b179c00441478ae200220a2c56f001104962b58008823b15a4004410f88d2002207ec467001103ee232800881f3118400440f788be002207ac45d001103ae18d800481d30c6400240e5862e0012070c31500090376189800481b70c4400240d7861e001206ac30d0009034e185800481a30c2400240cf85a20002066c2cd001102e61648008816f0b1400440b585860022059c2c1001102c60da8004815f06bc00240ad835a0012055c1ab000902a60d48004814f069c0024093834a0012048c1a30009023e0b78000811b05ac000407b82d2000203ac0b9000901ce05b800480e302d4002406d81660012035c0b1000901a6057800480cf02b4002406581560012031c0a900090186053800480bf01b4002405d80d6001202dc06900090166033800480af0194002405580c60012029c061000900ce02f800480630174002402f80b60012016c033000100ae0178000805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2bea35ecabd16551aee0048b028d6f2ad459546b390de2c8a356ca0b164d1aae55f8b2a8d532aec59546a7956e2caa2cac59516550a061408b2285070a0c59146a5846a1a32307c86b164513f64338b2289ef002430742fd89ee13f459a42d7964e29fc2d885e285230bf41488ce119b2335c58e814085230b5c58e8cad19620a44351cc950186325a350c2a9050d1a766e888851b9d1a6e5918869179a21b2194c3290656082234acb290bba2ca40ca825e8d272c944cf8bdb0bad1a2e59286550a651a266ab87f71ab110be2178b268d0f11dc1044685801217e430742c396421fbc16141cb96420e7c0e587f304491a0e4c1898b166d1a061b9837705f219fe02e821c8c87190c61f454b8a963e6233ec54b1f2d0b5e16b8ccc8c6f18dc63546338c6631ea33dc23b04720874175860d06c119e605182b3045119de10a8b6f043119d62b0855316690cfe593833f068e0cdc0bd84bd0162085a339ce6d071239ba338cebd12ee3afa22ac2ad08aa19be39f812c8cdb2c944d081cf128d19ae1ac80db06b5198e002821c8cc337841568dde8cbf36cc6c78d968cbb2c740808b6101fd196e45088668caf1bcc4334655865a267a328c30509d1193e1b0864b96920d720f3c1e7164114d629a8b8d0a59192659283b70bad191e59382ef0b7a12fa322c97312de2cda1dfc3bf1655185e58e810916920412271cb2705de16a425f42d98146177411442b9846e08c2156c2ad0572229459042ad855a2c8a169c59316550af60be856c85772c9c2398541097d09ce2718b2884bf158c30b4199844e192208cc9251242083a088c12f16b604d2086c419082a2cd206ccb2513462f744cf400b8c8a191c08c8199051e341c12f82d905a6002c13982bb057a33a466b8ceb192a32b40868c9519ae319c06c8b1c821b31bc6418111192a335c63b810c8223324463f8c8f194a32e40888cce85a70b4c64f8cad19690b6665682d9197233440058cea8c8f06fc69846459a663502184c1bf1a5d0a3e184864505ae334414782d91975191667382d71996330c6728cd916da335a16bc28f196a32b2148c26d19350a3e13682d3194109b616b86450c8e0a3c148864304d9191e31b8c6c8c8b18cc63e46439876014461e40079bda001c6f746419c520014715463f9c6e0cb471c463d9dee114477c463b8c762c9c7b48a811ed518ee7b485431ed5152e2a58f950b5a3e4a2a5c54b165518e67da825d1f6d0b6e7de80091f7d0b661698ca505b618cc15d8c8085a70b6431c863705a518e63198c7e8c6f319c58e808b18d106fe69281bf16461ebc693463581062c72319cc77014a31e2318c2ff06520b72317cb2b1246182a316c78f0fd118ae7a685091e9d18a67a684fb1e9d189e4a28bdf12990e965938a1117ae284a0e5cb210ad6072c3f3439b874a0e6c10e45b78bba16dc312c5a10c47026c10e45b7831a16da310cb2b156a2f7c55e461f80ea01b410942c78aae0b1a2d6c5ad0c3b16c459345998b322caa30dc347043a01141fb4619880e03542064617860a137a30ac44f0c27012c1b9419f833e1ebc5914611924e2c922d8cad10b622caa306c237047208f410e83970bfe2cd2303c36104c22c9c26384bf01d2181a305cacd13be2afa303c0af0439181629e85451669042e1ca821d0076042a301c5b5047a0852300c193045117fe29e839906c117f627884f30439031e06280c7041117c6246848b041117b6228837c8bd723444d88923159a251a2f4c94b17ae25322f3c34706b509fe13f828716fa21ca2f2c5a908e616722f1ca0d164d175e4d28b248b6f08e411845a1845208bc0538597847608722c5c885163a110404481008b130a3414c88688b0f3d3452c8f4e8af30ebc20485779312263c1124573868e0dea2b8c9a9164915be4c48985131e08943ff8b368adb084c5a882168ad71f8c59045698a6a2e3c2974469875211a22b3c5d50b390d3e1a7852e8acb204c4078b3687f324e41fc455991f2083a2a8cb25126e15422aacf9b0bc23e722a8c8f91341152e7c98ad51f2914662ab85188a93155c29944ad93a212b2290cd5d1add146e6d1823f1b491466182837e89b323144a644d788fe155c29644d5951a12aa269c307148d134613f8b22899b16cc10b44cb8a1e2cd2264c7ab096b1dfc3bc44ad91562c0a255c52d173a14c2254cb2915da0f3c52344a79efa095c7bf441d9d7a107475f44a587521662250cb59025d12767488ea489373c141278f06892b3e7c24a449988fe164a24bc55d06ed116e22d8fa8892b116c7d3449394a6294459b43dd8f461e441ee449195d22b8c59b448f94922ca2240cb29148a2fa452444718aae0de2234c5a90b2d119e2ae837888cb16bc2cc446388e62c9a230c8190ef1078e590855d03c5117e3f887f5166d11767a684f51e9d116e7d1825b1f4911662ab8b28887f2094411820e887324d4499820e83d307a459044378fc62f243f244358f8a2f243e1442f91a22b34506427d84fa2c8a202c8a110d50fe649b820e87ef0dec5c3837687e7096c2f6417d82fa1e2c59343f18b2e2caa1f4c46d0a650f9e191831f04110f8659384bf098e02bc278821c864b0c9c19243dd8482207c3be877887b32b4c55b43d79012203c1d743d596460a3414043d38836105c10e43a38f460e8a0f1c1e316410f3e4f689ef041d) (ReplayFast.packedGroup 6 0x1ea623c846d08fe2c9c56786a68f4f0ab415386da8f4708c45af82328f4316c4353468788ea1a1a3cfc89d10ee1c0a181c30305b911962328b2a8f3b0b9c16e479b855a0a9c27e4799831e1b42244c489090e08222dfc0a100fa1c322d8c5b10b7e2c9a1a7c9df069e1504593479780720704365479593ce27a410747939d963b3420e8eb11d2a3a723c6c9b1128d1e2e59187a510f61aca3c0cb230f661bec27e477b8a8211b416345c9965213bc2e484e88ef32c740848b5302051dde2a083210a651dd659485dd0326137a3b9cf291e790cce78c8eed06651dc67618ed68edf0b5475947319d323aca397ce991d591cb67398e888e57001c72e47299c92397231fce491cc50c6e18d863e8e4f36a46df47259b5237122a5c54b1b251c8e6bf8d928e4335fc6cc4313862635ba38fcd371a9d06fe0df8d488cc334dc6a44641861e1cc4762430f85aa1cbc75742d585aa1cb474d42d584f21cac745427984f2198473a4279800e190472f400784f20b5418780071c2109e613c8e4a85ab1ae416a87291bad1ae631d87271b8118ee31c87251b5518e62a587231b29152e2a587211b01152e189871f1ae10c4e18583131abd0c2e0df830b1a95098e11a8013069a098a0dfc2e1037e34e201ac00f001a089c02583e7006911863d889e304821e443c08460899309044f4882309910976449825d13822a0c56f8afa859f2bdc35c426d84da331c167863b19bd0b8613682e10c723322253c4a70a951cd639a854a8e77129c39d476d8e6a1cea3b5cf4b1eb51da67a48f5a8ecf3d2c7ac47659e923d623b1cf211e6d1d867908f348ebf3b8c319475d9d763b423adceb91da11d6675d8ece8eaf3ae476747559d223a9a3a9ce931d4d1d467348e7e8e9f39ac740474b86623952138cdcb04e11d266e682708e8f367c6da47459b4236da3a1cd771b151d066bc8d8c8017002c6b4426d8e8209b464e4741993232ca16dcfad05b50c667d582da86233eb47d843099f563ec2147c28f1aa50b461478d5080170a3c0058d5485230b4469d428f8e820c2418c831105220a3c682474185a234fa39fc2d11a790b6e7d782da88b73e8422d454b9f22152a39dcf8f0a9519f67c6867c8e733e2c33e44a79ece129a39acf65094d190e7b186428c7b3d8432146379ebe18da319cef50c650cd6779833489373bc424d863d1dfd126e24d8f0c8e633aac397ce970e5b3a1c395ce710cc3396c320c2791c8d0cc670b8330862f385418b43159c260c5231fce0f061d09e6003863f0c82383413c8e1e8c831904716463f8c7e38ea138cddd04e10c366ed830c85e33764178431b9baa0b52003c7290636001c6e986611bc5001e0038df08e5336f4393cda70e4b3644391cd7d0e4335b438fcd5b0627351c185c1bf1a690b8666e82ce837f18ec0df8313061633fc66d82e0837f06fc694463b998a18e664c8cae857f30b415f434598560afa16dc34505b618e47dd42db85b63f0a1a2c3450c7618e47dc463b85b63f02253c4a71ef618ec7b844a7894e3e12321c6431ef218ec7b74643894e3e0a31bc6371eee18ec7b64637894e3e02319c6330c7a3c0a319c49b1e210cd619a863d1e010cd624d8f0e86670ccc31e8efc8667126c785433186620ccc13c8e268667190471a43318c7e390a18bc317066209e471243318c8238ca18bc63f1c810c5618a831704f2388a18bc6411c610c5631f8e3e861f0c3c18a82791c410c563208e2e861f18fc71e427184e20c3c3308dea861f001c6fc430d866a0c343308de8861b001c6fb42f186660bc43308de685e3001c6fa42d586620b543308de485ab001c6f942d185a20c5c1488d03061d0b460df8d2c859f0b3c18a830d05e23402167c1bf1a550afe16a86330c6e0b4415f82cf0c85121601e8b1c88f31214594847913ca2c9a38ecf730abe3dd238dcee9059a3b9a306c23b0c1915be4c6856e8ae70cb42b94365965617441b24719965617541b24077846a027403b4173848206e40c781728d1b08d4348868c8d3308d434c868c8c5b2c843f7862c8e2f08d403e80768caf2c8c45086568e2b2ca42e886508c6300043184713846a02f404e80768e23195c591446988d22caa25ac24109691c3e11a80a100ed1c3611a80768c17182c59544ad846a01fc1d5807680130024256470b80122c0a142cb23051a0a12384cb2b159e279c55b43a384820e8a1e0c3c116550a2e37c881b05151c1e2088b5b08151c1659289a1178226a2250c4a102650f764f783dc8e0721ac59140bb848a02ea380c7e716411bfe3f68b208b37166c59545938b262caa26fc4df16511bde3f48b208deb1fac59046f1800222fa376c25715351ba65078b268dcf293459446e5948e2ca2371c25b15e91b865218b288dbf292c594460984ba182236ec10516391b6e4368b228db321a459142dd80020b7236bc9a916491b564d08b248da7268c59244bf897e2c9a368c24102e511ae127846a8d9f091c3d046cd846a01da07fc0ff163904260848b1c8203040458e410382062c72083c10716391b2e1138034863b001418e44c7898e2c9a25ec4bd164d130e2618b268983130459344c5898a2c9a270c4e1165113a62748b2889cf139c59444e589ca2ca22bac2570ae901be001806e8d9309043bc46c7933e2c92362ca11164d1b0e5098b268d83285459346bf84ba))) (q (q (ReplayFast.packedGroup 6 0x2c94558881d0166084c086823907a60e5408888f9078a2c7410e839500b2014c44443c5878a2c9447c87bb060e242a1e2c4bf05960f143788107060e00bc1bc44158f161acc442821083cf0a6410841118742110401d835a816f0ab448e40ab911a2c942fd8b230bde17d42be858d0b0a147c28b88f70da2106420a8169016625443f486fd0de62c7447681e7015602dc1e980330221079e1518b2303ce04443d286b3110a05d44a98778882b105420c860492a700bc1e94951855a2472059c81d057208dc05982149287221407f803b1639049607d8125166923de03d894300f62c94591881d10f6061c1e9853d11ee2c724a1c213042202e429e810c92772c8c0b98b2112731e94202490d808a243249ac03b043924ce591881d10f61a6c4898b209243083c1e788d911f21bc202bc6fd00ad247e0c383d2923b028c11449158dfa23fc084491380f605ca486c0d5043923de086815911ee1a6c0b98b2091ef2c8c37e86f3021a23dc0178779017202cc2ea822f014523de08882ad054a23da485c37906fa2d3247ecaed11f924264ef8aed158123fe09d8b1c91fb235459448f78f162c8247ac6fb07f1099647a82650c32087221ccaed08722b0247ac139013204c2479c10100d2040a1b4c369165523c622780a3080d1d7e3af873f051e1a246b2435985de15041ac48ef842202b410a48ed827a04fc59a48eb81d60872474c541164e1e2454087c48fdb22843f644ad814212b2473cb270a82191a25ecb2709e20bac25e42e185c20502472c2ad04610b5e59388c705ad0d5e1ab8b8d06bd2226250889d109b26dc22886d6908f1acc15682d8880b1bcc2024809848e08920dfc3451a862c744238cad037e2c8434485208ebf0d14426471d8e3a202239ac71d0e691c6e38d875e8667222438d83328c6f1c7431b449b8e36126a39fc3450e7d0c6e409831a800f0d1440982bf000e398a18ac813062918ee1a282bf0c76371218bc813062d1d2e409874a85a30d141684291868a0a42147c345051d0b5615f8813068a0b54756472b857e0d14409872a8a970d1415f854a8c730d1415f8638861f0afc4098345061d09e615f8345102609e474448e3857e0d140df46b9868a0afc35c48e1857e0d1431d8dbe86270d1415f831286170d1415f830a85c30d1415f82e084db0d1415f826c8e87002c3a1474180161d023b7c34510260afc3b7476d8e3a1db2253c71d094d1cee38e873a8c871c74321463d8e3a18f23b1c8890ec51d864448760866b1c6c19a46338e363b9431948df91123c7246ec8891e3d23560c986d091a72c8c15482848cb7196c59148bf841e22fc4628946919b07140e38208919714cc5bb85369097146c6d848499096212411248c3915611ac59a48c192922f4c4a548bf925224ac10748bd8f9a2f143e348bb8aba070429648b9884210a459a48b7870e00ec1af48b582fa1e2410c48b38f2a083c4648a1691171e54445820e91633d547ab85871e763d02140cb230552030414048af857e0d14185852106261a246a248ad86b622ae1c18385166922a611d82390c360d1c17d837c914f02240458946914b23ec44fc9b10da9227658e810316a2041a44cc0830476086244bcb230c1e1acc377843e912b19cc73d489391121c6c7928b271cb2393c7308e7d1d1e3a8475a8ecb1dbe0cd478f8f31111e3cb478e849b1db63b1c7588e9d1d1a22463398e76911f1c747a3886b0ed61cec31e856f88b61ce424a88868a0b29642828b2883db07b42b7488d81122c72445cb27159a220646485e280170d1469988810015222678984791e290d1667d817d19f90afe15f84850689221e7d982da91030a44147487d8aae14e243ccb29060a110e2ab84de87870f0c1dd8100806f010401b86ca84bf097c594443b8876110c59a487591822354378414199b2050466b41d983b21b7a13ecb23037a0abc13e454394fe1e2421a44378a862c9a04ac437164101e604a807883b30764370487180fe1c4a437c53b166921b63f7822490d73d547ab845d1e723d020facd5703ea3562434cd611ac6219e3448d450cc1213e7588ec684db32b4136484d9a8a0b446b38d4d1a660a42423c345007a0afa422ce771087393473040558dba015408048379d7a10b475f48358bba0c142038b97082520ce5948273170e139a418cf2d1e8120b61838410905316ac2ce45779d7a15dc75f41b5929e06d44a34807812e02ea277c4ef100d20864688a16903f1b2410748179d6a3b2a03cc0790d99204e70482cb1c1520462ab8536901f047459a41ab8f8a06ac3e5480d9e8a3d52404c76d0c7a116c39c8309092a0c62403c4ed166919366c18d96839b178c0e686c0833319340cc48058b5e1652400c8d115c2251a30ec147166917062e0861c8fff2c9c3c48a810d851ff61168b71045d1fb643d87a510e51e862d487a08fd72cac2ea82d28b5b2b3459585ad0b311fa627e8bcb0db5062611c81890f451f9e3d987b1041d1b165938b37092629dc36247e5854e0a1a3f1c7ad0f56083a3f0cb21073e1fd43f884908fbf194c0cc419183221b423eec35b17060d7a3edc23b013608b23ecc69715c21f4a3ebca8104c112d63d584b48fa723443c647cf93c2278c10747bb918e1bc22d8c5b10b521aa23dcc2971669015e02b805b020d1ede2ea85e10d6d1ebe52a8a570449) (ReplayFast.packedGroup 6 0x17ec2eb84510b1a1b440dc8b21078a149c445834709660ddc06a821d0089093e284824f16690f965918ac10fd22b3456288a31136131452f8b3683a7074c08e802f00b217ec591858507ca2ab43f482ad0452028a1f2cb2512462c8c0bc8175164e14745668ac1087e229448a8517128e2c9449188a5163a02ac10e83e4928f253c165834706ba0d845a48b1c922b2454592892307ca175c228834706ee011248ac21d01aa03941be83791699181e43d87e30db112ce2f685d687cb2c944db8b1d007623940ff81f90cb9075640e8ad31581074e2c6858510f1056601d835c823b00bc59280590bf615f42c685850b1e04740ea84b3011e21e42fd8b25005e16342be8059023a163c2c281d5096606e459083c50a3e0cb4293808d011e074c47c8acd119205c40c087951246222c0ac85e70c0e0f9418284ea8c0f181c48a8bc70dcd245659186e5155a1fa405b488b8afa187458e460796462ab43f480b68bcf1ba45e286c08967074c1968acd119205c40c0879509662ca42f388f9065a2b34464817103021e54491824102fa05e444586e9150205d40ac45e78da2065c0c3818f164215242408a8d0a661ddc54086c08a932b344918b2314a2294c28e894f12922c7404583c50f4a079c307889b11460eda0acc51d129e2c744db80ab02b114764c787af09b3000c267c427043912ce2ab87770a662a042f1817d11a9075656688c902e206043ca8b251246090436386d50de211444db89b1163a07540dc852b0a4e2c841e283070bda18741a341d583aa01ec0be84b311b20c1c47844b3899e12cc41944cf965205c40c0888b15020c842a441d582e206043ca86d1099e147428b85411502178c49982bd014e0c1c0ea44cf8da20c84055818702b112c625b84bb02ee0d1c1b041d5868e0df208ec02f164a248c2be858d164e136408e89ed03aa2ca436a89b713622c742a08179098a17f4279803b01f104765938b2500b2248c2be858d023a0cb447c81d30a8205e415d84c501ba0f940548197011e08743bb80030abe133c2478b290dc229945338a9f044a263c4a783eb16390476593802f164a248c2fd857d0b1a1b1c36a86f1136e26c458e8541023a2c9c2a0807b0576131406e80a9043a00ec07c411d864202ac30385e7064212c436881b90a4e2c841e2856d060e02c408e45e7898a05dc0ac44d9964e05e440743eb936e00ec07c43e5805e2c9449185fb0afa163436881b90a4e2c8458e83c50a822c94055856d01620d1c10e803b01f226dc2eb845106ee01120acc93501f104761a385ec81f30c842f3402f964a01642fd8b230b1a16142c7802f02b203e404786fb0df20f3c120820f163a1bcc37e83eb12ee23641f28923119204721f2c777164d03e62be8b2500b2248c2fd8b230df6090437c820f02b20f3c2c785850b1a1bf43798b1d09b217bc2fa80f91192187405183e512ee236408e40f9963a2c9c0bc856d0da2147c26280eb016208741ca8045016203ac10e8151163a00ec1a3889d00de03e4292480f85960aea30ec175047215b2292c0cd0c3913661208b23103a2b4c21c80a307d619e41148b21055a1e2a1f5c0a3030e0f96478844f01aa08741ca81e9808a04ca0acc58d0b0a2ca40c98878829b2c8c0f387a50d6504760ac89990de102d658e8947136e010e01d889c805f2c942fd8b23163a01642f785f50afa16342c2858f0a4e149428b802f0116010c37d82410df2083c491879511922b344a38949133225dc378830711e1010e5938043164a2c7404586fb04821be41078923079e02d459286f312ee10ac58e86fd11e20fac1f2854f06e2245205ac4d9123e26dc4cc860705961bc446c896280872ca40bc880e805f00bc592892316461bec12086f9041e23e44d8857103d2155c594402f964a00bc0c380a30da202b4116402f96462c7405586fd043a0e5401d8617020e03e44db802f0856153c14a8b34805f2c8c58e803b0df6090437c820f1246056405a8ad3129e073c16584c7097e0d740a6811d00f6017c59a802f0085258e18388f0923f2c9c4a682cb02f212fa26cc9b109b12456476813291b705e4108480f8da2133c26242a5800608920f4c8c511f2248c1e786f112c20c1c47840b5852a02d20acc8c9159a253a05acb2702f2084c2628151101d02ae06e80e50c9d016659285fb164616342c2888d00b2149c055891d123e02d2055c0590a4e22342fd8b230afa16340ac8059111a17bc2fa8b1d088200ec055854f021905660ac8962816b1b4447280ad07a502ce46c86f0805f2c8c58e80b3016a2134017829511b6085205acb230dfa015405c88e4805f23fc37986fd017202d448a802f025d010e5908043054a07a24b1c3d31646247c36880ad0fd20ab43d14159903a1eec1e940ab963a056414a80fe80b302ac44685fb0bde17d42be858d0b0a0c8402c495390f605e40f3491d8dfa23fc20b48f793ce106220ac8d9082923961188b5904591156022845491b723943c547bb82ea1b4405382128ef305e425f441991f21eea20bcb1d00761104083441591b6137a1acc44106b104460cf853280b32c8c02c81110a6606e40468b210f6a0f1410888850c1e02da1e2cb23103a21ec34d4111811e14ca02cc059011e14ca02ccb23164a1bec12086f9041e1bcc37e88f50a6606e40468b210f6a02dc20a8b1d082e)) (q (ReplayFast.packedGroup 6 0x4940a2839d011e0ae459a405f964a2c8c165824107f207fc5698acd164e05e45928b231282022436a821103ce0cb42c4869b0db603cc0cf82ad07b61eec02f812e83ff2b4c5668b2702f215b45628ac90fd207fc5668b2702f205ca0ffcb210d36228c44d895312f6187411e823705a22c94196852b0daa1b4446a83b7032e07fc59442d18462175c31381dd166e095c4768b3505a210f423544978afa2b34593817905750b4606d8391043908c611b823d136e26c41db82570a822cd433d839d12d507fe54486de825f0bb410e40f396461fa4156817912a624ec108869b01ce03cc590804f025d07b646c882c8117022c54f8aa5154e17ec2be858d0b0a2b4c5668b2702f20aec1758b1d164a2c8c4528b2702f21504262856d0162087401d87e9024a023c05b4125964a1b4446a81970dca1b7c183855f06420d1c07c89b70965022e2fd8b230116207422a408b82e205b40178b250bf62c8c2f785f50b0a163c2be858d03da00bc2fd85ef0bea15f42c685850b1e2ab45598b1d1d7a3a0c04580890249022e30e8b251d2a2294190834701f615b459181731a860b4411b8b211cb236e434e8d6b1af61d0c6c7851b0e8e09c4722874b0ce61d4424e83470642325c7a78b251da63e6c04585d71eba26dc6568d330d120b841488d650e3e19844348d750a4235cc6c387231b0a366c3938d970cbe0c6c6d68dc70e52370c186872d05e20c5c18a8e511c9a399431f8e7b1cee3a3c7468ea11d3a1d6475b87310e363b2c7638edf1db60cd424d88dd11be1d8c799876701aa07fc1a38321032623542ab851f06fa13ac1ad844705fa24d20ffcf391e8a3d5431e84a708b6221c24a867d0c6e3d447a08f2d12e23c8a0f6c7e90fc60ab436c8923092e07b459187e9055a01ec0ff823083db07b404780a30451125e5928923114a2c7444282ad0422085403d82b9047a22ac19080fa88ab05c40b68607164507b656088fd0146113c20641d382e62c820a8c04f092d049622083db05960bbc08ec5e7164d03d622888a881ab0c1c182805980b22ca2045c17316420c8406a808f0a4e21e42f68307060a01663738bc70dc900be2fd8b230bea15f42c68585005e04740458059156220745568aa7087e2c7430e8b251646248c4528321068e03ec0b9856d1642054411b87b3024a147c28b86050da2235407a81971652134c1be4125864218741a380fb02e62c8459289230156087401d835d01f20b2c4db88a70bae079c06a860f011e02da07dc17902fa2c9c37486c305962a0432740d58da223540cb818716521b7c3728347151a0c1c2f64059963a074c08e802f164a016449182410bf62c8c2be858d0b0a035434988a51362083c36a832d0fd20ab407d81e30372023c0cf8b210db20f14114845503cd03ee0b98b210d360f1430e81e7043a25ec06e80eb0bd6130206ac1d3005e2c9449185fb0afa163406a80fb136e175c228812516461fa40b98b210d360f1445081e701be03bc1f24125843a061c36881b916420f1444540fb81aa16340e9808b01f60b2c09285fb164600bc2c287e9011e02da092c6d1030e087401d88d51652093c2a080f881f703542fd802f0b1a15f40e985ef0bea03ec28f86d11266061c2b6821d02a200ec092835681f703ec0dc852b164209841e2861d043903ee3688187043a00ec48983570ada08dc07d83a103d91156052869883c70ab422886d100be0f142b682210276115202fcb21008e15741bb805f03c50f9602284a0849f2c9c56689df0bcd07b60a88b34824b08dc09240d58bf600bc2c6857d03a617d406a851f0da224cc2b68151046e107c30241d3805e17ec2c28b230fd201ec4a840d5864202aa045c11d005e01642fd857d0b1a16140458aa31562035403d8179164e277c43c40d596461fa406a808f016d0356592892316461b4446a8b2917ca2c9c2a084bf098a037416580a914ce299410e8003044a263c4a4869f12f61a4458e82110fc61622045c321005e2c942fd8b230bde17d42be858d03a601ec04788d51652022c4db89b1136626b458e81ed165201ec0178b2500b217ec59185ef0bea15f440e856d02a2029c11b818f16420d1c127803b043a037406a85ff01562cd428b8964849f1f741ab8b27059615220f6c7e9030e244c2b681ed02a2039407d821d074208dc59a41ed92d22c84451889b092625c4593408b8b1a17ec5928b23005e074c03d808f11aa2ca40cb811d00b2248c2be85850b1e1b542eb8451049e209440e8aad154e10fc3f181a3030e063c5908347128e258c307839f0ad6221444187ef1516084458e81ed0116252a127c1d300f616344bf8b250bf62c8c01780591246175c228858d03a601ec04788d5165217bc2fa857d078a1a6c4428211042e061c0a88237049e145c092890d0965093e58e808b0a3a2c8c34d8883153e2b341f28b27049e131228ec8a712960b2c28e84be92ff05cc590497b81162c724b8c54112d71f7401d867a92d301ec0b94913878a244c590496581ea0df24b1caa71646214444d8045043a037406a82bb11e22944529854913fe1afc1dc494786ee0dec2af83070dc124364868376922b011410e41d383a624542fd8b25005e16340e986d103722c841e2851f0bde17d42be89b713622c742b680ab02a2222c11b821d00760d6c07d83a1166924565928923005e) (ReplayFast.packedGroup 6 0x2c8c02f858f0b0a16342be802f163a0ae45668b2502da1a4c22881e3025e0b2c59480fb16421a6c1e2814503cd07b610788fb13621b52097c16d08a2090421c840d0145017e06a858f0b0a16342be85fb164600bc58e82b915462abc0f6812f0b0a163458e81ed00be2c9a0f6c07b03da277c43c41ed82f22c9a097c9df025e2ca207bc0d5164a26c42a840d5964a26c459285fb16461be412086fb041e23e42c785850b1a15f401780d511ea15c407b89e7164e05e42fd8b23164a1be412086fb041e279c593805f163903de22886f101ee07b403d808f11aa2ca215ccb2515622acc4d882310df6035421f88f90ae21bc422880f703da064c5944231964a154436a88fb087d07fe04485ea83a314f430288ed087a112c23541ad8aba1dda0c8c3b9081905662818a591651016602c8b1c829b1bec37c820e825f03ec5908b250d360f140f388d10289017e5588aaf154600bc59285fb164615f42c685850b1e04bc5928b2300be1be41e281731641017e59280f5079e2ca407d805f164104be097814d164a2c8c37c86930d3611444a9808912f6230435280a512aa10320a6c1590df603541e78b29028a0534156819305b105661208b2516461a6c4a9808912f626c445288be828b02244bd878c825f05cc590412582562d8409640fb8372064207acb230df6115202fcb25164621ec34d87a50df60f3c5948193108d016602c8ab1164a17ec02f80fb02f22c9c4ef812480bf163409785fb16462c9402f86fb00b22ac4557802f0b1e15f42c68585064205140cb808f0326061c594834713be2c9c15d82eb0a821ddc10e855f00760114452848101f203d418389b70169051659280b70f0104be0b98b20824b2ca403d8b230fd20ab416c40fb96461bec37c879502f22c9a05ac34906f5017e02c8ab1155e090459285fb164615f42c6858500be06e4047851f0a4e2c843da80b50df21a6c1e287e903ce0ab44bd80fb045102d65588aaf15462c8c10783cf0f2a074459484e7164e138c25e84f3072a049459385fd164a02dc59186fd0f161acc0f3897b0169049605b87e880bf01640178b250bf615f42c685850b1e049409786d1032e2ac45578aa316461be446a83211652277c59382bb0a820bbc16585330abe12042ae8b210d36017c0d6895b129104be1e788d516510496368819711aa2ca44ef8b27024a157c3bb4125890203d207dc0a50d49017e37c828b0d32079a02cc02f0b0a163c0ff858f0b0a2c9401785fb1646090402f88f50df61be42c6857d01aa049459285fb1646017c37d82410df2083c2c785850b1a15f401780d511ea2c7409781590de20cb407d80590b0a16342f785f5032623940f9830509d5016659484a915da065c02c814483ff028c04541f381c202c40a78347072a087430d80450076112c292806e83a7033459a415981ee236403d808f11aa2ca2097c58f0b0a2c9401785fb1646090402f88f50df61be4107858d0afa0354092812f02b203dc46c808f11aa2ca20acc58f0b0a15f42fd8b23164a00bc120805f11ea1bec37c820f0b1a035458e8125025e17bc2fa86f101f60cb447c82bb159a056406b824115da10e40ea80f30ada0d1c0c988d50572147c325415996522bb402c81d281af064c46a88e51066137c28f80b101ae0d1c0ac821c825f028c04541258482083c046807b01ee1bc4196812501f6028c04541258a661ddc593817d159a2a0445940fb8abe155c5948aed0dcd03de07a841511b2116207ac3070e0d035659286fb04821be410788c9164e05e4407405f80be2c72045c40d170a102a02fc05f01f6022c16581790239022e07d812501ee017c045802f04822c941fc85fb164617bc2fa857d0b1a16142c7812f0372023c2958527033e2c841e2856d03e62ab421f80f501aa10420f9cac10fd21b640fb889b03ce0b2c044897b023a229c4a481f3046104be1208b230da223540cb8b2902e62c841e282d10ad903d620a80f500b103ee07b805f0482022c01785fb164617bc2fa857d0b1a16142c781ff00f6017c1208b2501160fe42fd8b230b0a04bc0bc8b27023a2324468843f041e1fa41568229014a1a9449e86d5065a0d1c07d41ff83fe15b40f1812f04e61b4446a819716520b46110840d11fa10e437281ed087d09ce047851f0a560ae45a4834706b9078e5928b2304820fe40ff86931362154436a843f065a2b043f4861d03c6147c0cf84bf0db2234416841e391fa078c13942d1914e079a139c41105f2087207bc05f04822c9404583f9005e17ec59185ef0bea15f42c685850b1e114434986c70bae0cb44db8125025e09cc0ff856d047a08dc168803b04c20d5c07b860485a308dc11e821d0bfe2cd4224427380f609040be817901f61b0c593811d0fae073c49e821d087e083c35280d301d22b04052840b15da09ca15cc6d10a3e0d84130860c83ff244c1e281458da206e4590412f8bf62c8c2be858d01e6061c30e887b02ea1b640cf86d0824b17ec02f857d0b1a0b2c097861d024a05cc1e28b20825f2c94120808b07f2017c34982cb0bae26dc08e854105d6087401d80f8824b05dc08e40f3903a187202fc241164a022c1fc802f0bf62c8c2f785f50afa16342c2858f154e2a7c5698acd164e05e42b6849700be114434986c70bae0cb44db854105d61fa426282ad029e02c410e803b06b6)))) (q (q (ReplayFast.packedGroup 6 0x126e24d88de866b3b8419a4485890a1f3214cc29916391e5e1fb894688970084225477d963a04ec02c81068ee30ca4104868705a1075649181d48ebf229459247538a821ffa3a0c79f16451c7e5958acd13be2ada386c3ab014202043864327864e1e5a131c00d04c51c2e49b88f681ef144c07b42e788ea0e9c17386308e0f1fa459146fd90321df43d586c88dd31cfc38f46e7812e04c2372caed0d551b0e56986a88d472074353469d959a2caa34cc47f16511a2e2a0852e8d073b7c19a467b963a00e4083465585520d4a325c04b0265187623d847d0411183606480cb0411030e0618b1c8c0f1c6c3b045ff80960d522f6c5871651018e2fd8062826b04c45a6813480c3018403282148a132c74041861680c7160c2bd8b2300c6165c44285088bcf3b1c2f2c8df1db6126a2cbc0210032183c15680970b4114260108019087208540418b1c89eb01b427a40639646008400c85830f4a2c8403184390ffa019c03085088b2b008400c8439012e1ff2031cb230f4a2c842c1807100c61ff22c6c06d00ea08522acc54f0a93035c461453f80d201c410a452b8042006415485a08a4b1fcc436451d80960dea284c021003210e404d80ba89eb2c8c03a8067042a221425844e78042007c00c84390895138e5938f231e5a3d1c3b5876d08b6221c24a8739116218f2269cadb0d7d132e3b88332897b0fd475444b18c1e0ab411744a991f6156224bcb2b0b2a2e542cd4481965213cc0c6883288b30844035821688ab365c6d642e1963a32b4170444b872a201a21cc2390b2d074645581d0885f24b4498820e83c7071c00683270072078a20acb23041e10fc37c84fc85fb04f409f82fd07290d2659286f30691102e29f886e880b0c8416043eb964a26c449188a50aa2083a1abc3a90baa17921a4cb25125e273c34942d986f22e141bb42d185fe0e9c3ce42b995da182a152c2a9047a172c051822e83e72c94491889e83c7082406386ca83a71774300419185320a340b9c405164504be7a68f4f0c56132a079cda31092369206ac54101f102b62a0896a80bf027c3664059817a02fc104402f80be2c9c0bc858f0b0a16342be85f50bde17ec5918b25005e016458e805f124602b406a86f90df603cc59385410576131417584f50a261424287821d072a2ca401d83cf03220d1c02280f915a601bc21e81d30ad903de27a85111652087453282a481e72c9c2a0881d01e605e41908347098a15b44b585090a1e08dc06bc43d166902b65928923164e150459180ad103a03cc15c8179057613142b682eb0a12143c11b821d166a00ec21e839d02b611ac1ad84510ca902b65928923164e150459180ad02f22c9a056c2bb098a138c17584f50a260874594800314ca297c5338a63044a05cc590869b10f6079c4bd87e9110621dc4518683076e247a02fc58f0b0a16342fd85f50bde00bc02c8b1d195a017c06b80ad00f621e2056c6731cb2363c52c8a5314a22f9403d808d1c8a2b347698b251b722c8c6b58e830d46050447282e1015a1cfc3af83471aea1d0433c8b211a8603dc791812f125e2bb4560881d0a3608f411b8d3303a21a243d28d7b0d3a078c6a686610e8e21a46c382711e7214846b98d9b0e9636146d887511b2e371c18683171ca2399473d8e8f0ea607cc66186f3139e22843cf868b0c92157c38541f39a86161c75e8db91ad63a0c3918daf1b860bc418a8e4d1cc239dc7468ea30eb21c6c3b0876504f23a7c75b81f31ad636e469985871d7a3e6c7418b211a861a243b78ec71db6126c46f8f2d1e823d4432184a708b6221c24a867d1eba18da139c9b70bad07ce7658f551dbe3d1419a81ed91ba3cc207bc3210976150432584b081af017c722858f0afa00bc58e8acd195a016475e8241164a17ec5918ed31b7217bc2fa85851f3635ac741858d02e62c846a180f711ea1bf437986fb0df23254661879505c205040df88e30e7e1d7c72c8d4d1aea0c843398d630e8235cc6c48d851b3a1d140c8881d01e6215c6bd856d1b1e0d1c6e8851b047a08dc39087230cbe07441388dad0e4e371c3a58dc306360c343a882f10e520c5c18a872d1ca239347328e611cf639dc7478e8d0ea63a8c74f87591d6e1c6c7658edf066a23743b180d714b2161c0f18f390eca146c7228d331eba1a243b78ec71db6126c46f8f331e8a3d5431e84a708b6221c24a867d0c6e3d447a08f2d1e5e3c8c199896b0ee2110474a830e81af0c845948557032607b406b40f7963a017c02c802f0bf617bc2fa858f0afa16342c281f3155a2acc591881d0ada03cc07b851f0a56149c1398b2301ee023c3d2881d01e62b34592834705a20d1c16580b70bda183c06881e7043a0fac45342d18bae26dc07c803b043a03441bc837d169907ce5928b230d3621ec0f3808912f6248c3f488771106228c0f9808f016d07ce46a8b2914a2294c2498649076e07742f441e38aae064c18284ea83230c841208ac103222ca42ab81e311fa023c06b88e503db07cc41941e3860a1c1a0c8c439025f028c04540f796461e9440e856d159a2c9436888d504422ca45288a53025e183c44d88a30c9203dc53e89b30d7d04be592885110ee220c07b864915161c2a07bc4510321017e592805f01ee05e40be8b2714fe10ba07bc92301ed03ee43f8a7b0d7d03de07b80d5164a09040f680d50bf6) (q (ReplayFast.packedGroup 6 0x12405f83268f771eec1044a41807200d251fc0a3024928ee1aa8828928f0a5c22289468d43030414686a094730e5409a46eb8cca1baa3bccb270b561de2396c8a10cb62f3c307472b8e5619cc3964a358e521cb2513c8c501651a8e5958ad30d45287622f839e942b16cc455424d9b4609346d246bb91461aea15fc2bf061e3aa433884ca942706243124a11812e0872507cae30d551b460bc86d083b3076429244c389862c9a506c2c31642089433381ca941718642d048459cb239143398844941320dc10e8a079d7a109c75f493b923624ea448ce591c9e398444844d99d7a3afc41b84d90aed269e2f085d50c15250675e84231d7d221e52f8a63166d204e26582bf1023107474a47bb86aa18c239ccb291e723d044a046418e7212522cfcb2b0b3e171c2cd45558b822b3425f449b854608ba1a2c555110d0cce4088d6b134e126a15fc811134e35ac3dd833310260afc1a286411dad138e2aa84e2911f155444748938aaa204444941bf934e35ac0df48af9ad6269c457471d8aaa1c72396c8110e59001e6b589a70f76001a31dc9a71ad618ea3aac8110ea91276408849c85ab20444d38d6b0f760b52395c9a71ad61caa2a5c9a71ad6152a31cc9a71ad618e2187c8111ad6269c3dd830e91c7269c47146b9934e35ac35c48e1934e35ac4704313934e35ac189426d934e09b2290cd6b0a411d0e6b58742801735ac0058d771b191dbe4088d6b134e1eec3b7445b8aaa116a24ac555092928164088e8c940735ac6ba4a019ad635ca4ffc8111d1d1f4e0cb86f4891f2ca43c78a57091d1b9e15181430dcd15be0c386d084f335ac40889a71cb209e20e4c5550e7615ba0e1cb2711a2070c1078119035e1f4a0e1c1c30392178a4fec193016d1c9639282f093f7065c2b549f796562b3c351450582f214124fac0eb016208724f9c44d09ed27c646889968f432cac49186c28cbf367432f45df832e177c51f88328b5316a459585c10f422fa4354484b9b1e366c42544c3898e2dbc26149eb832e1e8a4c5c4390ced225e763898a8fab156c2a788d88fa3228444b41d98fa21f540ec49e583da3d124eecb2b08e6276e59585d508d1276605b88dd0c1d275e1db894e93ab2c9c52a86c0937b11044de49d3888e23624e3cb2705de0aea4e2c7270635035610e803b01a91c3e10480c706aa1c3a4e1c32111562cd42a7837c937f08741a389bd80760d8a4ddcb2714aa0472124cda3049236924dacd7b0a36360c22a430b934e330c0a0830a9357113c02789aa8de3083c21786f0935f175433c49ab8aba0c841b949a9887208ca170c2e1134f325464b80c2929736146cb894a894b175425248dd814623724d2c79d1cc9268e47684a088cb17541d485af07e22e8c23249a19032206c107499f88e6201a129c34704a622aa4a2c94517ba25224cdc17b0425265e4d8894e93130be4226837c8fcb06f43f246df92f602244a4448f891e2f6436f4809884e26244044995860a177447849939646207434d439b9cda0e6c7374991814626124c6c2f11b5a370a1d3c3a70411262e2f28f2c930b101c5c8840893072c7444e8109136e229a24dc7bb09360d1440982bf0c823b72178c7bb05e10c6e3dd831a861b1eec18647498f761d22138c7bb04e11cae3dd872a84f31eec13c49818b821aaa404c80904390bd617a82dc92ff11240a5813692e32ca418287150152137a141cb23051a0a0a4b5c35507e125a62088067080d2596733889487b32cac49183d892c72cac49786b692b70ed404f871692ab2c9c0bd84f30989221e74e8eb70eba181c3b2876d08b6221c24a87390c7a3d547a281ed0d063b2c3c989538ce23aa2282c5bd042105660ac8505043925464db89230da920566ab88151ab1252e28d8dac8d5b151c2a086ac928f169c30449419ea23d4c2c38f250ee524f67a68f4f14ce03da49dcacd121124d637f86f500a2157c1b949338f9a24c65d887ca923f21dc4418b3687731fc43fa83b8922720743f6490d855208bc053822888872ca4221855711fb02a427448fb8472085a47bc0af098d237e21f890889eb13d4273c08309cd237615482288887110c594452b812e14aa233c34708cd236611e82371669235604b8134917f0a6435948b38472063447248b186fa2d341bc48a9963a0a34284cb1d0272142206bc44501ad22963d182390c491eee6e882991b9d0a3e3dd828f113e3532147c28f1ac9227e6ab8d591a8a2de46a148119d0a184474140f79e9a03dc7a7480597ca178a377c55f0a5902e610880b904250bde17b82dc8dd723ec0cc434d96560d34402458d88fe2042131c05904c5158e37586ef041d14fe10e8439010e138629f858d00c202ea12fcb2904be158c1828b9b09c1222e79c8a3f1e75221646281190de121fe2f2886f9d8e3b243388ea90e5d1346591828d018e1342436c7ef0f0a1f2a434c30706e521264918b24908f085c5ab8218905b2c9449789cf0d8d0a0e59184d116ce0a0a407c07d1199201e59585ab092d1d163a28d8f1b35164e2fd85f10b251ffe5938acf0bc51fa64d8892313551f5e14682868ec7030c36c47618c0a22b213fc27f0db11c6e38d87628c6718cc3b143158c661d82178c2f106291eee1478d668ec723743b147b591ba3cca198c49b1d863b7218bc31710260cc472b479f862e394a3cec3171ca1) (ReplayFast.packedGroup 6 0x2c425a7cb250de6119c59589230d2a1574354871f0b822b4c5938b8305d604442c48b4d8aba2c3c02384e18872138410e42238446085a5a5caed0c410d1679c834482b710e40ad88d883df07bc10e49c1847208ec06a46bf93821afa0aac15502b608721bcc96f075e19641bc46c39656207436142b99656246c15c46bf95921afa49ecb3511b20a5410a48bf855a04d2402c2ad117d1ab649e821c871f2c9c08e8a530d89076e40286ac83af075c0ed838e96932c944e786f30d252d1e36484b502fa13125a2c87b03cd09661a583511139095612c82550439202e40586448a7317c429c4a138566284a5a1cd3310cd25c659485d112e12d0602782b316592cfe09f846a8acb3d7431e4419810604121bcc5650f8d036e37d86f90831034606880db06f1138604184e08d8b2c9c3628a7d164e1b1456d85e288cf119c15948799652174443c4b3d81123a524f9c5d507e117362e689f288cf0c842334b3b85320402509c5d3032a08a2233c04f0aba062423380471425119e01080d108cd2ce643d89a10db111566c1845514b5251e2a2894690cf1ba454c8867140125ae2ea896a91a726c425488d2855f17ec06082ae9667034406d837e91ab04e446a4b31950214da587c239161d2cbe06880db11612cb62278a3e963f067c2964b138aba22ec589852c94cb3aa419387930bca0cd45324b1194a2294c59286f30bae272c4e88493123e2c4258cc0470c49297e52f8f4c962f272c32443099eaa18f4253830914de18dc7a88f411e5a1794763873115e23a52023c047162b0e1c16c4b1383720822588ca7d0d7d2c3e0bd856c855f06f415787d6961b11cc29b4b0b903a21ec58546a98d522fa43534b0b8db22efc359476384f61d8a584cdad06192b963ce8ae496070b8458143119d62393c188430b963a32b41854b079cf61d52409c2d510252c16595846f0ba20fc2581c6e9153122464488b26960317ec4248b2a954b39643398aa490070ebc401864494d3393453443119cc2299a16dc31105b52bfe04c813295fb17541aa859c85e3363c1784afb861a0c5a53acec706691b0653a8a510d812ae659088a115712be63cf8e6495ef3b2419a4af5887a2362579c35500bd207e2f887ba8fcf1f9c40f44198f9e10641074af18b5e0ea42b34aef8b822b3424b47fb919202ca1ddc0c30a110c661dd83cb08190c2618483188ff31fe43fd8b3695d709b43304ae59cca2b7e73d8a0295b316bc044821495ab256c3dd487f8e6221fa538cad5087229c410e4ad581d60be42044aa3914e0842546c04500dd1c866bd8d830e422a8a525ceb71d95265e6bd86390a3627121cec9b1132e2edc4a6425391b20e74546425184a6094445549ff8042221604b85a08e971ed42718f4508ba3d543b58a4a84c7004c00a82628e9323e40c1888483c7004400781e2862f1d2418b427184e20c5a22dc7490e950c4622d83108613116c184475593fe1d52520c9ff1d45280e4ff8ea0851f0a3c501430d9b920c32500cd63140107462a281d091bf24bc46f45938b262caa082c29902091cb63968b2288cb119459549138de6244a225c01f089527d605f8a4092b702f44ad448582fa12122a5c07513e90c6e2a5831a8a1b142c286839495a317943988ec687cb04ec1f2466580fa08420ccc6650331221e03e871285e7221c7a742dd85e60b7203bc08100ed2b2e573896c91c3238418d4087810e02ea288c5111e99297e52f8f4e8d772bbc35d4ac7855a0aa427e4ac39b5a1c9255ecd8f12952a3654684388c7710fc49d419d934206742b542f18c760bc2509c5d514251c7679c8b29164e3c8c2c3871c8a271d9428947278a421c822f4c2cd088217a22a5c54b0a361c9a55dc41f08d52ae6334856a94cb07b47968f451e823d547a884958c7a1252427c84f0669281673c8a04908b2114532467d80ea102224ac4a70c6e116c33e8311092a0b6a557c3470c9d19e62278678949b2abc18d488f9e8a223c3b58f2d1e4a161c5264ab78d0607b44474ab58f6a3d12557ca730e4d2aa60c38a08946b391472c867314692a967308a92853f0a7c1434aa38a3636b2550c0c304f613f2215cebd1d7e108c2158b349537371c18641599e9a05647a743038606082254ccd6114012a5e2d1859c8cf30ed433c4a95813210b42044a939cee2812548c2b305912a3e0418346951b0e5c46c4a4f8cc2148249ec06500ea022a469c4510ae1224e59180c111a50c761c0831c91233c9444a89ff1d423aa475a875d0c0e3ce459488911126281475e8ebf106e293c4c7893c8cf3027c203418f831e19e2288c5111e9d2a1e2908d84950b052459a4a7b94ba0872539c5210e4510461e9841094e302a411648099d7a3afc41b880894df19f424a4a458baa2912536ce4f1cc120264c7880893f727ec1164a6b8e462712534ce611d62299e73b8a65940a3a72531c8911409297617c838106f5293e7548ea3149d188e75885e68823104420682f90c45296e6e182f092d314846c28d9691d710444b488ea94ab028c4864a4f9d6a1d743c986070d061d940f68f45149b3d54525c63d0391292617f82dc948f21145024a458c3a20a235cc6b90635203618a83350e3b1d940f68513901a1c72288c5110a260872115c0a311b20a8c1154a4391a22b340da4811852a1ee2193ce9f1d6221bc4088ec68093))) (q (q (ReplayFast.packedGroup 6 0x2240b88823104a0e642c7857d0b0a2c945d18061001e02fc195804b11de2b5446988c50e9212841838a8f01d2149c07886ca91df2c7405f808908822d5c01c89f50cf607e428f813911ca024407c43db8bf62c8c5aa805f087e089c58e8060821722cc30d40618b1e16144438209005e01ec11d88e480bf2d5402f85fb163a163c2be8585164617bc2fa82b316421e945ad829910f622344778061164a05c40c081830732163c2c28749060e2c944d884a90ae22584478406182160164550802f00f60ab4030822882170c8458e84410a12185c085813f027a0ba41ed811096b717ec58e8b2305662c843d28b250cae1d8c35982ad11aa00bc131820900960b2202fcb1d16b62d545ae8299163a2d542c78b5f00b22d8403f805e96c32d54104888d16ad2d762fd858516461b6434d87e316ba2c8411a802f00920822074c8ef0e260f942088329124203a25afc5fb16b61c1c156857d0b0a2c8c017807b16ba1b6443d806104512d763d2859516412d6e2fd8b23164a1be40a687e30d92065c1208b1d16aa16144ad820916b607e44724b5b963a02245abcb1d088200e432e4b5597460b8c1d0c017002200543dd439992462c92129c2390476094c1cc83a104392bfe4598a7d843a0d1c17d88b087170e2c46c47ff8f121ffa490c92f124129ae03a821c944b04e457f4263813e098a484cacf1211112e225824304962cd2484c92f1211275e32289d68fcf1e443f348eb815223aa39cca7d09a5125679c8f2f1e821ce47ab8494837306e4595496392462d5459549318baa23c2318c48b0c6124960cb822891c3007c00c809907a6103205dc41b013204e405d48c185c21cfc6a68a991579072631e81c88fb32cac49186a68d4b206c35247a792f601fc46047179e72289479d46cd9b1e2382179c2f31e990dd61ba8b8f06f50de622f87a506f2247c49843798f4a117c1bc4221924a1f620fac7171639020604086cc83df355c6ac8689164207d40f7412b8442086c095479b96562bb44b1428196460a34140474b995a2c746618141132d1c866bd8d8f0a3629aa31ccf3b0e962ca2269c9b309a51626170873f1a9a2a6433085210e4235ec31c851b0e4913ce46686a081d32ca42ab844309d20df41b9805301d2138215ac65911790136190804c85670c8402641b98ba60fc2026c1b9009a0acc23c80d116490ace0dc8b2b009a1a54408892316490a862fe82fb09d10136026804f05662cb458e41ad82f613cc2604189889e0b0202ecb2b159a2d5a026c1ad0372013459286f3165601740c4882516a62c742ae8047173a193c5a7838307020ad41594189964a1bcc0dc82a1035a11e4595892317961e9c3db855d089e06220d6c2a1009a067c0d642a1963a0a842c4847903722c943798b2b124615744d88693046211443cd87b703110a862c4804d173a01743278b4f0541042603e81088b132c74026805d0b1215045a7864f05430e1c1c1838105420a9c15a42a185420ad22c4c695164a1bcc0dc8b2b1246013402e855d13621a4c11884510d5216242e085411176011c2aa817b09c12c662d983f28313062445d8b1896b32c3c2704b578f2a1a9a5a5cb2b079e2d2a0dcc1b916392d56308892313e52d4e41183ea969b05e42b64ad5936212a438241b983720134239855d0eed23de51a872e837301340e081b908e6017456a443391ee12fa1edc43307b5034e1bb80d306e52c4e17d84ea951f0c1c1b949d38c9e09442b6867702f62a3a365c0bf0d950136593804d16562b342ae89d308f22c9449186ab089e178402388bb08721ff40514a15964e26ee46789ba93a72c9c0268b2b0aba2c94491844f008e22ec34a8439142a028a4c4c43f0d4d01360268b1c91770e045a641d7893a1d5a026c04d0bea013c2ae85d5128e0b641c2838107221ff4051404d9176157402385d5128e2c4c2ae80470baa013405185f10ffa075c11d8239087214c41a382f9131214f44e94b1385b20e0421c87fd0145274e4e9837c917701742ae80470baa22ec58985350f76075c05082d90ffa0e0421c4b4f8a7a0e1432749478bde251a5a4cb270efe278c2f140d988a20362589c013002e2c4a128c381070e0942589c48d16250e4621c839111b1295e48b8b488d7f220c35f478590f61e243e546c5964e1e1452b83a4871f2b5c59b4255964e1b1456b838e84a309541284b4d85f20df2599c2ad02492c4648b8ad712e627c23fdc5cf08ae13da3e6c9e10ff51a8e1c6857488cf219c17043d98fe61f221bcc91f0f9905464b9837882870bec10e4111915618141b0405d86420172068cb2b103a0f6202ecb1d0aba119c02e847901a20bac251849f16562c9449186a30aba011c21c856c81a32cac5928923164e2b3435585e1008e028c1598b2f0b4101762338b2b0aba1a545928923102201740688b1c80bb013c22780a305662ccc096815100ba10e450a8b2703121ff410e85db0b960ce40a180690a6e04444554a15934e1ff2408cb2b103a0ede56986a88223055c33b40d1809e15742338b2b169e011c40e86950596034416c843906720e141c18111076e0ad415382a0856b10e40c4821d0c4a020c2ed85cb102219da150cb250de60ab415a82a10e060a645a685b914290ede5958b250de6248c593824f159a294c528862f134e2ba43fe809b068e06241538741076e) (ReplayFast.packedGroup 6 0x13fc4764b63833e14b2541c78915052d863cd8b2896bf2c8c3d2865686bf0ba41af43e98a820fa23e1cbcb0f852d76491871e89db2ca42a684ed09c92d6e2fd8b230e0e1bcc5924b5782f216ac22c4b55836a253c4c382248e2b2ca42ab847f0e290f4e1d483d308252d4e45082ad0591187630e820906aa29261728a48969f00840118321068e0bec2ab88b08933174424c4b0d9e72137479d49f7964e11bc27784c491e7150458647ad9656277c4fb41db84e6076a33fc5c10b56248c17a467582da12a43d646679642199c3f9839e8b9b17dc2e6416182c6058433a85cc8c1323cc33f87dc8a1b14344764293852618225a3c2a9147d1a9e3538b2a96731e544fb442f885e0182597c3cf0f352c2e595892900b91a9e3ca8acf0d4d16c62f085b08fff29fc3ff4aff814626a256dcb2b1246017251cc2a914712b564a4897b02011ffe3ff8b26957f12b43b847df8112084456685af0d551eb63d687de810f026c0434ab1812a157c299489396460a045bb889295430c142278412951f2cac23985fb100d1e460cb8791135e2c82541c7e30f892a060cb89ae8907120c2964269853209a438143f987f22caa3bacb29060a1dd2434c307060a21a43a44a5785c203c236dcb1d00b214220d6cb2712aa2e0c0d641e18d361b6436d8b21055a013c0cf81e091830a3c699829082230c8408847e78f562d1a14fc16f0fcd0a26144829e86270c4c4604a4f9652063447280b11065289e56a8b2492d725ac59540678042019a030c9e100c127ce5858b22835b06b459349c786422d3a4c4ca57164924664f98b2a8d831b0459346bb95161aea47ec919144d1a9e59586bd17c61a9a27ac4f5164502ee55f8b2a80ff0ec403f4085810a02ea03cc3b5018a01e2318c3b30c611afe54186be8e9305c43a4451d8a3a3af2372c6e5165523c600e801903dd234e011801f03dd22562f085d50f4121a64f68b288fb3108459f405386fa014c1b942618a8209823e8c54111951eee4ef86e48f330b2c45346cb96722c8a354c86f0669161656b8adb166d15f64c48b2a8a5f233429642f58d522caa16fc2df05e913a63e88b2280ab2c7402a8b5889cb2ca42748b7309c914764bb8ebe842f236410b44f58c1e2f3c27e44df88a21a4a21bc7a510d9105e3ca8b2a87332b343ec407f80fe1c4a1adc77f07450b7600b801106aa17542034273950210da131c5470a5d06de0db81790f3103c66a18b211a661a2452740b58652135a059c8fd09bd018646380b280bf04fc2248130805f15f42fd8b23082e207458e805f001e005c017806101e1017e2fd8b23082e209402f80c316a616142be85fb1646105c40e826316421e94592805f018613d45d1858f00b2221c19486cb0c0a01141c3803b05b2145c32780b506b503c630f84e6819f22cc078405f8bf62c8c20b881d0b1e221c194826316421e942be8585164a2e8c02f85270a2e033c29385fb1646105c2c7888710462c940a6800113ea0822067c4f5019e17ec5918417104a2d4a067c9f504121b2c3028045070e00ec32780b506b5017e2fd8b23082e20742c78887065205046dc8d8f04c62c843448d330522350c6a68a99136a296c72c828f1b12212c54d879f1cca22540058745062e1d3c3aa851b1af6208c5588ed3164a033c37d86f3029a32b4661874b00021cac53182091d3e29040258eb70eba017c2fd8b23082e208c4128ab1073221a4592405f9c8a19cc02f876f1d2a3b3443782bf1eba1a0c2f28f2f0c661ed47a3876b03121252067c5fb1646105c40e858f110e208c412826316421e942be8585174613d406785fb1646105c412804516a62e8c2c785fb1646105c40e888705ba0ca41318b210f4a15f42c28b2504e60644477838705b109ce2fd8b23082e20741318b210b1e1e942be8585174609cc14c85970a3909ce20b85fb164620742c7888706520e642be85851746234c59289f50072147c3dd88ef0032006c1f280f908a209ca469c2090d9623bc00c851c819f18141f582dc816b033c4db80b511e121a646988690e910b761948b2f0f760b7428f89f5041123be302801f09c11eee59783810c9d0c062ab830106e51b2e16f82dc85432ca4150821c882f17ec591826316421e9458e857d082e0e8435982990d96006400f802109c11b2e2fd8b2304c62c843d28417164a0e845508b1d0cae163c2be8585174600bc28e467b96520c14221451d92b6113c05183e50c0a0be428e84128c0b10e410e856d0122239228ec329089e0be406e80e50a3a1eea20bc5fb1646098c59087a5164a2c744ad844f0cae163c2c28ba3055a028c51f822f008a012c11d8239043a00bc17c87bb01ba104a17bc2df05ed0f6e593821d05d60f821d0cb23103a1e2a159cb1d007604ec08142638bf60acc59142138eca299205ccec90bc9017e02f857d02fa271c3c48b1d01120af405c85f50bde094458e826301122e8c11e823b047200bc20b83a107b5017e58e805f0afa16142fd80890c0a084c33d8b21014603a233dc0a30ff9181611d8b1d04c617bc2fa8ba3005e08dc11c823d04a60f6c17183a0882f2c7417182e900b208741ca841687b70c9458e844100b2082433d8039027e0e5430282e906c503c619085570c36007457f40e9964620743c582ad045d019e00c80670b41017e5aa805f07b617ec591881d163a)) (q (ReplayFast.packedGroup 6 0x33c2d5857f061103860118b7e81b72c9c239895b089e150417587790c3a012c52e40678642030c01c802f164a1bec37c83cf163a3b4c06e88c1198609b45a18d891096002c3a28d8f037e252c1868317089e0f9475480a30baa038440e8865154e2acc21f8db914b61c843cf8e4f0e9e25943aa8067089e0f9459280a30baa16442c0818f0c0a008c17c806f01b603a420488c9084e107c2128947138e22ec36f8a6480cf101c30c899500ce0c1c21c8f391d2a1d241168a031c8a065c75a863f0e521b843ad87930abe1a0c7ae88f30c662c9c791858704c9038622783e5079e0b7406e8b210baa0af42c888490b020ed45608acd15a62c9c5878a0501d21e9407042bd805e0b1456085c1159a118c2b342658eca13da0c7c44f0baa08ec3ed8a250ada012c03d835481d32c9c22780a30baa0874538806f0a82131a070c02111aa20144774067921a028c2ea844f0c320f9406e8b2111c203842bf80670c0903860178af0807300e458e40dd809e2a4206dc0a3082226c44628869129e102454a84ce80df0be406e840880cf0e8407482ad016e029c132404981460aa452a8264807301bc5c98039164a05340008aed12b6281403380a30bc2012459083a1055a113c5058045024901be4a38b930072030c592814d0002256c502802f00ce028c55685e10b22012443d844f07ca13fc1908b210d6603a41568237047a10e402f82f916d222ea033c51b1b1e2e4c661826d0e7e0a3c6bd8d871b3636c400587471a66219c4da830d062e012407887230e4a1e7c3a78b210d12350c576895b007205040518ea915562a7c2f080c3164a3b4c0a68001195a281435c8db91c9e25943aa80671cb2298c7ae844f0e5629041f283271d6a17943ad87930d0618cc3da806f01b60c1c4988985081216044f88427085a1812037caed1d522aac5568be9164e3c9443e8357161e3cb474a8a091e8e1d2439784cb0ed628f424a40678a36363c5c98cc304da1cfc1478d7b1b0e366c6d8800b0e8e34cc43389b5061a0c5c02480f10e461c943cf874f02822c843448d43164a32b435c8e4f12ca1d5401c8aed12b605340008a051b723b4c0518ea9155a17840618e4500ce2a9413c8a41064e3ad42f2875b0f261a0c31987b51cb2113c33983e5019e204c5388f391e9a3d143b38f5d092901264ad80390bc2063c592814d00020124104403980722c9c5568be9096a0d6c0cb89af164100e60618b9317d22ab43d58241005e11cc070858106aa00e45f483dd0dfa2a045904039961e1e4436484c9057a08ec3c886c902fa11cc01c803f0a8201ba070c5e1105101be3f380e1097d00fe10e8395007e128201cc23d046e08ec239844908a6102c3f384bf0072251c1758b3504a608741ca8147007e01ba5c9c6f3164920fe0be897b107e079a5c8c2a9014608ba5c7c02100320a3421c80830ced2e3606082a911a929962ad893c910303041f2427784ee030c38147c5807a1f12237cb2715c2220220dc8650461021e11d841b010d0d5e0178356871b0e341be41b9965616ac23781b88a5f17ec29748a98b5e16561f8802f08fe1672033cb1d018622a41dd84e70b2a019c14c8b21055a1e943594a058bf613ca394ca051cb21ca227bca63146a299222bc4570ac213da5c5c1c709ad2c16156862490f32cac2d58b048f871f0c3e446c1964e2b3436046998d3221e23d0cb2b01a22fa43d04b89879e2caa5c3c0890c051b165938a7f0d8901de064807689b71cec321864105b510ce26e84db031a0d1c45843e1964e0bbc2a0846d08660f841a389bc8d0b030c38e84fc834b06940d1839e8bb30aa42ab84570bb21a125c2ce590ce61d425c0c837140e186a5bfc01d05f20f4a5bec5ab123118062e98600921b030415489310146175422782f9121a13c45bc821c96f70adc27b4b798276011409b4b758f4610e45b8c38d07152da62ad89c295b32c846a1868913d52b564258a9a84e709cc16345999af62d0c4da872501e21c8a1f8c59917460fc252bca570e452b3e4d88a428823175420844f181362da4117441187521042023c321008d121e00b80111656121c1b241bf99862c740a081be85f72ca417d84f109c91d3e3a78e591cc927ee48b896c85bb113c05182ff05b919861708660813304e404c813693d7353454c498193d6025249cc93916451e6e044821515b2260235ec9df0f3519ae4a782cd15a9182656785dd1652277c35e4103820619ac30447fd8ffa27ea0ffc97b03fd2c6614d82ab1669220659389e11101059e0b388d916312dbe06187a504d12db648b894e84f70c8413d4b6b9b3636c25b4c06500ea10325b3c32106f52d962f88af08d7335ec28d86b8963f26cc4d6845e91f72c944db89230bad236e2268b348933126459546bd8bc2175435e471d963a0302184cf39164e2ca42c387651e463a7c75b8ecb0d0607b438e8f4506123e1a35bc5e10d6d1b4e2ad86d2885f083c254842e8da7173c27b435f87020d7a331cb2b10461e6a23ac6d317c21b52124c17b11f503ce124866301e509de13b847508ee183213bc32104ed21f62e085ab05e914160448504901721ec446850484f7150443e42238da205e4111427784ee09ec34543d787ae202a2b7c5ab11b5150e59088a108be1bd20bbc1770add13fe19087a51642157458f44f990f6150a17ec2fd09f2) (ReplayFast.packedGroup 6 0x1b7408d822e825b128409680c3055a09a2272c4e71639138e59485dd048509a6591826909ea19da26ec383088e0df2129c1d5124e1262084cb1d051a0422056c25301590b86593846d098508361708a991402227c330420b84160834080444b8072264a219c5c70b9e22aa149cb8f051a0a4c58789d3068e0bac3ee803b16b10eb62a08b8f045a2c3c1a382fb01a90e4e59087f5032a1bb21c6c2ad114228fa0f7c9c503de29ca17bc5e504510b4e393851b13190b3e2f2851d1d8d08d6699826c84531ed444784e283c30be41c641959436288c37a412b9652155c27240cf94fe208205acae11291013e027856a80d70e4c05289df165628cc5158a1300d60ab404a805106420622035c44f13be2cac2e9806b05a60e4c05284790c0212641b28229045e0ed4025812b005602d2035c0cf032a1f3c4ef8b2b0726029451589e314660b4c4f08b250bf62c8c0a68235055a078458e85d30bea17bc2ab822900d608ba11acb2b0bf62c8c59280a514262c843d9878109ea15ac41381a310560b3c11a891712ce1b1a11ac0a516361ad2067c9df1656174c0ca87cf13c2278c59285fb164605342fa85ef0aae0e4c5198a2b0026005458e8321009a2c843d980cf0ba6029415682350759033e307856b0532068c36d80d9019d08d6035822e836317441828678832b277c5958393014a0b4c11a85fb036227844f18b25164605340ca84fd03c211e417b406b89ba22c42198385070601ac03a844a865325cc3fc880285ef029427e82ad0ba608a40c6822f0c022c74596804b008a08241aa8aa105ee29aa0f0c2ad0c020ca20cac393036227844f18b2513be2cac2fd8b23029a155c37e8bcd10a62c840ca81e08dfb0e4c0d889e113c62c944ef8b2b0bf62c8c0a6870685a70e4c4ef8b2b146628ac4f0873705a61c8c37e87cf03622d6a391c32105a62c8c1c987330e6e155c5198a2b08f22d8c026856a8e432c843d98ab88dfb05b459187e3009a2ae2169c9df165611e42fd85570ba20b4c59585fb076a0ecc4668534880f29fc203439387262c9237bc305089e184a1c9c9df16561bf459183210aae28c45198a2d145601341c986f700a2062237bc30516421e942e980950c5a1bdc051844f0c2a27f43f9857913f61c821c9c6fd164601345198a2b06420e4c156809500a206221c9c45113be2cac2e980cf00322d3c44280ce87230e2c1c9843887170e2c1c8472186aa265237ec9df1656155c23c85fb06422cac2968b8b038a0d92374c4f71095184e19486130411090e1518243012e08ba370c6e312fa25e411246df8ba622a2364c66114e5114e2298b7a880f194c20346bd88a21a4a266cb3511b2133218ec2eb063913162628b8309811a9e6c7851b1b2e2c22126c24d16511a0640e802f0d4d19d64918b2b0b56258a136c26d1532280444f8aea8cbf0d6c56c46559a661a2458144c79a66131a208c7430821116e26784f70e8a212c22d463b9cfa280a30ece7d1481171673e87548b3b1e7c3a745998f3e399a2c8c79d0e9d15ce3ce8e668acf23046c3452191823622005c8c100150a3e1478d8689ef0a3c6c444cf851e002a263c8af1b090b8617086e8896b0b8439f426d84da1ba21f0c32107c1059e0af816683b7076c5934161965e2caa0aec15d02c10c4e1f3861c85e30c4c178429f83060a7a24ac7a5113621dc43941cf839e2c8a23ec0a30ca90d5e1ab89dc88eb1eec59543f18d7a2caa1ccc39916550c7e14c880a861b0c7c52440fb95ba03ea184c99f165508ae3ff8b2682d70604585416982de19d20b2cb5d1655058e0b4816b02ca058c11542bd965617541da83f0855f0fc4595427188ea2c92134c0c304d103c615e80f104e22cac15742bd9b720b8439f828f16860c32078c2e10e7e0a3c5a182bd01e20c2455e8afa88c723e44968060861b0af42314271861a2c840268270880f21ec541427184e22d0c17042719b76230415e8271080e2a6a079cd4d01e62a62208c7450821118e138840715350c36170873f051e34cc43382bd164a224c48986891b1e101c18b830d12961484185445b953609c2208cad504e1101e6c4884a8093113c02443dd9b1e146c3a3435b84da1cfa184cd891b0a197a162cd8f0a362daa12fcd3305220a3c6c782c50a36116c6d88d9b1b12219c170424d832a097a079c24d11e2205407942fb85d6193a162cd8f0016146c3a342bd801636243a24265965211b417d422d8b8216ac05d41d592462c920e7c7b10cb5072e2e28a96834f22f40d3839e837f012c250418f88fa1de2058c0b10ad904ce4d88b2481d31cc443740db889e0824194804b144a1a040994067805e170456684630b3900e601c86f3164900e658e80c301ba2c9437d86f9079e2304661826d16863624425800b0e8a363c0df894b061a0c5c033892f005e113c1f280a30baa00e40ea86710a3616643cf874f01d2019c06180dd163a2c9437d8321125e113c05185d50046008400282f916fe036c566893b0c76216c43087cd039e26642b988bb036a01442af81ca81d316841548db90e42393c4b2875501d2113c1f285d508e616ac414818f0c0903a6593893b0c76208c3e684a9148e3b4c520875900721bec37c83cf03aa10e4338892f0baa2b3431d87cd039e266451a8f5d1d3e3adc76586830c6603a404284e7085a2db2074c02f0c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x36e472c8a631d3a3adc13f86711d96146c19a8d8f0e5603a213fced3112109ee59186f30e5909d6156822e84d700e417a426990f6079a126c0bf007d092659c8b2a8447008400f8019053221ec2708b1c83fb155c37b41e19c9a15ca027c051009d05fe58e8141195a330c6dc86891a66363c18d416f82fe05bc3e7829e836f10245ca840e836725ec30b41779c9e18fa0b3c3ab074d055e2e185a30b29054e50889a8824f3aa4193406980d21712084c12706e5040618285dd089e2642077c68915d629ca076c239133502860518aa0812b18ec034ce591cc1017e1f384890ee900de59286f310590016002871d0bf217cc13a8321006e0e1c22780a3008a0a944bf82d9026e153c5424037963a01b459280050bf62cac01b8b011022017c190854100d209d41358b770e3a09945c78109087208744c5804d0b8219fc4bd807d1642217443187a3032e061c05082cd135a26cc07680510592078c3348095041103b62a0832115621f8423c83ac81431b54336843f044e068c3438ab0812b000421f406990ca19fc0848b1c80bf00142fd8b0100da2044595827504d617cc2fc871d164a26c420d82f50cfe2b245628249163a2e3c0268b210f4a017c592871d01da1bcc26f80ee80bf087402f86f310be1be437d82c902c20f3c22780a300a21edc1528135073e08bc53888ed0fee2dc429d807a80bf0be40268b2500da0c8426f869300be2c843d288a11396274422f839f126a01440cb8b7506e9017e051813500be01a4476850d0b9610940b3407b8a9e15d2034c54f03c100de00282750e3a00dc018807b006e028c0028b770e3a11dc0bb80690642150458e8265147101ee040877080d32c9400285fb00d22cac036807b124616a203dc00516ee11dc0bb871d006e028c2fd8b2b04ea0b24592826b089e0114034809501ba2c843d28b1d14720bb409a813d00be01b418f85f30bf2248c3d680a102fa01ec49988dd0fee172c476840b0a9e141c35140a18202172c30480a0820308bc25f84c1029e102a050c40b097d025623b817700da16f40bc82230a7e0be44c283f111cd01a601b800504ea1c74164805101ba00c41738b7710ba218c38682090d0e1b440cb856b0abe1dda01bc0690aba001401b8b2505ce17ec595826b0e3a025438e881d0e1a08242828b1c812b025459086f30fda141458e409581021dc2034c037000a2ddc38e877701021a1a01bc037163901562a08156806f001402a871d065600dc13585bd049214fc17c8b250de617ec59585f30bf22e1c49180890cee08dc0f1802506b2137c03480890a9e10ec0804069921607841c54055800a17ec595881d00da1e84592403180960b22002c00506122074592871d00da01540188477038a06dc59087a5112a1e8401c887b04fe07f45c840318612207403680310f41015658e8011001a13ca018c4730baa28ea002cb1d00da2c941848923014226c420d867f161e1c7414687e516422e3c1908541068e00c400e800505f20bac1548287038a071c55f80550de6217c37c86fb079e028c3db8135124a113c051828d168e014404a855f00d1015659289b1124607cc2598907120a240c2918afd05ea15540be83a30f860fac29286910d1a06cc3134031864201b45928309124602844d8841b0cfe2c7435f871d051a1f9459087a516b203b437988a10e0a1a4c26f8495120224144e5803104de0d3c26a868b08e618841c9849080632c741468b5900762c3c5c783470a820c843f28287038a015458e803b064200dc2a0843d088a00c4343820911960bfc2af855b0a9e0dd446c815280ab0d8c02a82e5101d03be05182a916f103b6227888081432c74146871d06421504076854106422c941848b1d171e0a3438e806d01de1c7458e828d0fca2c8403683090f4a22843338b251af612d41478ad910961d0c3a2851b1b061a246a18d330cc21c9c58483171c8a16442a083210ce63b4c6c78e5914e626945618b071c9a291c730861d049a07140e3826f01422c7414682eb05ca233403e898b0c2e04ea050c64f070e0e0421c898b0f4601f40cb86870412000421f80a10e4109362a0832112460a343f28b21171e0a1c1a784d505360aac16185770eb209a42a083210b8216cc2d585bd0b721b947c38e9511563aa474e864f1d6a3ac424f84af09723b2c763827b1e9a3c9434183150bca3ce40f68765049909a65878293068e10f4222864f09561a2c2a784a3099903be33f8b0f068e193c17582e516b2035401b803b087a1114018868704122334368807b050e086c2b640ed889e028c1548881026a04f408485b30b7209942d0898b0bb603bc07688ac84cb0e0417d4109971e0a3458784e1068e0bea018cb1d051a01f4084867700621f5416c40a18abe232a034c8cb117611e42d0898b0bc201a411682490439020605083ab010109367968f4510d63d047a884da82af0e04175835c82a701444c0412d831a13aa01bc1c7006d01b6594830508da04ac03685fd0aae113c0228321070e0dfa036cb290bba0934590855704ca0064592806d025a2c8c45086f30f4a1c0c3968299131618d2096cb2900e711b42ab83210fa101b61908b290aae01b415b801904ca16da036cb290bba0934227809b1642155c182846d0b9213b427184e500da01cc21080751172102c29b88cb02ae054c59187a5025a) (q (ReplayFast.packedGroup 6 0x2c9c2a08f250d122c8c33084f50c1e043c58e8d7b161e0a6444188770b16088c726822902060e6c74a859900d226dc56f8aa50bae3b4c74e8451052628d475b8055067e00fc1fb89cf13a2272c79c82f30425034e10f8d7b038e34cc0e08b211a8619843448db9045226c40e38db903822c84699829115b213dc4258a9b1a86002c3a28317033e1984087859d00c22c9c2398b23005200b4727859900d2036c37986571da6262433a82311eba3e24069889106ae3a52114cd8f0a36293206dcb1d136201ec0308b2708e6071c59181c1164200a433a80db007208c435e838d0e0d036e58e8b2700c2087c2d58b0f014600ac008800f001a0c2429380da843f071c0e08b211a660a4456c819f1a861984087827b02fe393c0e381c1164234cc1488ad91a8619840878db909ee212c54d8599005200ac0e381c1164234cc1488ad9033e350c330810f04f601ec7ae8061164621ec0b08f89043e3a5458e8db909ee212c54d800b0e8a0c5c2ce849d1da63c94593844f07ca04f451285110022003c0068a6303fa0d1210fc1c703822c8403085d500f62c8c43d8161164e11cc234416188962c8a09ec67315bd049e28d8454821f1a245438db91b1e365c074c51b1319034e59186f3058221e430884de815303a42f2407b80da2c9a030c1c11642071c591802b0052067c069806116a61aca030c011001e003403081fd165101860cf81c116422cac06981c7164605cc113843f1b7220746a18d3319862bac344829115b22a1c6bd82d30a36363c53989c500f6298c27b884b1536393c2cc80a90c3a116c2ce8069005a00a40158061146a3a7c75b875d1cb219cc7228f870022003c0068f5d03fa3ce474f8db9163a32b476981410ede3b343418633045217947638671024d01864f3893702e60044007800d11f21c2c1838061060e155c227861280c32ca4030887501260b24051844f0c2a2b3c15182b709420dec2a78985163a043c2f0821f0b961ee43cd40a99cb23982049ca7f10da149415a822480f7071c0e08b2101a6067c113802b0052009c0168161089e2c9c02a8b23165610fc40e806d165605cc2508b270a8224dc4f688ff163a10e41ca813d161e16e42d9822d0bc2239459680a901260adc47688ab00f505860b081c716462cac0e08b21033e034c0b98227087e20745938b1d004e00a4015893711f22224227813911fe14446dc8d431a66330c575868905222b645438d7b05a6146c6c78a73138a393c0a08cad000e3c9427b884b1536116c2ce859900d23e1c0168011001e00344f68f5d11fa1d2472c8a631d520c1c395861d064e0b0475a86131e721d743c98527101905860368b2681a7071c5918b2b1a660a440e08ad909ee2c843448db91a8600ac0148027005a089c0cf887b1af6360c42584110cc22a6c169859d01a610fc42b8d8f0a3629cc4e28e4f0b3201a42c58161165610fc49b858b1c9e0a644f38acd119202ec335895d1d522cac21f893713ce162c56680bb11923a5442b88511046209458e887711063e1c76983eb1c8a18fc394863b1d6a1d743c986830c6609fc59d88a7135a3b4c7548a35064e17941528f5d0c7105860b08e9505222b6427b8d7b10962a6c2088d8316421a246a1866105a61674595851b1b1e29cc4e28e4f0b3201a421f8823104a3c94593851b1af6198453989c51c9e3e1c72c8a630526398474e861d1d6e0a6c59588c5124201b214dca351eba3b4c0e4416182c226c42a841619d523c9474a8e450c7e1ca431d8eb50eba1e4c18a8e951d3a3e1c74a8ed3146a0bb2069c0d3001a003c0088b2b12461c7c0fe8b2881a7009c0158299038e2c8c59581c11642067c14d8b1d005200b4008800f044e003459380d3111a0d6459d892307860f2c0b081fd0c2a21a42278b531652105405189ef0d6e1032176cf5d03910a965908ae90922124c5448a77023a0e4c1c487dc84ff3b4c75488fb08a2101451a8f5d16523ce419382f682c32c8c0fe8b531652058427e41c99e4a2c9c07487310bca3b347968ab681a7071c0e0819f005600a4008800f001a034c7ae844f1a66350c5918db916421a2443d8d7b163a32b432b874b05222b646c1866105a613dc4258a9b1c9e1664208859d00d212840fe8b27027204ec2888e4f1cb23984531861d1d2a3c941498f871e72144c13f81ec82c31be40b040d3838e36e4591887b1af60704699829115b2360c59086891a8632b433082d3033e195c3a58e4f09ee212c54d859908221674034829b163a00ac014802d0022003c006851f0a523d742278613054a195c22784a102722cac4918b2710fa393c72c8e6114c6187474a8f250526195c7c380d309420e5409d89550a223ce43b281c91eaa3d1413f81ec854b0c14594429f88f211b45b0429b838e36e4699829103822b6427b8b2310f635ec4258a9b0822360c59086891a861984169859d033e195c3a58e4f0b3201a40158029004e149c7ae829b0b162c8a14dce9505362cac491871f0aae2ca214dcf2505262c8432b829b0aae3ce47928b271b720a4456c84f7164621ec6bd884b153610446c18b210d12350c656866105a6167432b874b1c9e16640348b1d1f0e04ec09c85110a2607b43398adf04fd0a6e22784a08527393c72c8a631cc23a7430e8eb70eba0c547658ecd050f19c47548eb084ff195c0a08cc31f0e) (ReplayFast.packedGroup 6 0x8bc45d821d0b1617fc04c41a79642089429281a68b6f0aa422780a314aa24945bc804f14f516a659585fb06d20ecc1da8a0487832cac2fd847f0782155c24383b50a5d16665958b270bf60c22149c2930a490f9e06082a907cd0a9e6c782a701d116562ea803106aa01222bac3b50b7d0e2609d8574854b3aa474a881707120a94404458b8c321ab22bac03b070e2a322b9c4cf09c6161c79d88308ad72d3c30d404981820122240ce95012a210c1ebce9507ae0e22150c4810541159659485570ca10f6632c83d88ac3155c18288b0883b05b4217438d9d52107431142a78cbe350c5908d330d122bac4b4428581820a9c0de804d05090a1e525828707190ede5958923076d154e48789070dad1546239868a83df3a540f744959d2a3964722884314ce3ac453a849515ed14a6051844f0a510ad6051844f056914ae266876906b214ac16d453b956a1da41ae853b05b514fe267834e80132ba4004453b869e14c626784e3094620c2295c34f09be3d4425183a687bb3ac41c6868307b914a629188bb0b410f7631985e707462ad41ee4523808a2c5228fc6830623279426741ef902e0e240f783108947128c792400b8ace002a28ec521001508d611a85208a33034c07445139d521074339849e8a1f16145aa450d939a1aea282c5d5014612c2260ce591d52391428d8d8f131a29a405ccea90bce02e424ac1ef11ed00c6154803088f7064c24a430d88f60ecc186446988d2254c26044f788ba3ce441842c38c5a2ecc16142cf93ca1da41a282db066a138c167883087bb133c26a83dc8557158415585cc89db1dd41aa44eb8aa60e141be431b8e6228d434a8d43063513967a884de88a7034c22941b19af606c2003c2f10d9a393c00343599eae0d6219fcf57067d129e7ab84a689c73d5c2b244df9eae190a26dcf5506b113567aa833e899f3d542b244cd9e5e3d02263ce4f0b310d167ae834486bb3d741ae44c59eba1cd21c5cb07071513062e2838a893b12741c5449f960e1d5a241cb070eb111a62e2875888ab1ca430e43b18e523a7a13fca931d3d077e15681df08d106c60d8827e86c3127c59542b186c2270206ac36101a905762fb815c83eb120c595417188aa2caa006c013001905b60b8816c83630f2c263415d8562057203bc3b100ed027e04f81f4806b17ec0d882dd00690dae54a861a86872ca423f81b105ba155c3ba81fc816b232405a413584ea1ff2038c097026a01c41a941538032054a01ac3210aae113c466841b0a621834104804b006a0d0c28c414991362cda098cea9083a205a097c12f0dce0a8c0a48130864f156c19340a5814a0dac1a94053860a014a25fc6710bcd12ae754841d109d128e2068f22893f10fc5a544958bba1f6a248c3050ba213aa016cb270a8200b2187c5fd1626087216acb2b0bf6013459142a59d620a94533414b861e0b5474a841d066105267a68f4f0c5614442878149029509f659185fb04f90e467928f5d07223b4c44b4031819600c2241c91b0dc90e066c7851b08962b0a1b0c54106420bac1c0836088d3014437f4455958a283a0a5c14b1669112e6a1844b1641054e154801f004214ac5b98152856b261417c85a083df35ec41b8a07056a07ba229c51b1611112e69986890d910b261648e9c887717842ea862080571e54015441b838a120a1c9cf2f072509fe344827e882b07b43b485871e75103622e85ec881712d456c4407965624dc38443f78a42212a1f8c38713790c7617c831c878712ec1e143e7889e028c5bc40f39b1e1ba40798b6a878712dc32743919e4a0e4459343ad878629e43224391872221ac31e8335075a0b6a1eec33505b50f5e758867314cd0f2e699826c878705443c183d712650eb625383ab8ed207b422e8f3886673cb41c8430f861e3b2419943319d8e0cc21d3c7731ea50e8e3da876687271ed47a341ed83da1d9a1c8c1ed1e8d0e3675b8ecc87173ad43ad43899d6a3b321bfc7430e8d0dee26787448017002c3a2435d9f0e1db21accf870e750d3e7c38640868b3e243b6433f9f121cea19acf890c810cae22882ad0cdd00360068af2865325bc19441db8a82076a14fc473053d05b60b6840682bf2dc41c8415d82be0572193c5db08a5063e0c78b26863f1314593416b82e205aa0b4c6fb02d10c2e3fb87c685f712743ac42d785ae268217bc6f301862352179c14d0d950bb657386e085c3002c1ee42d388922cfa164ce4f15490ad66d2823f1b450a9600c801b073503ee4dc80fa85371abc34786a485270ebc467866a84ff1c9c074421f903a2caa109cb2715c2232408e41c9903a24220e0ca870d4d043e549861c8207030c38e86d881b72be409e40959c9a0252069ca870e4d02562cc809480f719cc572406994de3d7431b405b8e3a36e202ac01913fd00fe5be8b2a806700cc02d84a0805b2c9c2fe82e0805707545604027838e07045908b23004e00ac0148b52804f018459384730b56034c03d81c71a6600ac0e08029004e00b40cf803f00c22c9c0e381c1164234cc1488ad909ee212c6a1800b0e8a36e454d831701a639142c8807b1e4a2c8c013802d0de600e458e830b02fe3e241ac810f1c9e18fc74a859900d218ec5528e9d1d6e1d747ae8ed30c0e28d40e4403f9eba2c9c33a8b2105222b646a1829109ee212c00587451b722a6c18b8e450b22))) (q (q (ReplayFast.packedGroup 6 0x4ac49c80a3089e2e8c2fa85ef172a0ab40d080b704ea2cb41aa80a7008a023c1ca821d0a66090c03a824b0ab102d62c38f23037e00c4591804d1642118443d8ba30f4a155c03580b50c1e05340fe82130326296424841bf83da0a4a0cec44f07662ca438a869905fa064c1aa8059037d04ae0188b2310f601345908b25127200fc59283b3076a00c4591804d164221ec3d2829d054200c4591804d16421e9443d803f07662c941da829d064e0c84095854108e623cc24b859f0972169432788ab06da0a8c596412b807e0b1c2c380311646013459087a510f60ed41d98b2507520a7474a8db91a8634cc148868913d60fdc54d8e4519860a9c04a8ed301e216443398f23033a3ce40958f391e46161c5908e951b72350c69982910d1227ac1fb8a9b19860a9c04a8ed30ce20bec3038765068a0b6c19a84cf13ca1a0c0ed8a4a82573aa424e86070eca0d1416d8335099e27943418e5902550b1e193844f07660c8459487150d3216340c9854506aa016417e81be85430c24593419d95c21e240188b2310f6013459087a5064211fc035858d04e602d43a988e908de1acc50f8a2903390a760188b23009a2c8440e81610d6602d4594428b9086205c53386831d620a2a13dc3ab04f50a4e1a28f3905250a2e2f3828a84c32ad441883a304c10a6e098812a851718cc55a83a304f70d141454235956a08d2083c35d020d01a6262806884df12fc1c64235899e20c4262823484c3133c25382359ea201a603482da807f00fc59241078a7e0b6a081c02713e903ce22780a3055a09d405b8b2d09e2029c48a403f81e6040c0188b23009a2c8443d8161165611cc01f40f380622c8c02680f304c22c82079c26f01e6041c08189951e723b4c0188b23009a330c11a8b270b0e3c8c75486731d2a03c47228db910960a9c54d809503c216441c586070eca0d1413d868305272794145c4cf050b0cd416d427b9cb204aa137c031164601340818b2110f60582079c03116460134590810310f6058459580f308e600fa079c10300622c8c5938ed3009a2c843d281c90b0e3c8c3388673020e3a540788e451a8636e413d8cc306b608d407981c11536164417d86071da619c43398e951c8a350c590826314ce292c34181ed068a0b6c19a84cf0666179c3988a3502fd098e6618db9054e098a133cb290eea0c0a081cb29132a01b408141c19b7208d44258a9b15be39644d2410382062cac7698f2300622c8c0268d431a660a44590868913d614844258b2908fe09846618aeb1b1e07047228db9054e078407885910ce619c40838e95012a120c30381411e76098c5338a4b0d060b3c656831a84c739644214103922e2ca40188b23103a1ea42ee804d1642028c18285650142110c0758395164620743d2887b13e60e8408188be84c32c8c43d87a511421bcc307412b9d52120205ac2ad0146068405a4107820e00c4591804d164221ec0b08464820f041c59586df1651041e59489950256041a0b0cb23103a05841db420b9d620f742c3839083b7299c72c8842834300c4591804d1642012c05f8b52825700c4591881d165224bc3d48557064211040268b210f4a21ec1d083c5122603d43b182ad0df223543408b2707c20bbc13081da820f00c4591881d165224bc3d4804d16422d7c27f84410ef60b1c59385470a8a18243c4887b07420f1404481030f8a0ab448e810711aa115c10540d194da19cc53340a58abe013a038c53d0a9a14da018c031164a01c4449881d076e0a145908913014a001444940a5964e072416e859500262812038c2851642224c3d28b29014a17ec23f80730642155c26b8b27166209bc3c28031164a0a14590889312261fdc1c48b290aae0c8423f80c100e2174c5278a7c814b00c459282851642224c48980c110f61e94594881d1246034436187a90bc201cc1908557164e232c203878913d2151c2a288e9029a1e143e287f7171a0aa42ec8389014a04ac0d082fd12a22272052cad310f620743c48adb05161a5c052420b85fa04aa0f1c305089e0daa0edc5b10541050e2a7855b06e20dbc4d1412b965220cc095818d028500c659585fb006216bc25241ab965601fc2f885fb140a005c1a641378096078a077cd3301dd017e191805e816b18041044099909a0aca03cc5d501462cb4492804e80632cac018855f0e3a02d415483210baa113c0518a550a4622ec1ca821d026e01e404c40b5965600c42fd83210dde071c0e287188133012c2f84031964a026448b88930e3a0c842cc878910f60a1459087a5165617ec018847f0ba609cc26b859b053a06ac3e28267075e0a4c34f820a80632cac44982851642076c05a88a1006102d65948b2b03b60a145908599013211e4247878906ce224c2308b25122e21ec3d281a70d3e25d405a814d0536083c11385f112b62caa105c5e9041500c6246848b006217c403e870e83b72ca459585fb0b32224c1428b2101322c9448b871d06421e2443d87a515c217541b4849707660ed41fd83ff07ea23342b4826303b61e1414e81ab0f8a233c2bc85250d3e17a410542938e3a1e2443d828516421e9457082730f0a06ac3e2829281331c741908b2b0782157c2d4848d01310f06449832107822ca42cc828516422cac2ea871d0f121e942d4848d06ce16544508a0d048a16da04cc5d50552113c0518a550a46) (ReplayFast.packedGroup 6 0x27c0d240f1805e2bc2062c0c50ae9010e59182230b2d00d65928b230de608c432b402b808600d45918b25023e1bec37c80c30ba62c7423f802f0ef600aa021c03516462c9408f8039163a155c23f814d00020c14227895b0eea184a015c82301e22c9c13987950efe132401583a5032e177c28184fb0a02239411b843901ae010a08fc0351646013459087a50ba60c840ab80550476165c47282990326142436d811b023e0c020abc0a70642155c2918a7c82a7114419080a70ad500f601e8b1c815b250421588d9093501c657a80ac806b01c401a409f8fe60af2038c0710c620c142ab8153065a11fc0178615083614bc1aa860d013d01c6182802f08fe054c196858d0aae2e2c20d835502ae151403882ab09ba2c62155c2ab005e054c196847f0b1a0ce42a28071060a17442ab84dd06fa2364200822e84f716ac018827b171e2c3c55742c785521f5a0a9cb1d051a030459281d5014e054c04cc3210aae2d3c53e80990c3506b628481ac857b0754186881f164e0b2c566824f14a61ebc0dacb1f036901a67228e951cb2210c2348a670c0e0a1c3b2868313ca133c0348f51098220c2159cb2b079e1b92153c43f16550a9601e821e804b10e45878b4d043a0e541048a25004a2272150c23b09ce021421689f0808704ec021429d8e621aa2149cb210d12350c69982931b761bcc6618cad02820bc2149cb210d1234cc1488ad91a861464330402b959a00aa0f4c13b03d1083e59487150d32014c2e8830511d506b659382b3035a083a0e7c823039d014e2ab8052842b0854595428b8032007c142c02109c109ee14684b909760b94332820884c7330c1e540478aba011a130c321116d097609882a48497248c592421384261a2459042498b4e168c106400995160022110cb3501ae0e5c1694215925e11d2109cb1d009a224a107c54107b5083622388da83b71a2459041d3855a22841ea41c9910e28120e0c0d3033106be59380af02f60c7a053c5d31165004e2f581af144d003e0e2800f002617ec29c4091814e0244423416182c22c720d0ce450ce6097c3a8406580ca19f20ccc51b161106366bd835b051e197c4258d43164234cc3448aeb08a502ce106864d12d235ec33081611a8502c659486151176186c24480b2815f02bc058416d81120a5c2dd821482c300c40268b2281f7133c27b84e281eb04c4255838d0c0e0982068cb2311421e94388403d80622c8c0268b210f4a03ec41d80311646034427a80fb007e00f437d88190232268446280f50f1903ee0188b23009a2c84068878a807b00c401e803f01a20ea42ea8343164621ec359881d103627741578b2702da1e243e782d681eb20e442086b281430adc369403d81a200fc0188b23009a2c843d2887b0d66206440d84a901ea028c2ea80311646013459087a501a221ec359881b1032207401f89dd07522c9c15784f902da107401e820f089e2ca434c8001060a02840c6819307a60f1c1e8877c81eb26c448b857112ae0e74462814d09e903ce53681be81a300c4591804d16420ab445080f301a21754051844f03422cb402280b704ea029c2c58355048200c4591804d1642175413a858b124e22841568b2d00a200fc5e68169007e26c40188b2301ea23e446286d505ee087417c8409084e0e7207ac2f3164503460188db91646013459088a11986197c1fb8a9b06b6116c01f80f3170a396476982ad165a011402880fb164e3c9448b86711d2a03d4451889b179a0a9c43d816901b6058417d81990c0e3ce40188b2310f600fc72c8ed3122e3a540268d43164209741d6817f073a034446282870d961a0c17b89e50a2209ea0ccc1a1089e028c07982ad007e18041aa8835073a0b2c40f82bd0e2617043d3412f9cb2036a07dc0f3122e00fc4d880f500622c8c0268b211146226c5e6846108c603ec588822111a22b84400814d085e12a45b689d703320ca41d78a510f1e1e1c367883d105e1a6a079c0311646013459088a101e604bc1ab8b2681e71754051844f0752038407941bf8ce6043a0cec673093d04be0188b2301ea0724232412b8bea156c3fd40ef9a8603bc59040f5868603d40368b2681eb2ca42ab847f1652174c0188b23009a2c8445082ad007e25c422780a303422cb4182877506aa011441a83d3122e2b844f840f1856e115a05ac4d509ca0a1201fcb2500622c8c026803f16562c84424881d0f4202d40368b26816b2c8c595881d01ea092437c83c480eb0254145403f8ce600fc0188b2301e239140268d43164236e469986890f4a21ec14889eb07ee2a6c2c883a9172a2c947698e950256163c2bd85ef0bea2e8c49c82631986299c22780a3054e07040f08469050e1a0c3198075007e0ea47228031164603c46dc804d1a8634cc1488b210d1227ac1fb8a9b0b222c9443d812b1272098c74a86731986070415381e108d2299c1438ed30d0618cc2f785f5033a163c1d983b50b0e02d409780a3174617d42f783210aae0c140fe84dd03a6064c15184ef092104be79c8765068a0b6c19a84cf156a05fc0df4075964e3c94081807506aa183c06183e5025e2c9c2a080a3089e155c0e981930eee0a8c24888e5011a27dc2a5843d07062cfa097cf3913ca0eac1a282db066a133c0978511087a0e0c3ec41bf946a21fa03ac5410642099401f8b2500622c8c0268b2110f6)) (q (ReplayFast.packedGroup 6 0xbc4918b24805f208c2b1843f164219a439080390f4a13a419088a1073e1efc3de8d33104a207428d8db91b1e35ec22589c500fe3c945938d430cc21fd401a83eb16421e9433980391b72146c6bd840b1b1e19344c683f71536131c25a845b0b3a13a414c868900062c74722817708aa11a45928ed30012181c51a802f04fe2b8c562817114c2261c1438a330dc61a0c79c823f0a7619dc59e802a806b208c2b1843f164219a439080390f4a13a419088a1073e1efc3de8825103a146c6dc8d8f1af6112c4e2807f1e4a2c9c205864d131a0fdc54d84c7096a116c2ce8667058615dc112803517d228cc50c8a2f1e723d3c1f58e4502ee1154234808f1d520ebc358896d139e2c9201ac0391b72207428d8d7b16421e94450840b1b1e19344c683f7153619a41cf844b138a131c25a845b0b3a1fd4411882500062c740b8809914460fac11680348133000c0b88823104a20743d28039163a3d3c04c85c1153a0fac01a40998ce6000c0fa86ab1d52222c24f83eb011d00d601a88fb164a2744017408f800639140bb8455102e0c543b2835d05b60d3c26789e51da61a0a03fcb210f4a065c0018b1d13be2b3403f8923164901fe30589a71446033c50b83a5059615043278265070e10e445281230269013e2ab83050bfa04b201acb0f009a0c8406a82b11642091401a8223013615b42588297052a183c2ed85dd0b96076445584850fb900e60028b25164e000c4ef803906422c7449181650c5e05c44d3886310b22174574804d0e72013c1038205002a192422882a9014614a45a389250149013e5908ae9164e277c0018171159a2c743f0845f00a2065408e88c90afa19a40d180d9168d00e65938acd10ca092c135403580320a12017c6f3123e21dc00a402b8ce63964722851b131a210c5338d7b0452130451a867115a1009e16584bb154500561028b168027030c1dd809880072c740018b21002a01345914003802a2c8c3d280131e462c9401e851b1af600545918ed300562ca401385871b723ce46c78003005e0d24722867304be396425a8751051e0b1454d89a5009e000c00a8b23005e00ac5948039164a24bc01e89cf0bae009c4ef8aed0322143400987df02fa1d0401a404f9d2a19c40268adf0816120c3268607131a1d944218a67050e1a0c11a85e70e6228d422589c4806b24fc4d68254805f2c940158b29007a00545918039005e00d403f85af0baa028c2278b6501c202fc1f280c0806b00ac594800315da009c4ef802f0642251c22780a1006a006400d801d008a04ec1f28387049a0ddc05e8b670f2e17c42a781970baa0fb41fd81630396152201ac0a3005e02840158b29004e00545928b230072000c4a38acd064200d424583b30baa0bfc31882df0396168420982cb08720a8c4bb89450a0a22ac4e1829916ce04fc08d81b2806b00ac5948b2500060c84576802f014200f44a3801500562ca45918039004e277c2ea895b006610e42d080c104ea2394151857f0b46065c45587970096013c104808f0ddd00ce52e88bb00a2157c2a78135046e08f446c841f0441000e0098015164a00cc051803d089e00bc01a80031b7235ec661835b051e2d0432f884b1536104428d8d8f0c9a26342ce8f23016503060218604816700ac5948015164a00f476980271e7201a2001c027159a07542ea8b25002a2c8c0158b2913be00e42f589b111a229fc521823113aa178c0e682250db213f441f8003055a16045054035889e256c05185d50b5e0ea40708b6511c202fc1f2860480672c9400a8b2300562ca401c80c1006626c401a4033802a2c940158b29007a004c0138f390ce62c8c72c81a11c8a363c791851b1af63b4c2c38db9006634cc344804d052201e4059844b051e212c4218b09138a269451a80f30a2609fc07a40698ce6161c0348b22806719cc5918e5903423c8c7698587009a00ca034c04d00673a5472c8e451b7235ec6a18567058a2a6c4d28adf1b1e34cc344840b00f21984326806880272c9401e80151646009c0158b29007200bc23985ab0f4a2c3c578884906422b3401980d1039e05cc0c880130a8209945ac8019070e035432789b7059612ec45381e68067009c0178b2508e62bc456685ab10920054591802b1652277c01c803302661a4c2f589f10462077436c84fd110621dc41f82010926033a019c03d0b562c3c00a8b23004e00ac59480390a820c844a38265006600642738b590c3e0a5425d80430866193a019c3210a82099406a8347043a26dc47d864f0712114416584bb00662b3445380e704210306559865a816f037c108407988ce350c6dc85190cc1009e0138b27005e0c842a84027833e17545938473163a00ac5948015164600e40178b25007a009c2d58afd10920904047808d169a02dc4ec8707168a2a9c41283eb05620aec4db8798802b00bc03c8015163901e658e80c505ba13ca00ac015055200bc0158b2911261a840cf8321018224ec42e85d500f2157c29440c191260014593409f8a8209ea033cd3304da35ec6a18aeb01a62b0c6c780ee802b005458e4037868e0b6200ac02f002a122c24680c7018a233415487d6802b030401b801505b900de062802f119a0b1a00ac3b300220054078802f051a03043f28b2103a600ac59485d5148a019c5938893002a005c0088001164a2c84004803711be) (ReplayFast.packedGroup 6 0x17ec6dc803d1af612d414782c51536084474a851b1b1e3c8c76980db05aa181c02682550d06112c1698286815b028c05640e5809a197a066c333082a15cc11a40bf8f4a2c942f785fb007a08444d8800d11a2175458e844f132a249c2bd8321019a014c0604027864215042398b25007a16ac0068b0f0cea0a2c06a8347136e10f41e1864f0bae085c01389d11396095c2c240b78726133a032cb290ba219ea031c0bf0c95005e2278017164a11cc01e85ab163a2c3c10281cd025617bc05b8b25007a08142f784730cea04ac16e85ab039a068c58e8b0f089e005c4ad800d11a226c40318b25039e36e401e8d7b19860d6c1478b1d1682212c54d824f08e6068c74a82dd068617542d58b0f089e39644ad81411d523b4c06183e5195a28240d881d701b60bc434180e5089e2c740fe83050aae2d340c98065061d039679c820b058e0b22031c06306420334126821d041201145a68a3f02be086c1bb85270da102de2a0832104ca02dc10e8b5909ce1084214829507be270a05bc3210a822c9401e85ab161e003400c83e500760e1c07c83c3016d0336592812b0146175401e844f163a0be415e840901ca109c212890b129a153c1614017964a00f458e85ab0f4a06440e980170ada116407589270b0603341908b25007a074c2f785f5163a16ac17d860500e2153c29140eb88e616ac0e640cd964a16ac37988a1039e24e458e8017168a074c44187a5001a2344349814513a2272c39e8ad700da088c50e4017964a00f437988a103a6073c49c888310ee2c743d2895b001a05f40bd8179096e12ec00b89270752018c06688d1136229fc34983d913a2272c39e806d04460e7c3fa87ef0a1e117a066c325068e193a00bc4730b560732006cb2701d617d42a08b25007a2c744a38473002e00342d5895b0206113c1898b5702f215bc0c781af063e15b44bd82cb05d6053c1ca821d0712051c06680d7166a03544618423136219d44a640eb840a2c9a071c28701ed005e1d48b270b5611cc0e6400d964a2c741468b230642003407180e7018600f459384730b5606bc2a08299002e03ac00b8b2708e616ac2c181cc81d707fc4938063068e03541b182eb043a01344d88b210daa1e941c48907120a0c2a00bcb2708e6058a006cb2708e600342d580170022072a006cb1d051a0a641108b1d164a00f459385ab16a203ac0068103089e08240bc81ed0ad908865928b23009a24e459041ed87ca10e2075cb27163a150423982eb0986141c075850b052a0a5c0e985f5044103de34180fa816b1da405a404f9d7a3afc41b84d9131e006c07b81ed046a133c4f28f3908da177402742fd8096049217dc54104c90bde19880fa840f299c3038287040d0bce1588b4c81f73c945938333075603ec11a41298bf626245914109825204220edc1d700e9024e0cd83d901260a6445a407983b601e2178cea91412205a16fc09505f50b6e087846882633aa409883d685af022417783f113150b5624e895305f50b4e4e282c8816f039c05b42cf81862272112c1ed04490b1e5908d4302fd08967918333099e0892161c97b12790af6224841f036d0aee7918683055f0c5412acf3916522c9c791858704a90aae341871b1e4a2c9c5948f3b08ba0952152cd330cc1049e6c78126850b363c1098a730a362b0a133c451139e0f92058c43d157500ce051803280bf113c4ad83050ba6017c45880b10c2a020c27384890cba0f8c19d82668293247c39c81490c1d08fe699829115b22c843448d430cc2034c1c04037864200da05ac4cd016a08fc25183a709bd09563b28254840f1d941034255862208d2103c51f0469080e1d184cf0469005610182070029092e12a803d0f4108fe125823f06b10896125822509b508d6125823506b9082e38d8003041509ee01f8494805700fc01540b9807e02e202fc05f165106be0d78b1c8207040c58e427585862c82139c5ab0cfe2caa095c2b7025502f605e8662845700fc1158b2a806300c41d08b2a84db00c44f98b2a84d700c41e28b2a84ab0a9458e41c19af60702127c411170906c66a18b2111c606c2125c24b05b500c60188b1c807f00fc58e424b869e000c19a402f805e2caa01cc039165502d600180b480eb000c03a41ab800606aa004c009165508fe001833e846b000c1a2422580061352111c00305a90846001846483e707cc595420580060c22100c6c1165506e600181b883ff000c15741f583fe2caa0f3cacd16550776001848683b323ec59541d5800612620e9c0030611073e0018a8e839b000c48c41cb800625aa0d9c0030fd506962aa8b2a8347000c4ed419f8006164a0bbc7e91655058e001880682c3000c24b415791ea2caa09fc24f165504ee1f58b2a82671c2c595412d80061faa091c003077d047e0018364820f27b459540f595d22caa078c82516550386001871881b324a459540d192462caa067c9df1655031e4f48b2a817b27bc59540b390462caa052c4b50dd20b14205828f02c235ea050c8b3072a028c21c821d08fa1064258409b814609d204ccb2b104a24ac17a408f870e168415b82a3115501fe3398e9515be16ac72c8d7b1c8a36e403c884308d2299c14383150eca0d7416d834f099e279414e8229146900d6398887f050e29d429d83331e720eac22e8106805f00e459088a1005e1e943888b24805f)))) (q (q (ReplayFast.packedGroup 6 0x5040148d33031a018c6bd8291051e0dec4258317170a0b54001899d0df21bec3d280ad002e2c944c48e95007a330c3448e59195a013458e8141005234cc0c680631af60a44147837b10960c5c5c282d5000626744e489cd08fe003453f87a51622245c1dc8065002e2c944ce89c9139a1be437d800d14fe1e9458888d1136201ec48f87c103d62442032c7cb06f20a645448065002502b6056804d064221543808051031102b603d87ca81571b5c2a984a90efe10d43e4829910ae1fdc1dd816f0712019453e40a784e2175c48383b9117a1f2414c817d163a32b40a0802905aa000c44c8152814b0034592888309a501ee0068017164a1dfc4e68a7f11a2245c0a889f113f2258437840639d2a073c58e8141164a00f46bd8d3305220a3c00b804d1a861a244f58db9049e212c54d8cad0cc2146402d82d50b560c8472c86711da602b4661817f00c60b245a782870d0618cc6c7851b161e174c0dc872b015601ec265872f097a0c342b0895b00a60b04312834102360092031cb1d02822c9401e8d7b1a660a441478db910962a6c6568cc31a662c940268d4315d600f46bd8291051e0dec344884b062e2e1479c8e591da6073c0318db900b60b5405286830c6601d46c7851b0452029a056c01702520812055cb25007a35ec7698997014f0b24395887e814b34cc5758689164a00f46bd828704520b22001ced31e46181c12a80030d05022e16689b101a901ee1c9807b1e7602d203dc00d0b0e080a008ca05002206aa03acab50ed214c411a40038006016c592803d1af608fa001c063050e2c9401e8d7b0ce6299c0018db91b1e146c03a844b138901d672c8a6c80072c742fd895b026e17c400183b31409000e001836880c70a446a18b25007a35ec10989eb0cc2034c142405b9cb2036a025ce4500f501260c581850336069a020c13d093900de592803d0a3635ec584864d15b234cc1484017802e2c8c2fd8b1d006e123424584d1018a233201bc017164617ec01b81c5038e038201bc017164617ec58e82828053350c699818d0b12036a00ec9a51af6146409e829a802f2c94339803d163a005c7918ed30422007465680a50a36363c6bd86f304c61934584837f062e330c0a080c301ba295c561859d1d2a256c16e8a051b7204bc16a8607089e0f946a18ea9001a34cc344800714ce3ac41438683006e00845038159005100de00b8f231da62c9401e8211003a029428d8d8f1af62c7437982630c9a2c241bf83170186037452b8ac30b3a3a5409782d50c0e113c1f280a30baa10e44728255132a029c0c98355072a018a014c5e704490076026801d164a2c7401e8d7b12b60b745028db90816049a00ec7a5163a175400e809b006e00a402380930fa62392014c037164a00f42ea801d01363aa4014867304223a547228e5910860684190851b1b1e00346bd8ed30146113c1a1804d11ca04d42c3840b032e014432683f70dea0b0458481a91e72078440482db00e900de1a1855f0642148c00685870abe007475480290ce62c9401e82111d2a391472c8843163a068419089470baa3b4c22788bb12b6028c16e8a05009a03044728db90816168c1fb808f15360b641be81e100962c3416d8209155201d200ec321047608e41a3801d0abe00dc00e855f0642148a01bc43905f222c200ec239005208ec1a38237047a0c8458e8947003a014401b854f0ab6035c10688d914ba0dd40aa846b08720f7c01d80f90a2a145c0d9401d814608e4014823b068e0c84024808b164a249c01e8239005208ec1a38237047a19cc1088e951c8a396458e81a10642251c754800d1af63b4c00e803b0ace0b14020858701563ce4056854f0ab6035c215815b04c203e40eb82cb0a2a145c03a816115de2a6c0fd805b130502b6190852280832ca423f83050aae11c402084ec811710e417c80b11161012611b8e5903420c8472285d5001a07fc04580490b0e2ca41078629049101260238b1d00922284380809280932c9401e8d7b0ace0b1472c83210ce62c744a382111d2a17547548ed3015a012458e40ad932a04ac2918db91e72153c54d80ad03b502c617c823904760d1c11b823d163a251c2a7855b041a23640db80fd016102ae19083050aae014c26e84b3089a0b343b040938fee0e22045c5d5011607fc1908b1d046e10e405586190a7a0922014cb25001a005c05f8029165200f410888d11d2a363c6bd851b06fe17547918b1d1d523b4c72c8093002e02fc01480e5164a249c34989cb13a2228410889b10daa23e43af83b3076a003400b80bf00522ca458e804d0e7a29fc50287a512721c1c1cf88771106070c3fa838e812704b42d68479091601346a18567058a34cc34487a514fe2d24362829113d619345848317170a03ac0068a7f11a22c9458e8ebd1d7e15dc26c898f0dd608e408c8145012503ae0eb860704aa1a0c40b80db131a36e40e440e587660ed472c8b25007a084474a851b1b1e3c8c58e8d7b1da6330c5a08a0506b603946dc828f1096049c1278a9b01b60b5430382550d060a1c16480ef138900a6592821113621754006847f0246077412983050aae2bbc1da875f06421b5422783730a5a14bc53f88f90052070c104870713f902fe59280bf1b1e00f46bd851b06fe17ec25a828f058a36e454d8317002e39645c280eb024e013456c40eb964a) (q (ReplayFast.packedGroup 6 0x19cc59088a10f4a199c13a85770aae3ce401c84b5081636e413681711af61ba422d8127153616745928ed3144e00243798939002a391472c891f05be02544218a5f040d01be2508693015a1a14051832a803f2c746a18893004e03146bd8567024636e4205824f1d2a39645938b0f058a2a6c09380db05aa2be42e0801f003614440bd823911a63c9469982a504520b24143831501362c744498123004e2c9c0628b0f10fa003c11c801b053201bc0c388e50bc208b401e814d0e060ab457f409b843201f40a2820900fe061c79c85dd11c901be58e8893004e2c9c0628b0f0b8208e41238f250412221c04e806f0532048c04c802702321bec1fe84b080df3aa47588ed30d0603ec02785e68063030458e80a3089e03445908893006201bc04482e9072a021c10e87a507ce0e2402b8045128605cc599860e80df2c7401880a3089e005c16580d11642224c6a18027018a03e40358011134e35ec6c7806f0ace0e541628d330d121e940918079081619846dc824f0c9a0664114803f006612ec25c80b30ada0ac421c81ed01de250c13b403f963a0ab458288a1008a2cb2018cb1d002e0b2c0688b211126006c00f80230472026c011806105de2c740688b2111260b8c11c80a3089e0b2c19080f1030e05d43d280dd046623942b6884702da0ab401f8b1d011208e444982ad0552046c08a8105095a0824120818702ea00c43d288e50ada183c2f085c1015602ea01fc5cb077a0f340c88b6f007e050c207403f963a08e4051844f05b20e1419e803f02da1e9409282b70546043445585b50b9602bc1f94125963a006c0928aff0322024204dc027018a03e40358011134e026c30284b90f4a00ce01980271642029c50a8195036a1492030cb1d00c227d2078cb1d0412059c43840d1809a224c58e40cf821e11a2059c003098e1e9458e8191007224e444180d10de60c843d2865701e202cc004804d04da1a246dc8b1d1da604ec72c8e4505f628d40798a6d0a820b5c1d884691d2a0a1c14e802b0c6603ec29d80cf0c163ce40b8888b146e00542a1409980060262094c0030791048e0018038806b000c01a411f8006085208cc0030565040e001852a81fb000c1b040f9800605c2030c00300c103de00181f281eb000c10040ef800607d2075c00303cd03960018398817b000c05e40e18006076206ec0030455032e001816a8193000c0b240c7800615f205dc003017500c6001803080bb000c02e40c580062042060c003057102fe00182f4816b000c0d240b1800605da056c00304622caa055c00302ad029e001813e814b000c09d409f800604ca046c00304d501ee001841680ef000c317406b8006182a031c00307f1017e00182a6807b000c083403780062e22019c00301e900a600180f0804f000c06840178006033a009c003018d0046001869c801f000c059400d843e000e0068003009a2c82006cb230bf62c8c0018b21037a157413e80c9019617c429a40038006005c4d5804d08060fec591827d019603240cf4003963a224c3d2800d0006005c5928917001e1bcc4e785570bae06444db805e801b003c006800300d6005c592850d122e1bcc45089cf0026251c2eb89ad00221ac4399812b0f4a06441cf87f50fe214942c28027137500460078321000622843d2866700222c9400b89170de6273c2eb89b3135a143400687ef0fea1fc41948b1f0b0a124c01482ec80230e7c02881888007003c592801112721bcc43b803d0f4a064400986731c8a018c6dc8d7b0ace34cc4258a9b03c2097c2c889471cb2210c0958211021e009c74a80028053005c592850d122e1bcc4e785d7163e2b9c12d844f06421e944508947005225b40dd83070e9a04ac2ea80a300a200cc0478b668053245c2928b1f11ae2b2a008cd330bf6004c722825f00c60034190813700221a8474a81c5013e00a404a8591000500a6592803d1af6159c4258d8f006d003e69980771b7200a4007807700f63a5403180131c8a2c9401e8d7b1a86159c661865f109636e41098aeb0382025412f85910bf60814001407b802236e203bc0131a8639140318b25007a35ec2b3884b153607843398e591086043c12f859108d2018c0098e451cb2210c3398b25007a3b4c69986890e9628d413f82870d0618cc03b82111d2901de03180131c8a3964421867304fe0c84592803d128e003476980a900ea3ce479d85570b0e0e8c11a84cf06663c8c2d5877b07d217d44ad830d0ac207f4128808d0ad9003e2fd813712b617c40b085a30642005c0ea81dd02ba155c08f83e3119a003c14481d0802301dc00840659cb2012a031cb25007a35ec32a81271b7601346bd823e80531c746dc4013963a004c59185fb0502004e108801280070b54001401380c62c9401e8d7b1a660a441478017009a1a24425837b001a29fc3d28b111d2a39644d889171312330c0c68317170a02940538017164a00f46bd8d3305220a3c1bd804d0d12212c4c48cc3031a0c5c5c28063001a29fc3d28e95064239644d889170df22c74656814100520b54001847f0aae02ac00b89891d2a2c9401e8cc30d123964656804d163a05040148d33031a018c6bd8291051e0dec4258317170a0b54001800d14fe245c4ce8065048e10dc14c801280cb2c9400b800d162229fc05283b913123a5401e8cc30d123964656804d163a) (ReplayFast.packedGroup 6 0x3a52002ca6d163a3aa47928b0f00860ad41788a0907363a5418a800504fe1cbc39882f680430224168826902f203c200fcf2505921cbc398828715ee0c5407d83311012062c0274015963a002c0268b21002a3aa40a08cc3003235ec6a185671a661a2442581231b722a6c03c8007098e10442ce8e5914da03cc234851b1b1e000c792801f0302060c00080a4803f391451a867305360ec400283151d6203ec0a58cac802b2c7401e8181030600646bd804d1a86159c6998b211096048c6dc8a9b00f2009c00384c70822167472c8a6d01e611a40018f25000204a41168b0f00123a5400a400b803235ec0268d430ace34cc1488b210d1227ac0918db90822212c54d80790b3a363c1528969000e02ca002c27f0015000e58e800300da000401380048007150400c806d00ee1784013801106420bec05180030c9e00841c386050b7216cc047400b853a12ac74a40078d1235ec6dc82a5045100060368b1d009a2c8434480191af6350c2b38d33052227ac425866103820a4c3798141003e32b46618d8f0d72131c00583170b3a1be437d802700ba21946dc851b000e06fc234807b0022031c00080bb0bc2215c42d840d1da6030c3d280c1005a0124754825d0146113c34183e50c6620240178e950b7a0c64040898505f20092017c2c901521cbc1d184cb016e08d200fcb1d009a350c00c8d7b0016159c699829116421a244f5884b0cc2070418b82930b3a1bcc0a08cc3195a3b4c792801f024636e41638d8f098e146c00381bf08d2181c016802f003e2c7400c80890b7a03b4004402f9d2a0b2405480e2805b2c7400c804d1642048c28d8d8f1b721bcc0a08cc3195a1a246998d7b1a863964395401f963a01346a180191af6002c2b38d3305222c8434489eb109619840e08317052616743798ed301862ca4236802f058e00dc04482ef11ce007c48e81f9010a00b201bce95025e0b541648287055500be0398b28803f11b42de8b1d088206b200cc24b00d9002658e84410011001606489b10159000e72c8003069606847228ed3066e009c0628d7b009a350c2b383210ce60bbc74a80050ac200dc58e804d16421e94013844f0146000c16682e500c2031417582ef0596030400c801f043a00bc13381e90de6175a01bcdb908163ce475481271096363c4218a9b14ce012c14d8eb105aa1a0c3198075054a02e2017c06d163a030c3d2808d05ca01640bc80030696039c44c8b1d05d6087401788a10006011c04980e10e7a0e7a017cb1d05d608740518003088a0cbc070852308a2156c2a781e900e2039c06f8676802b0b243388ed30c0e016c01a80a51469002658e80d1164200242a08d43000634cc148868913d6148444980610ce6146c0a08e59000a009c0628db9054a212c6bd824f1536034c0748af91b1e08a40798a6d0166330c00a80cf018219c4792802f163a224c00a80bd0006002401380c5089e0c84014803905f62974254805102d203f401b88fc80732c742a08321003226fa017c0bf053e32b405a872b02f209fc7698607006a3a5417380f080332c7422780190106139c210898b08520fbc1f68295052e015415b89c2802b2c7472c80d11642224c00480051b72009c0628d7b00061a2469982911a8627ac15280d301d214844258a9b15f208a40798d8f049e01843398ea9002a3c941c580311d2a07bc0178837163a3c9472c8893000a36e40748af900820c541648eb114ea03ec76985e680630b9c078817908ee239a017cb1d089e150419083470ad60d8c79c803b05e2144418a8765046a133c4f28ed30d05005658e8893004e031400280a3089e03ac4d38021002a2c7407580270a820c8406a834713e20d8c01d821d14e2109c18e4021963a0064010808309ce108415080550486262c21489c7056e1ee2004cb1d01a2350c5908d3305221a244f5852111260c843398e59164e3c8c00b8009068e009c06280c100d6048c6bd8ea90bc2363c1628db9054a01e42b0824f153608a457c80f30716005474a81ef05920c54758825514ea09ec36284d8802b2c74051844f0f4a02244c282f9072a087401f838900ae250c307400981a20c8458e8d431a660a44590868913d614742908893164e0024162851b001a35ec6c7864d16120c5c5c28097047604e441b8245002e3c8c3d28e59004e0304035801102463aa42f08a151b720a9403c8087054208bc472852504522be40ce8e951c8a019451a819703be0b2414d829d03120aba004c01701c9000e58e80d11642224c0188b2705de048c6dc8d43004e03146bd85670f4a212c54d824f0d120bac03082cb05ca007c1ca8e951e4a146c0a08e591a660a9403c80db05aa000c0048b1d0482000c72c80d11642224c0188b2705de048c6dc8d43004e03146bd85670f4a212c54d8d3300f22be434482a5049e0bac03082cb05ca007c1ca8f25014600542e084af01323d34017835109520b3c07b402f81aa01fc23d8f38802b2c740bc88930f4a2d3413482f308720e2402b80450e060cac349400980b204140b98cc31b1e08a41648287195a096418a872b01aa3b4c41b803480072c740188b2705d60344590806105960bbc17288930f4a007c1ca802717060c84041807d01aa08741a3808b04121a1c1a88045059e113c1bb806f00060134120855f1e4a2c9c0bc8647005e041c06c81811d2a))) (q (q (ReplayFast.packedGroup 5 0x19cc067810f15d600047918b2710ca3b4c6568db90c0e09e413f82870d06002c58e8ed3001a01345908689000a050428d8cc300ce00247228e591086350c6bd8567058a363c699829115b2193458481e10ce6043c4328db9195a09e413f82870d061dbc0008f2305c20c5c2ce80cf0c0e2c9c13780cc80173a54060802b057e3cec0054019801219cc37d800d0a3601346bd8567058a363c699829115b219345848b210d12001466180671c8a078417083170b3a1e940008e591086043c06780190536005c76982ba80331bec0268b210f4a0004593801701822ca200bcb1d089e0c842ab8b4f0bba0c1420280530a52042c275811b01420adc15184e70852035a004c009002e05a402883210311005e004800f00520004593806300f6017c04f801700022c9c02f809f005201ec0078063001212a40808011136202ec4af86d6802f00442ee8321169e02ec4f888b312b2078a00ac5e700e9002e4f28102801300045938a7f0052003c254804d16421e9459480170012053402f8653004e02c44d888d100ee03e409180f503ee24440f28148801300045938b29118e002404f4005800a00a400786f3014900260008b2700ee28840534005800a0c84004823904760d1c0008b2700220134170800d1af6159c162851b1b1e34cc1488ad90c9a2c2418b8e450b222c84791856116523ce408f81231da601a2004c001164e00140088e95009a350c170800d1af6159c162851b1b1e34cc1488ad90c9a2c2418b8e450b222c843448f231cb2019416a80090aae0c1419080a306a60422004cb29023e048c7548db9054a01e400e8315000f19cc5948255024636e413d4005963a003402680050036008c11c8b210f4a064404880070226045c119400795fe2c742208089009a2c843d282a9024204140b94005963a11040268b210f4a0644190800506be0e5458e8441011203fa002cb1d009a003459087a5032200ec58e84410112180c0048b29169e087421c84e109ce025c0b6835308620f3415182b70221000e59485dd1165000603680191af601346a185671a660a44590868913d6212c0918db9153601e400384c70822167472c8a6d01e611a46c782a512d2000c7928001000a00a4007800b1d2a0b2414383151da60294341802b01f5002e00a800500be089c0018030800b2c74005844f009a2c840518141198600646bd8d430ace34cc344884b024636e454d87a500f2001c26384110b3a396453680f308d20004190851b1b1e000c7928273158e1a6c6568b2d05fa1cac02280050ce20a7c00f80211639007e74a82c9050e0c547698034800b2c745638ea9000a10ec23c801f0042) (ReplayFast.packedGroup 3 0x474758871703e2001c42d8ed30066000c341801517022ca2003c01b001a146c0268d431af6159c1628d8f1a660a4456c864d16122c8434480051986019c0048e4503c20b8418b859d1cb2210c33980cf00023c8c087800b02620c547548aeb0f4a005c003401b801a01345908689000a146c66180670012391472c88431af6159c1628d8f1a660a4456c864d16120784339810f001604c417083170b3a033c00081011da60aea005c04d16420004593800b0f4a030400b8b2880172c74006851b009a350c6bd8567058a363c699829115b219345848b210d1200140a08cc300ce002472281e105c20c5c2ce8e591086)) (q (ReplayFast.packedGroup 2 0x4593800301ca004c065814d01922ca40268b210f4a005a001c0011e462c9c0268b21001a00a40078d7b1b1e0b842b3851b058a34cc34487a505222b643268b09062e001466180670b3a002472281e10032018c03d805f1cb20c843398843021e033c0058ea90262113c18a801b1d2a004446488450176) (ReplayFast.packedGroup 0 0x5928b1d1126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400002040000040200010000000000008000480a00000a4100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400002040000040200010000000000008000480a00000a4100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400002040000040200010000000000008000480a00000a4100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 50, 53, 55, 77, 79, 87, 90, 107, 156, 173, 182, 206, 213, 234, 250] 0x4000400002040000040200010000000000008000480a00000a4100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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

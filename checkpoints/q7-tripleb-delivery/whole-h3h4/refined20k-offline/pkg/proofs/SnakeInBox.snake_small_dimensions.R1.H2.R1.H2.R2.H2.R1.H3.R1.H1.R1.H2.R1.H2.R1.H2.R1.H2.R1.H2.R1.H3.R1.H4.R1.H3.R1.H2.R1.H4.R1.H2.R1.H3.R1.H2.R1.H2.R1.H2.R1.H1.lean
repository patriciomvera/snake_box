import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d7c09e8f6084cb3f84132426993ea099e17983988487090c7f5426584863fa2124c2491705098e53f8a7d172509865928b1d1725097e12f86268233046408f889884bf304c31442558bc217b4313425396962c944078b6684a329c46328a74849f28042a48238849b16d42ba424b8e4e1972124c32d17c60cba123c1a3093d091644d8c551131090e7f2814b1fcd09063428a6e846f152411b423f8e821cfc096423d96561a143be423b8faa311c3ed42398c4230943114237901616e431042358e7a1ce4096423397ea0e6a118c787188a1dfa117c6ef186e1bc2116c8e111c62e4a115cb2b156e1df439e873903e204b442b8a6e8453234c62a88d0844f21145848a3c8227044c5c142258e6a2cac3be4223923a04b2110c46708d21bba107cb2d0ef90836341812c84031a0437741ff86ca0d8409741fd96862c1c5568b6283ef1e940f741f591aa314446c41f395f6317c57b41f19436287409641ef91ca237c09841eb87b2127a0ebc97d03ad079617f83010255044e089894d03af260409841d58d02287432e41d390862a0451f411397062524089894c83a30ba4172812a839f0bbc176812a839b401c80b416382c639f20e5c1631cf507260b18e78838f058c73b414f829e364a0e2c14f1b21070e0a78d8e8383053c6c641bf829e362a0a9c1531b0906f60a98d828377054c6c041b582a635fa0d9c1531af905560aa8d66836305546b241ab82aa358a0d4c1551ac1069e0aa8d5e834b002c6ab419d82da34320ccc16d1a1506560b68d08831f05b46834189811233aa0b3c16719b5061e0b38cd882d305a4666416f82d2332a0aeccbd02de0574657418582de32aa0c1cb2910b629ba0c0c6f9182e1bda0bfc2f5025505f631e863f172505ae4208a8110e50596747885d1d21058e73880011ce5057e6718ce500e7162c0398b8282ab356c09b8d5c82a735e43438d7a82a335a45df8d6a829f361c09d8d888117352c6a48bb91a4d002e0058d391a8d002e0be808b02da343c0b08d0102d633c40b38ce102a605440aa815f02c6053c0059015202631c2005c00b18fd053e0a78c8c82c7058c64b415f82be32920aac155196905460a88cc482a70594669408b82da0584044816702d2348c6928d131a1a33f467f8cf519da336c666817f02ba054c6568caf195232740458c9a82ff32f430e8cb882fb05b40b080891a6a34dc69381711a3e343467f8ceb19c62eb467241719a4e34445db8d1282df05bc64c8133193505be0a98c9c82db340c09c8d0482c302240b58cee811305b40b7816102ba054c65f8cc1197232b46578ca9193a022464d416f82d2333a0b6c16719b905ae0b5816902ca33420b5c16719bd05a666380031991059e66a813519ad05960a88161198505460aa8151196505560af81551945057e0b1815f1929058e0b18165202640446374165801631f20b1c14f191505860a8815d196105460aa8151194105560af81551925057e0af81612022403c6364161801631ea0afc14f191105760a88153193d05460aa8151192105560aa815d201e4034635415d801631e20aac14f190d054e0a88c8f02a60554805900918cd05560058c7482a7053c641415182a2054c806900b18d1054e0058c7682a332140a7cb7b1901002e5bb8c7280130024605800a829b0024604800a82970024603800a82930024602800a827b00245fd800a800f00245f0800a800b00145d18006827700145d08006827300145cf8006800700145ce8006800300045cd8002826f00045cc8002826b00045cb8002826700045ca800282632df45bc8b8e825f2dec5bb8b8c825b2de45be8b8a82572ddc5bd8b888253002c5b88008824f002c5b78008824b2b1c0054123940a002a090c871000d047e4378006823b21b4003411990d6001a089c869000d04464328006821f218c003410b90c2001a084c85f000d040e415800281fb207400540fb9036002a07cc69b000d03de34c800681eb1a5c00340f38d2a001a078c693000d03be348800681db1a3c00340e58d1a001a070c68b000d037e344800681bb194c00140d78ca2000a067c64f000503362d88006819316bc00340c78b5a001a060c5ab000d02fe2d48006817b169c00340bb8b4a001a05cc5a3000d02de2d08006816b15c400140b38ada000a056c565000502ae2b18002814b157c00340a18aba001a04fc55b000d02762ac80068137155400340978aa6001a049c551000d023e2a78006811b148c001408b8a2e000a044c5150005021e00385130009021600385110009020e003850f00090206003850d000901ee003850b000901e60038509000901de0018507000101d600185050001019600185030001018600185010001017e00184ff0001017600184fd00010166278800880af11e4004405587a60022029c2bd0009014615c8004809f0adc002404d85020002025c27f0011012607d8004808f03dc002404581ea0012021c0f1000900fe0778004807b02e4000403b811e001201cc08b000900de0428004806b020c002403380b20002015c0570001009e0288000804b013c0004023809a0012010c0250001007e0028023000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xe347d9414982923f1a1c1c3831f760e347d8438382923f120e5c1cb1f720e347d741cb82923f0a0e4c1c9071e3d720e4c26b1ed1071e0e3838f1eb5071e1358f668387070c1c78f56838709ac7b141658386071c0b28e9a838f0e4c75441c387223ada0e0c1c10386059474c41c387263a9a0e0c3911d6906ee0dd81c102ca3a5a0e0c3931d4906ee1c88eb2836b06d40dd81651d2906ee1c98ea2836b0e44758416382c606d41e38e60836b0e5473741a9839606a41e38e5e83530e54736418f8392063c1e38e5c831f0e547354187838e061c1e38e5a830f0e547344185830a070c0b48d710375061608b8d9c82df05bc0e081b5035235ba0b7c1171b35057e0c7838302be061c0b78185072d0dbe7da8ab91f6d0dae50b86670e5a10721a7c78b0f1e1e443c6836b10a204c429f88d5069e0dba164c99d0591030e09b811b01ce030a1decf251e4e0c8c1de43af87560eba224c3ab17062c241d7437b826a15ec2ba405b826a018c02d42fd9702202c1bd42d99402269c1cf42a980020aa216bc13500fe016a13ac13505f909a653e8a7f05b20b5a09ec13d1326282a004c00904e9094e5008268849b04d4126416b8012094a002c00502d5075609b81d4888f0d5c5f38358888b183460d8612888705045dd8142847708ec5c040918272024221ec00710410ca61948b82886f0004418414b82962d0221ac14d09d910ce3eb8b8088631f4c5c0442f92962e0a147c001051d10b64a68b828857000c2b04429827a282a213c13701850c9e1938b8286570cac5c1432d865a2e0a198c33117050cbe1978b82827704d402d4029826600a207fc13b01fd108e2268b848843111c5c2441f88922e1220ec1370cb9106e2278b84882705345b1440f80122d9a206c7d91701101609a857488071f6c5c043ff8fa22e020d5c00909e905a60d581691aa6352431b8d4a82d334e40b443fd97021f4c61d87d687f72cac39a82f087f31f942c4860e87e337243808dca87cf0f8c09543e59326266c5c943dd889a2e121cbc397197505a60b48d4087130e247ed43d587123f620afc15f19cd0e0e1c18cf687a72e0c42289dd12910ebe5c183af06ff21144a842e9826a0ba41bf43d19c321e4c70d43cf8a6a22821e6c70f032604c4002812e878f395c40a8e54878b389c70c8bdd1c350efe77088e71dc50ef64ca8b928767167c03f877c87630e645da83a0874b202c3e8437b8ba61f420f0c1ef06f604c20d8c2db073d06961d283bd074106662ce820e831311bc083845082e31674310416d8d0a1bba0b0c0db03c1055606d8259027d054e332866904b200b409f41518136028444c414f82661492044c67d0f1a1e02005c1510362053c0a981671aee05540cc8189001602240b0816d1aae35640b881a51a26352c2ee8ce4834b33ac67f81a51a26352c30b8cf4834b343467d8d0b1a4234c469c8d428313062468d81a5011634b20ccc1a5011606646988d45001635620d8c1171b4105466d98db1036205446d141b182ce35cc0de81c5032b045c6cf4167836206540b48d4502ce066469941959aaa05a469c8d4082d3059c6978d2d02e2057468b416782ba062468e415d832a0ec41d9816702d20e5c0ae43b382be33a21d8c38319f10e5e65b854b19710e5673180071cc90e4e74e80051d3d0e46755887b1d590e3e7a98a011ea90e367d68aab1f550e267eb8b0d1fa90e1e7fb814d1ff106767ff8009200106660c48d21033a0e0c0b08cfc831306641c3815f03110e1e1c18cfa822f36546cb811717090e1634288050f09087e70c821f1c350e0e679859f19e90e06342880504490dfe033805a86fb0f8414a841285530aa4161828e86f720fc451437993b2274c5c943738f1e1e340f7436f91e22e4a1b5c8d111b614fc1a7813111d62e4a1b4c53f02610d3e47488ef02610d362c8862301921e0a1a5c585026a24442c6824c86931bcc0708347814a04c219fcb83067e316c4a74345948231345214343817a03343114341867a1e9c116433f928e2e0a070c6ef01c21bca19ec7a90f5607ba19ac8110cfe1bba192c07d025d0c8e7928f2704e626745c142f195e6316c57d417f85e205fa028c35100a20d5a18fc0df01de1bc218ec62501720c5631881308627067c0d0812a8613041c182c0d302e6051217fc20501a6078a17ec1a100b50bee1fb83f502550bb62298459172102e631280b90c410b8e4a48b8285c3081c09742d98c8e19245c942d7950629fc53e8a81026219043218b9285a73e445428f92859f26644cf8130859326644ca899f02621c245c941e183ba2ea40f042c1970a11345f58446848f13441234223923e088a15dcb810fd60aea15fc79b0f2a2e4a15ecb81100e1cd43eb42bb97021a842dc880b04750ae63cf8b92856f2a1c5458b92856b373c6f242b39c32082c70d42b193ea2712152c5910f050a7e341827e84ab17b42f08255053b3054315429397021a843ed4291970a0fac2328278851b25445c1428b957609ea144c85b156e08a2143cb8507d60a162338278850720442cb873d04790a06595867d0efa1e142cb80f904ff2cac0f8827d94e6314453b427b970a11145fe844884f311145c24277816e02fc31341499f7e05247e0427596962d9a139cf2506ce3c9a138c131107e2542137c39d17e20e62115c685045509b677f8f1084d7)) (q (ReplayFast.packedGroup 6 0x732322cf4913c63d1a320c3f11b4518fe0168457069b036409f40b5816a02cc310420d8b220d343be8545041914160358505025d18f646b80e103dd04460888a768c770eac1d1461d907628f230bc2af07820d6a014c02d0051137e09884df1082047c45146098c6214bc2928601983218322fbc6330c6a2e4a2f7c62f0b2218aa2f6cc1b0519179e098853f0639178e31785910c4d17861e08a0103de155c270445188ce11422efc8a1114614d4555813e849b165c12642ab85560a3a11cc59d0471177642b812c81cb03943784111822229ba2ecc63b0c722e4a2ebc4570841174616285cd87820ec22e4c851000911fe77d8f0f1e3a11fa2e2c1ef0262210445145c1941a2bda2dacb2b0acd15ae2b588a28b672ae446a45b1899e127a2d7c6fd026116b6037858a817f02fc05b86228b573e1c7ca43739c321e7470d42a59e123c64795416f83de0dcc152415d8b2e1df2045c15d011605ba035cb8300d60d9412445a99b9205ec6e545079e4a0ddc793402f825e12dc01785068b4f19ec53b80f70ded16960ca819c812705b434280928b4737c46fc45a18cf21bdc07a87868b2719e43c280f50ded162e06c81da8af712bc24f45779c321e8470d42cf9e4a0b3c79345758f0603943be40c7851a031c1714573907210da2b8c8d5189e235a2b7ce7f108e3a02049c0930ded155e500853f03e911fe23f849909023cfc24281c70aad15b62cf83508ac71e2c2b1456b982222822b4ca010a9223522b3c78d0a19159620e812c8ac71e445c945619e3a3cba2afc4650835010602081048abb07bc098884f11b5156e1d5839a8ab3199c096455789163dcc2a98f7d0aab3e247cb4553871e0e0c12183c7032a09940ce45518f1e04c2263c4c71709153e44e8c49113d15362a482888a7727ec2ce85490c4114e62be84048a5b28f40798a448a4f149c0a740f98cf21e343c240ed81f203b43c2452b8c563084312409d9136027445142719706044c0eb858704e1149629786310c21148e5c284570581148631785930c4d062622b81888a3f2e0c4228b1905c5147629e86f3013e189228dc6850b3a2ccc3be45198996137a28bcb8316320f4a28ac095013204aa289cab9083d144609684f9029d06e60dc81b70945143e3c287830cf216440f7450d8cfa1e12285c59f0c41142655c841e8a0f05045de81468a0b2e0c14b836106610a1608382848a07284c27b449d83de1e6c24e45018d5e0ffa27fc1af035a128a27ecab702d913ee294814e89f31ab4355812c89ef1abc21044f5821a04aa279c59f0c4113c641b884b086d13be3ff880f04c5028605c86250142132a276c8d111aa042c1a444eb8d4e1a9409644e98a56053a17ac0cb01d2109a13ac2f5012a09d2273c0cb0202109a272c0bb0192189a271c5850c5e183a270c13103de214446d44df948a290c420866f026113765078a110259136e41d843689b316443c784d78f0e30d43c144cb95022a0c098437b8b1a0dea263c421179a106a1f3c3e107cd05de5c18177096e01ac1244105805a02640828028898b0ab414744c3970612c4033832889770a5414744b98ffe1f7c219417782e605dc0ff44b782e605dc09744b580de0ca21f4c3e9095e091a13ac07f00c609d2259c25d057912a612c80cb027d129e2e58404876b0ed44ee8b8289470b2c166812a8943285450b812c893b08b43ca81ee8937285442a843689333cbc79882731e323c0c78441fd97021ab42ed83fe829b27340a687f703f9070e7b78f4b0385125e7948f38892b3c1c78b44939dca3be2225cebd1da106d675e8ed6830f061c0da43cd9c3e38d21e5ce1f1c750e5e0df8e08872b37d470443939bea383a0d9c1b31bc90e466d38dc0822f045c6dd438d9b4e36ea1c4c387072e38821c3c1bf072a382a0dfc1bf072637da0dfc1b30722379a0d9c1a7037e37420d3c117036636f208bc1a7022e36a2151c70703160f32125c6ab142204dc340866704950a7e032805f053d0a861e582a2837b1364150415d82ba06f20b7c15d1a7a05bc1c68d50834f05740d383871a7d05260a48388871f0e3c225448d9f1e3e6a245cf8d1f35121e7ba8f82890b3dd47c044819e86072223fcf231e6911f67908f3488f73c8c79944799e423cca23bceff1e2511d676e8ef088e73b7c77844719dba3bca234cedf1de505960b28ec882c739040b1445d9c86058a22dce171c55115670a8e2a889f385c716400b801637720e2c00b1bb506f669e81a682bb06f40ae8d18837b3454695419d9fda06720cacfed1fe5059e0b38dc4830b059c6e1400b82ce002c6e34169830a36aa0b3c44f032a07140de816902ce35d2227c1851b5d11360c28dac833b3fc40ce42439fc6090a1c4cfd30711112e7e8838887ab3f3c1ea43c79f9a0f520a4cfa902910e3e7d3814887073e8c1c141cb9f42072a0e4cf510391071e7a781c684d73d34135838f1eb109ae1358f6482cb3a340b241c19d1607020ddce89037506d674281b482c7394c0b141a99ca206a20c7ce4f031d061e7258186872f381c1cacdf30727378c1c8cdcd037f36e40d9c1171b49069e6a7816e822f0e3408b81bf036635b46a681a6822f045c6cc438d9a760e1e68a8d2882bf32a40af41cd994e057a0cec1cd033a0e1c7fe419d833a40120e6c1cd071a0e1c7fd438d833a400a0a4c1491f7a) (ReplayFast.packedGroup 6 0x1aa408f88d28f0304fc3bfc0db147d1dee555841e818703440614777939e278c1d041a78ca634e432a81a68c8b194c32247758dc63b623b9c12b00fe0d42394c3df05e615ea393c7270e5204b23b8c52911411dbe44288870c151db653a8c5314ed1dae06d80d914791c5608a810d03c9146e408851a8d1700c4450435397021f941fe42a5831e388c71c426b86a22fbc1a941a9854a09aa0c7c68b031d058e345844f1c26058c71381651c7a11d40d4826d0dc611e476c83891dda122c77e87150899061e34581868ecb1a2c0d4445d8d1611723b1c68b02c51d8615186f08b7716ec4e789c48b6711942d9404386ae0d54500885d11b500fe021803f02890dae33f836a80672e0435582fc804f009c0198350806f0d6c01b83508ebb0b143adc46f04f5168e71383c507a2168a2d0c5430e8d164e2d08c230b2503862a4880b01c11d5677088f31dc514ee408853a8d6729bc6308a708abf2044342878885232e142af8bc90521044e5c186b302251a7e5c1897d0d3d1d4e5a7869c8e5f08241018b908e5b1cb4397812c8ea31a0c20e474f85ee2bca3a6c64302791a2e723825d1c89059e34581670e9636fa0b3c1671bad1d2e6e48dcb17a236d23a4cef705ee3bd23a3c5c309f51d1625085648e870b9c2ad474189ee2e0239dc19f07de03aa0ecc06f04b2076c5e981d88e6300c412c81468e3b1514096455f87d6157a38dca3f1896290a38cc5cb0b9e04b20bcc17902ea2e4238bc9c110f60e6a38acf0d1f2e3c747c48f2f038e1aea389c5490cd91c462dc87dc8e0309a4222469f908610ba336c81102d9192e2c2862f0c2113be58484cb0c9a1a7c336864a88b727ec11c433197060cbc5d78330889f116c2278e191c3638445ee8e04890f2c2c51e41c9939224244e240a189de02820ddc1c9090d063e0c781ba8d17059c6ec44878d16121a37fc68b1efd07060e08ec68dc70704762457384e62e0c167870d0e120ef22b4c07b0dc5154e03a8552846703dc11944b5970612fc25a447f9702202c23f431d80f60c722abc8750ae512e61e0856889370f042ab4285850a2e121edc4b917010bd648c849a85871ca42c084a68203040417a42ad87b60ab425d42ab85860aaa216c42d170515e6394858d0af2129a14dc84716ee0a6a14cc84716ee0a621c8c1cd07211bf616d86168df30fb41f7812a8def1cac57a46f583de1bb629788a08dd70bec14746e989422bda155c3ed0555071e79f81c68dcf152437746e5900a13b2371c4cb0cde28fa36fc66708391216088813087130e2424246dd834e06cc15a85a91b691a36795826b8d1a3cec1354039807200ec0ef46db8c1e303430845af8dfe16ba36cc7330e6204b224bcee117da3b8a0e1c49703851b5e2a488d48da327d431046cf8f0630c43c0459b8e46166c29c46cb9c0a0f447068e2285c3081417046c985ce1b1e258849e8d8719ec55b86bf8de230ec37a420f8b361cf410743c59c520f147028e0c8d7b2834262c4cb14ed0dce1f684c483230dcc2bb8130831b06340c88b908d771a2c7be46b98fce2a9c20946b38b0a04c2351cb83052e1aca2edcb810bb61a8a35bc0db14751ad61ab8be506a91ace5c1833117560caa351c06100ba1a8c5c046b190ba0abc354ca79186629ca34fcb09141a1a7a353c7e50b12182a351c7e309d610c234fca3f185a291234ec73516562bfa34dc99f09961a660018371025d1a5e065869584b2076a0c1cab70305187609684a10c391a4e451809d023a04c20c9c9db13c62e0c16d83a0831737246e5818b032604ba18ac62f0629011609f804502811a463128c1f0c51011e0ed804703bd191e2a486248c8b34e404545b1895e16c22f6c1d10ab513a62e786a70a8a13a22eecab7040217741144327970601bc19384bf17de0ca22b7c4b10651154e25084da8903275c4f08b92885f2e0c2f6842e88ff16e4201436f86de19143238eef1dfa3ba423f444d86de154a1c4c6450901070e32386450385072e1b781ca84d7191413541cd839a11320c3c56f030d06ee2b781ba82bf07340af83891c7507062b781c082cb15bc0b24169839a05a20b3c1cd02cd0e5e0e6815f072d0e1e0e6815f070d045e0af81cd022d1a3e0af81cd071238d20d9c1cd02be06ca0d3c1cd02be069a045c1cd02be022a0dfc1cd02be06fc707438f86de0e3a0a4c36f02910e0e1b78382890f191c24344858c8e12120e3c645038d07263228f4503911a363238f708d17191c7b946898b7e170c096467793c2104a075c0eb084d008e09f802302890e961d28b808ceb2e0c096865f10720b8a18ec0810a7a0c72335c1310996214453a4669957209e22b9c8570ae510b62178c490859197e48789110259197659585c19612170232dc549156e234232cce19043a386a193cb8300de12fc19341b1875606c232bcb2b0d0a1e12124cb830756092232acd4b0c6e3522329cd110b7a344a152cb831e0a09cc15246518996283413e464f97021cd45c082bd100e30e43e8464d941a132c521464b908604c2324c4211802107a038c06f00e20b8a034c069040e078a2d6c4bf0b590e7650082d907420254251415d900e1ccc0ae42c990ea21e40964233824a0b220e2c233073906161e082db06a1002e0e681c5001616a46da400b830a002a323cf6b14263db20e6cd6901b635aa0afc15f0a6a))) (q (q (ReplayFast.packedGroup 6 0x137453b484d96121aea347c58b0d1d1ec63d8844490972aac45148498b0a26044a9473b821a1cea421c679063e1bc407b871a907b12c416f82468e931d240ed47c18cc21f0409848398b3e0d6241bc12d09ba199c51e483589f204b42a3880502d90c4638f85510ecd0c1e183831106ad20ce342811086832cac2f388070fba178a0cecb29068106560ca819c8bcf179c0ba483197021c7c40284028f8f15fc17147878f8e04c207cc787184603e240ac0f714751c16381870517251fe634387ee8d4f276c29486a68f7b1f9423f47b781160e323b1ced90ea73bb43dd445b8a92204422d418d86ee0db40c641b59d7206d235dca0d0ea5087e6f88df907261aea0dac1b5077e1ef20c3cdf1070e0f343d48186842b386470d821f042916de40a8dc889f73e445428f9280bb01d402e87f88327273c0c9445d90f216dc27d416588ba0592121c76302c90656121819488ef1edc23b482f8f6e3c3a3ddc7b71e19059e0b387ba8ecb38fc3b247b99baa1ee2365c6cb170510de507843684af095c5c14409955610223cec1a30f39168635685a090372aac42282448ebb1d745c24569810615a22a9c0610aa511461eb810708ae11423d9c81b17010cf6508833c8e4715f4391474d8f662e0a274c9d50e990b7643c84e8855b0b7415645178756145a416c0b903dd14f629e8624902f06bc03181da8f9f09a421482628d1f09a426585850439061e34781868ddf01b4048458b8fda1f84131418f81021f3a0afc15f031d0306060842c8af312bc2c5444d9f0a3ddc169844c881f205c2074369856a0e4a0e5c5430ddd05261c181cb0291050e0a28ba502850b0e07c816e80870b0c2bc859f03de1efc021885d06320d442168a0113320da446a481b8b72201c40d482b87a2388a414c811049d06360c6812e904f165c161482589b2159c0984089983e02221b7c3bf06dd023e04f808f0de11e560f787948e432a044288a7882eb021c04080850cd505060ba8140869f158c4f5834e867b1c8419e45a59dc23b8c3aa85a48cb7215c32d409b8136182a411c85d04d5208676a87bc903f17541ff46bb8d760acc711437586da0dd45c8481d9c7a1d9240dc71f0fca10ca14ec5e3062a0a723b9cdd30f7105fe0bf87729033129424f48158546372a3decee90f79204e53f8a7d1016152431280b9101f05f4265403b835a06bc0954035806a00ec35a480985e6173207ac9db01e9077e39987da83bb07745dd81de9007032c0a347d990161b9a3e9c2b507291e9e2c887d283d3079c0f483508d972c243ec4485812612121b7cf151c22168c71e87650dc6383471184731db238e4776818f0f6e3b0423b8ed506dd1aee6fd8e050d9638343d3432586b60d5c15383248aab38e40c743979a4e34e432a8396890b169c242444d89161aec2aa844c8dbf21741a840f583de03d22ccc52f1139095e4228b09018d050612b8140867b1a0c36f414f8e3204b42a2814e83ef0cf40fb44938b320b0a225c44b09251fee42b87be8213043c084828c8ff308d4126422f8d0e08ba068c0d1084d1fd63ee87f48fef19fc20e45e7986a179a1a2c131099603bc1a247f58bce178a04dc09b0c1d1fce50085e28fe3097420147b38b121eca34cc15708850f564ff89eb04c509960548698829305241ea82648fdf06b43e4440f93fa103a2f3c081010a1f322f1c5e30bcd1fa604085e68d33029c09f45079e4a3c9c2838699059d1f7603d80830f991f6e2bf824c8fb32114171464d80f6020c337864c8faf210c3cc4437907a215c21b47078e0e1b0a3eac7070e1e04c239dc0cb0e75148640585208fa7021404183150c5630542f147d19c32086470d469f8d3e1db408987cf862a0c7429e8c210c551f362658a7904fa214433e81308f93032c21347c7811e027c379454f8cfa09f207ac54f0a5e0782072c0f501c91f160bf83988ceb276c33a46db8db6184429a813e8f5f1ebc09847c38a920cd23e0c10f14e91efe46b8c1511b51e86297813089f7151427d47238e4609322d2c8ed0261099612182650b490f1e1e382648f3f0bcc2e8474984ba10c236ec28f004e04aa329c79f0ca61b720b1c7490f42058a1b7c7490f420dba226c7a10899124e3a4849282bf194c3cf815e88ef1d2423b426d8e9209b21cbc6530f3e0e5a1c3c6530f3e0e1a08bc653022d1a3e329879f0d1d06ce329879f0365022e329808a856b1e7c15a41bf8f3e194c0df400b8f3e002c6f68e0284871e8412142658f4209923dec7491df51eee3cf8dea8f731e7c6f447b78e923bf23d9c9db0a3d1ebe42884e1182a235a3d6c807062a1eae14e86268683216c53c41f7868207dc11646158b720c5430a476d8cf62a0c3b645518f1a1542290c5b913f614842f347a9856638123d3ce251be20e523d2c549017213b210ac215172114de29b852687970f2c0c746f796161bda204cb0d08122114522474f95f2318c3a743c993ea191a0d5c3c90355102e204840b0651125e24b8ecc8f433f7459a8fde878b384c1e2461389f2202c3ee421d8c1e303c3094219843a0864097479f9bbe378439bc73717011dc64ed87708f3b1344394478f8a921e3a3cdc6bb1f110cae0ff832a8f332a0452244f5822a13d21e6c3cd030d1e5642888d6823f0d645d8835a8217042c08f86a88f27043c09086a88f1f28041e08ab710a2) (ReplayFast.packedGroup 6 0x135a0c6c683059103065c2800901822e045c2887b0012119c4ed88451572028a060c46715722e044ed84c7103614a42978457155621140604151941a2cac12b87cc8183201c2dc81df0f4e137426587cd159e2912051c8070b721e9c034ca0d16561f7437a87cc80b31c7c40385b90a4a2092021c87510f220da004c0430011011642e859f06a9010e5098ab91702155c38981df09f100fe2cb8620806f068c364402393f61532004c037170a03040048b85018200dc42f82f316122ae45c085d1007e2ae4220843b0372010c41e8022808715240dc8b81008a0bcc50684d10372127c2e8824b10f610dc17984d11612211410781350b02124c02184a307d215a2022c25904ea128c3f780cb0d0e01a40a282a30d7d00fe1d88a0100b2152440582290512217414780a3017e0bcc1d883bb14022e045848845007e0bcc2e883b114021524114885717021344584824b0e32011416485810a2e147c0e289d90a2a04340db8a0d02d6108424f8813081101164228220807f09640d1879d048e09d42558a0d044205ac0a88073007e01120a8c84507a60b8c0e289d9111217544098a4480132e044ed8b09108a20f4063818d13b60bcc2688b09108a2ae43a6842f05c601cc2bf81a30f3a091c2558a0d10d607b423582a9078216e41158aab081229fc26580030a5e054444c844511f209743f687e11726098401f82ff101a00241b6895d064908ae17985b90782134450681a316120b043a08115021a04ac03f880b04761a7c12e87ed0fc20d4435a82ff10ba0ddc34d899504c21aa20f6ca0d0aae13e411581ed0592202c100422b8a8e15043e0812c83db13e42a4880b0402083a0c6cab917d62e044ed8b09108a063441e80c6831b21ec21b883d05e606e443d89db09a22c24422842f05c601cc2bf84f9031a164c09cc5470e8d028e17983b1140213443a185150baa06dc279849f06320d52022c4f5084100fe2298aab0e5e1dac0f1402382720bcc5c084d11612211406383b50a92202c05f8045140227ec1ce82d90fde032c25480a304b200fc01181e3025e07b40284221941a28042f084b9150619ec2a4880b02d629dc378831f163a1c0c4328a46841f1c6427c812d01c214dc0f787ae818300dc17984d1161221145c28ab908ca276c0d1879d107a1cec21780c705c601cc2bf818d06e62e042328549161221144ed82e3018e10bc55c880b0b72030450082290c4a0c7408485eb0262206c27b80e0818316e440584650a9215fc4ed8b09108a2ae4060887510f20b2427c823f09420884379840307fe033c3f6825516961c6c2cf896504660d5a060c80b0a92168406084a110ba258442c886102fd063643d84a300fe0b5c1c58b810a92202c060885d12c20d42060c55309f218f201bc85f170a08d4060823510be2e1426682f3006e1b2427f81ad06e614543a140c185e62ae45c08693086e0304107871281830bcc2e88ab917021a4c21b80c10a920632107c8050d5a13e42c7822a831b201427e88d50d5a07bc36c80e50cad030655c85d10d2609643428a010762110421d80c10a82231426582508183201434284fd0de213e409a84a30196051438387950fa9011658c88450b0e031c28b842d017a03342a4862b0c46175416c4037957211945c082f30d261cd458484cd100a09644228343088210ec27f849f0af612ac25280370e6a2c244028845165a083c17a80c10ab900de01b82f31702201412b83b50a92164405f839d05b21fbc2ea86870c5603241184037808a0ed42a4859503de12e446a87bf073a217406587ef006e05143438760808b10ec2208b810e6a0bcc266880504b211942318ab9051a15242ca81ef09720f3c3df8443008a21740c6835a86870bcc3498735100a0ec450084b90a9202fc0f786e50cf203941a145958cf203941a188428abb27ec2ae40c18b2a2604060878286872b7c3c240bf868602fc2164693900a21ec1d88a010a920dc42cb85cb0c410dc62a4887510dd0d2606386930519083e09a820f0ff2128a129c0e50f0908d655c82350d0a2c245068b2b14ee2e04402869d07021cd45a28b4b0cae09a405d86bd0a5e024c3e587b0831f01ec0c7423593b621145c28ab908ca08d443d84ff1612133439486c904ae0b8c2bf8b81100a15242d084a1108607bc3df88a102121e820c6c371031908d65c2846513b6211455c84cd05e62c2411a8b81100a094c58489db108a04340d684210d92206c12b828d05c614a4438885884a7116c2a485b903be16842f784a10dca280412986dd11be0d24453885a8dbb13342328ab90f7e217436e811510951b9640288d50dca07bc27b8457108521c62bf84a0846b21d443c8235170215243ed886f859213e419a4593826e06b409686c90f8d0bd6402873505ea13e42c94699805a1a6401442b18ba60ac2436c1ef09c214fc0fa486b954629f4522470194221a0c3e6827d0a5e162c38048698fc2183a0e5c80b0395219e50081c882c737e40b1484b9802212c210478d8a82235a07cc6790f1a03e2432caa7045909ae2cf826a8abb07bc2ae85410ae1218e0918620902f165c27c416d900a1ab42a1816c8acb13e42b2441d826a205c27c812d01b61072430c11508411f06265871b09961a043e0485f9702213242dc55309f121665558457148a28f4079869290ab001c5c9484f8996)) (q (ReplayFast.packedGroup 6 0xcba294c7e50c1a183c297858309950c465c08b4f0e56176c18845238e562c2c57b42358dd604aa08ecb2b0469043e087811d11a5135e2b1871f09ad147e12e858b0f01145e083841e8a272c342588afa89fb1c6434844f3955610821a9cb810b720d4a26dc6af1701134e2b6822489931cd45c041f38e4a2cac0f944b7956e1aca0eac73f03a9057e0af85548937036c06b8748890f19c424344938e5604b425086670ac910ce5c087df0ffa10ca17ecb8109f20bf223bc6810ac9072643b81c888e3284c17d8a3d02661562154c3f50551118e6fc8e130b4510ee2de8398837f115c06c84b7020e050a0afc645039a36fc3b98dfb037e20ac0af437587de0fb428a42279556089a18bcb85020e115c11042778d5e09e20abc3ef0945041613a873b094502de05b80bd0859037e4ee83ab0691026603d8a8308761942022c2f3076228045c28107050e211413b804505e60ec45008b850aae21142ea8099012a0bec2638aab147a2914403823b01ae113405c837b0e3901162ad81c513ba0f4c06383171556107c26385130912011451f827d01b6037c06781430bc20b240ab8135020a0bea022ca8309960c7c0f7853f06ee01144694317908a17fc122427788960bcc1d883c3140221145c2810710d60dd41d781c50baa026404a82fb098e09e45558009148a0c5c53f828d085a0de43ff8277089b132c18f853f0c490dd64ca8375133a2152225cb85020e11840f0c453083d03ce51e8a4501e60782222cb8507da0a12220c8e50dd910ee06f8a3e88730204297861486e709d41b9443794260f7c57b43fb80c60fea1b9c3e706e510c63cb849c85473ae4151442f90ae136a0e7c00d039e019c09d43cb8a2a0eac16d839a856b096431f421f965616443c4415f8c8a07346df8773071a0ad410f8df1070e057c3d483ca881b175411d431995520c621fdc0d90d290fa60f8875086df201c39a836e87c3242442643cf93b62aa4422853304890e9e28a839a84e32c3c13841ab89a606aa1cbc62501720c7a061c19f01850dde3148c290c450dce095831301850dc64ed853304890dbe3f5871086db2aa43328a17044d086e3f585b90475085e10d8217025d04060d6810086af3e7c226435589922e4218fca7d14fe203a188c7e30e4e10c20b8c80702e1046e08d81ad01d20342184c3c107450a7639587e305390c1648482f70b990c0e50d8556853b10c4614840c811b023406b865e842b28341fd41919d9a11d42388ee11dc61d5476c88ed0dc60644106ce230ec9063653c8c3514e9058e27c8138805f00bc5c2415b8dc61d8a088c07b0cde0c42051c52f0c62183202dc5c30d4d00e63fe8784805f00bc5c0811108ce002401c8aab108a276c128881b0a5e201c2dc87a709960a7c32f4059900e178a01cc02f001204445c0803880a307bc3b840398606119c55c873515d62b8457789091202244448787dd0bce028c24884890906201c01c83f5087e0fdc5e68ab9076214545008699041a0bec2f0805b02b60b2201cc03913b62cac2c48058807316e414e87f30f4e12cc2cf87cd06120d5c02880030071028e55c8467108a2f3406089db014500e601c812e82b71a0c1d94069874e0eec1cf4043900e0832017cb8515722e0439a8fc9022216a46d1846708de11842368b2b005e0bdc484890118b624444878f371f3e063450683fb16962d140ad8459155610ec4228043076201a20adcb81022200bc18f8ab917020444233818d141a0fec5a28b4b165611bc3ee82d31eee00bc62d8f9f12023c544848f37121e244417b8ecd1f0a11b42308bcd0e6a3f242d48da302d2059c0058259060a0efc422850710d638bc0ad843f076228041dd8d39100e022c10683910f9a17843b9853f059237fc14f8eb914fe05f434885d50f9607142ad833d075a3c0c6f8821502c5056e5e680c102b50c7e2338a0d15720fec5a28b4b122201a2021ceb90fba0b4c7bb8f851c0a05a40b3800b14020eec69c8215100e022c22a820d072217843b980431bfe37c47088df90b4638bc0b2831e82b709640ad84f90886051401880db0fee053a0c6cab9170204442338a0d07f62d145a5802f08ae2f34488835500d3276c4228a0d1656201c2dc87a70fea0634034435581b209640a2815a805f2cac5c087350b81006600c8017003600ba1a6ceed08ed0d0e6938d39072e19540c3c3cd07a2061a1a0c52f10350c962fb825e863f3b347028eb906dd0c66422889a85eb283414742e387be148a076c77d01da1e12151cecd077e112a147cb2b0d0a08f432b809301db02ec07642898aee095632c85b68223044455e8b811222243c12a84f90a920cd42d0865e84ab24441b8425193b614a412242338466044a11ac73515ed08ce41f842e846309641a6422b8d120d4a088c00917021cd432e40ed94ee0444076813084430b2c1f08420841f152436841ed8322000c3e8419780061c3c0cb41e5969e0ac20a8c1ef0f1903e6402871f01f1030643d842080132e1442f8009018205420efc849099505460a88ab908ce284c5c08b090b72201c3d381df13b62114595869d068201a45a28b4b031b27ac38082c882a32e0421c843f07ee0fd423381071572145434c82fb03ca04d40d7805b04ea145434c81e50736277428a869903ca0ec42cf8743100e054411288e5031a126a0dcc71f0eb2) (q (ReplayFast.packedGroup 6 0xc0e35583348573238c4708303057212722a5c1ef0b32171229ec8411502101a1aec44111ca14bc1ae405389460ec2027c04f00a60d6a299cdbf0ee500fe38c803f0259145e02f806500ee1cfc2ac425f94260fac35440bb8176032412f41e590ee0792288ce111c4d142e76683bf1041141617b82df0e9d13be17d883c85d30b6c174449b80f2126a273c7ed168a19da264c4cb14f5126e03d87e888730c5421c448f858a0e8a094c1290c720c7a243c4cd0d8d11de06d86b718c62902238c4cb063e14f2229ca8108a511b62ae862f0871114e54185e2833714fc0cd410b90a61e4c085800488731f941da441f941a1c8220ecb8508ca0b1413c40e781ce139a209c63513d2189a203ca45185e2902200c6710d990f4e200840703b5009601283e6876b160c10e43b39572108a1d7c4ad03d50e8e1e08192842f2ae42bb40e181c21e1a107c80b0ba6083a109c12d059204e2108c2170426085c10881c884270724109812e86ef12b4282435d98962272188c91d123e2e04275831086b31de413e4355940227d41cf417193f605c21a3c2df03fe0d720f5c4cd03d504663c280bb0ef903de07b889902320d1a195ca0d0ded0c6626c856702de1eba182cb190f22265c54c814a85af29145558516858327d443b85ba85432aac55c842285372aac1604291808e0caa133c2df15e90806554848683ab312c45041c988c211b45c8419b91ca07d20cbc12308462ae4537417f85ee0b6c32e8b8282e72e14162829082d707bc265867d14f5058603e86ee82b300bc21140918c6e02420a9c1ef0b9204c209dc9db162a2a9c3f6841282472e1423383eb0845047e26a817e81fb152455b820081ab047c1ac859f100e0892025cab3009503364fa81c8815f01dc03280db0e890276019822280c715f410e404b93fe05aa024c5331145011612c85ac808713041aa402d81aa05cc0a1402994260fdc24883f5091e1454057809d005221ec251813505f204b45c0823f00922b740318158805302bc0218877015e010c1fb83f50a2a2c24248848f0e860e9c1e98073005204d41648b810e722cac0ac4029815e0fdc1fa85150e860f7c4228b09091e0e9c1da80c707322804509812b008a174402584f5005a00a42a580ad148a28fc5558154808b123c2e88044815b293c5248228809721140254045815e0fdc1fa85150e860f7c4228b09091e0e9c1da80c70096284c1ef8b09108a02bc1fb83f50a2a1d0c24783a705b204ac1cc8a0107a60eb404e8b8109ea08fc0148aff0a962d2c5a280231022033405687b50f9601142ee40cd902618845228a3f01562aac0a9812c80972aa40258244813b033409982fb07ee0fd428a84830922123c1ef8a131656132404e40cd8266018c17d40af87ee0fd428a83df090612442478a1315e22b84057813305f6018c04e40af95e20fd432f8b8102c213d406683f707ea14540b084a3121202bc0e240cd819a243c48883df108a2c24241849114262aac113847101b61a52066c259032d02f606680bd06ed02764228b0910d6151416b813b0b3e21e44228b81100e173c3c1850b0c56062c4ff812301fa032404e8aa70ac62e4c3d181dc832f284c241805f00ee0754340824b02a6107417d4161891e12441fb83f50a2a197c5c08ae115e2018c0acc13b0d06201c1d9404996121a72021c48f09220fdc1fa851500862e040ac83b507561b2c039813b0b3e01fc1c0404387ee0fd428a848f00920fdc1fa812b026614541ef88451612120c248848f142624444848af10cbe0c144878ae1038a01a413383b5075a28041e184f500522e042a581f5032e225451e8471013a054c0b084530e5e010a0cbc81b02a60752024c19707ee0fd409583b50a2a21140cd83ab076a0f7c4228b09018e012c1fb83f5025604cc28a84f500520eac1da83df108a2c240638a13075e21645c080310d9601cc1fa84830922012412585810aae04b20cdc3191136228455584f5005a00a424883f507be0ed41d586cb00e6211458480c71426120c024856903dd065e5c081598736174c1d1404b955214c4277404983ba0554221804b00921c6c0ac841f0996002402b819705360a840cd43a387360e8c5a78866876f04b42a1851085ab280416a822881e72e0c4ee83b6813b0274079443180be11da06ec0dd093508ce5c189db046510be2b585de87d3068c2d8403787d600da0d9c05f07d1057e0d9815e856301ec21c415180f60542088c087022108ae1158b8083430684158422788ae089a181c1270861073e0d781ce85f3283c217429d853a2e0210dc21b1701046e1f9811a82731ab409c42c78f7a2e02110c221170903ae1f981b701d5075635581d485530be415440c387c6030a020c2c700810b6648783028317278c16c40178036005c0c5401d803e00740c5458f8c6621a22c3c60f04ba1b6a2bfcb8306c20cc402783588af72d3c2d0857a85d307fc08f42b180fe0ba20b1ca0d10f6058c48e842e82c72e045a782b1123e058c17e42b1970221ec5a789cf0561058e43d8163047d14e639685390afa186c10e457b844616ea2bbcb8504f22f2420d456d8cc21c6a2aeca0d161614622adc87b09e5156633986610ac9154e251874283130f7c0c444cf91ca10aa07fc20502e603fa01bc4cf006d15363958b0b15f5151e30481308a67303c44f432f908e) (ReplayFast.packedGroup 6 0x163e1ea83968ae71c142b9458383ea235c500882289af201c01f42eb89ae218c315426785d6099a124c911104d08065c183ab00de0924100432f836202540294201970601bc197820085ab2e1423383d705a914f6595854c84f709e43bd827b142614f22adc4a10b05065e4e68196853b2d3c14e43f98ad207bc28c8ab70ab61eba184c2c505f20fe4184456f8fbe1ff43c5843c82472aac091456d8bb2189a2b5cb85020e1d72137c3c104dd159e595831884df0b14137452986d20aca21cca2314560122042c08508710626162818885f30b1417c42719706240413843e39d820f8a1f4ca7d090214a21f1c1c107d10e9e5c283a707c6131a2b1cb8507be175a2a6ca0d0a99155603d8083010e164a111c9cf0446079228fc12b09ea0ad228bc80b0c8d10be506842f04290bc6178802f15fd0ace15982a48a2337c41d644dd80de15ba138c27117050dde3f2806285f32e14237857680bf019402f84dd05f100b65c18457005a0dda0b5c45702d510065a7840088a3128c228446188c22e0a0b5c1150c9104e609c810302d6239442b87bf156d05ae288813902062cac50d885702d62ada288cb810b22021404185b90f5905ae0b587be89c70464328424196560902260c07303b912f659584b6896b19541ca44b393b61b2a149c2931701129e04a85ec87e30dbc1f88da287d31d4c1f48497892e3b52252cb8312221f1a1b5c6ab06d5121e5c284a3050d11a6315852b10710dbe1b787730f721d2c1c643ad86d20a941d6842185661082230c3ab096910c64f389c7138910be584802f0d390a4e3f5829283971ab40e5442985be133401d856c827b152409e44219c0a1f4a20bc4f3082e1dea200cb810ba60af2075c0cb01d50ffe33a8b828117022c3b987b90e961eda1fcc09505f50fa677787ba87cb3bbc41743d99dda20ba0e0c1c11db50ede3718468875f38943b243ad9c4a15520b3c1671bf90ea60b38dfe8017059c00543938ca60e4a1cac65307290e463298dfa86df19141c841cd8c8a0732045c08b07210a461488b82815f017c05743418e320eda17cc07708610b8e50e85ac85ab16545c241e183c22e12140c10d090d09fe1718b84844b159c5c241b385be0eba0cbcb170d7105fe179817e82f70f641f441798e7206ca0a8c07902a1051648884bc8283285c28b41298b2e1ccc2534127824e04a2073c19f01cd04f655c82d4827321d417c40f190f204e206ec6a10b5e100206bca0d0239033e50681f28133246c2cd40939c0a0f4428840698e3e019435286630365010e0bd8145028e14d440d402f805e197c5c0804280af026409840438d5a1172017c2f7120224245758af115de2b841b78b8100ae00bc403868302321e145c2805f0b72316c07e81070086048c14084b300d22e1408380d907be03044ed81ef108a10ba034c0dd0ca2124427f80928087089c555845701e21f5c4ed8341026100be4038683044a167c5c2813700be16e407e802f044e035c1ff402f970a00a4083836d0232048c210842301820ecc0cb80ed0502128c230802f10da178442e88e5012a211c0c5835506a201a434583ad0282010a02bc13717020dbc577890918b6244448782f7019e015c07e40cf970a2e04025880709a216e45778aeb18b60bdc0d1879d075204ec06e813d0ad61e9c06740dd95d62e044888aef00be1a0c07e813b108a2e14083804b0b720dbc62d812302f209fc06784cb0906030422040cf9702012c2dc8ae115de2bac62d80dd0102074c067865081bb0ea40f7813b13b60c541fc81310a4a028c03989290fc2037438d83d50f9d05e6422886b13b61614271864b0b1e14d41f2851f13d610a209ec9db1556102440d87d704d2158c29788e113d604f40984057970a1e74083804b04ea2114251802900a621ac21084f3048e0eec1e1845908121dac2528a7f02f2015c003837881fb1aac40580fc8113022418c436f97022bac488890f09d60dba1c3c4c11031061e1c38186885323843218428839f004c0e745ad8d02060a1fdc06f096206b434b4015802a003401d83fa86db0bcc2e8417980520bcc3ce824706da12940bc81070e62206c0a145a781b6041c0bd86c508ae050a2d1c5a3170507560f781d50a95168e1b086a2803f2adc41a401b803e006a2d0c2d9025914e629c812c8a1b2e0427c82c6883707bc15c850c8127131c20d84f71572024a131c12904c516662e98b4f0199165622b810707b9164e5858a0d0aba04c4625856886cb1c7c40384d882c3081c1b281608b0714b41a44581826a128a25bc685096d15b6258856b87d6127a28ec4810c110666408867f033113862d3851d026112f639e87da86db0b741b6812c8883276c220443590f60b140f781f5156e15042704039857200e411643a9950615b212dc4bd04b60ea421a4567820e1d6a299cb0910d5121e1fb87c8855b0b2c156445f8c0218421a3cf25132a3c9a153c2df090d006e00d82a7068d078622f81e087e336d41f8853280af0bb45c8842300ae050a04bc0790a5e03dc44c80970de111b6304846c8ac71a3c2c580a2825f013c09744c38fc21fb45c943f393b6211427180a30a5a04c2177cb8305de130a080c3f3020111ce1d583a688d311a423984971db1156655b87128aaf28044fa82f300a50e36322838c893b16744fd862c866b1f942c48b190221))))) (q (q (q (ReplayFast.packedGroup 6 0x34e432a8117170220142dc85490bde2e0c13980231e2a3c140e68df102ce07dc231800b1d72059476683bf08ea09b423c8f9f1e6e37e47068e2f0576207410f8da3012600b41ca85611e12071c78c81bb0d1a05e40e1849505460d0c12a83cc82f33dec0b582d302de05e2120ca0d156e204459587f48473128427842018402087c294864101d508d642b8151099107c642b81f1156e090210fc2b30403381470682a505120eb20fbc1cd07e107ce50089f5036102260cd808910d906fe400843c837329fc53e81b9089905f60be8130837316442b641779f2e05da0cbc389038e122c3cd817982c63e5c0ca81778706056a0b7c6ff091905ae37f8f8a82d33c7423e400b8016113a0b1cfc9071d056e7e483c682af15c42c140dd8fc60372020c0411701004e00984a6829b0be45c2414b88d606aa094c16b1709049e2598b82823b19245c240eb81420e4a066c45904b503060d6828080cb01940bc40b589b61422050c36f072100b675c802c8117006440389fb0a9208e2035c2e3042501a65558422803301a45c182db011602d45c28b4f003201ac05083ef07da041423940a1970a006405a806b020a0a12045c0b500d22e0c1d582db170a041c00c808b0a9202845c280b5003201ac082828481430fac1ba854d06aa29ac533822880d31f94034824b05b21c62034cb85016a01ac00c8467108a01a45068b0b1016092c11d86ad0cbe028401483ef0a46294416c82d70b0213e2050c46704961ab432f8107141a0f74555840705b2294427c8523026a03aa034c2d5003316e40508b8305b6283400c80b504020d9c002806b155219c458582dd00962e1403480a1170601ac05a801905b628341d5806f170a102c066829d169e0c440b184f707be1bda034c71b0c9a29f453f80690e562d3c0a6831110ee10c2034c06901822e0a034c06901ae1eb4059861c800b214446f8004819b2e0c1d582db04ea030c19384a3052a11ca050c019155221141b84019816a2e1400c87b301422e0c16d83ab0ba2092c08e85d5019904763d980b501422e0c16d83ab168a2d2c2a4880b141a2cac342827d072e163c1aa87df024e15bc36a840c819b1c641aa87170cb5030613a883d07ea0fdc28a8552814302845068845161615a455b82d9141a1cac3f2858913b6143416382b106961b8433540a1970a01ac05a8317014102f62a8821e8143041c15a8372808313e41d240198e562d3c2e983db02ae006402589f510ee01040cd8b0b0a9207d447088df11c608b40fb80a10b26098405e814a80832c2c3958a0d169e03045c1826700820cac48f891d05f9010605a83ab00820c245c240198e562d3c5c280b501820064195891f123a0bf200ccb8308ae041c16f84ad0b460eac00c8177174a110a060c5d3169e0332049ceb91d9a0efc0ad408b85b610741e082c506ea18ea035c06b0e5602d45c2808b1616283440383650b6a024c0bf81ef0ba20a0c55b865706d61d5c164871b14aa1efa049c72b100e16d41b28b85141a2c2c03584670d7607cc1f58577135e10d2045c2d500d701ac0348365100e024c02582dd018202d45c2806b01162e0c3f1840105b60eac39588070b6a2cac0b78457062e0e9c43d8aa90b72100c360889f108e1182060cb0b141a19c4554853d0e36157430e8b4514fa14fc2e5859705d5024e5c2806b0fc61cac40380b50b72193c2018b4f15d60db409c84eb0b2e06e4094408b80d2092416e85a080d70f447028da302d2002c22a83650e56201c2da85a5016a38bc5c28f151d72090c0608b831e0a09cc08e8f3705b634e42e8808b1d9a0ea423a809304da207423c87750ea63c7479781c7037601ac0cb806b023a03045c1872b100e02d45c282db0ba22834585804b075616e42a481bf168a13744238283156e195c1b5886b05920d3a0dfca0d1616012c3958807057a10cc3f3858f0ebe1c6a0cbcfc906ad01ae0608b83016a2e1416d83ab00d6118414b81be823b2d3c3d940c1970a1cac40385b5165602d4124859904f62e1408382490e56201c05a856b05b204743958807170a02d4083856b1656115c0178029156e108c06083190012211c220411d885e13e408e8ae50fca100c2e785490d0a2adc11a8564823b0b6422b8249161e201c595872b086e047455b80c1143a07c40cb831884f72834217884502fe2d2c5a285330ba20b640b784f9067a04b416487190a8a14dc0fa823b104a27ac3ef8305172508d62d386fa832f1c6429b402d9d82142a00cc107003200b20abcb47032d044619b8234816b02d45c18b0f13b6044442284a4822302d45c18b0f0b121cac02d83ff00ee143205ac49709322c2c5c285b908da0ddc31880830afa1f94403805d02222b9418a82d5108204d4083846702ae0b141d1877b09be230c45e80b482af09ec0ab83f881d7041c0758486893316e43f282bc88db2e1408385b9092e119c40382d5010612643bd846d1402126c2ae446d970a041c24b849908ce1dec16a82db0b721ddc2364499892e0b545c282c510f61cac28680831616285441d88570ad207bc3df8ab6892f2cac2a487e50b72020c403823b156e1b5450687cd0a5e18c426740858d0a1942041c5b9010602121eccf1507b110c621883db17250f6624c83d91e390f9678a847d08f23c741398f0307c50f661ec849707c915ce19183470ae5) (ReplayFast.packedGroup 6 0x2adc56e85b90272107c109857d062a0872033c009012e2e1401b806681472e040278b85058a16e424780090fca1a140b98add1062136c041860900a9025e0518b8100121c7c0278805012e1a1455b8b4b15ce2b745a28657046629dc3c8878b07d1025e04b8b8507d60a9a051c5b91701025e004806681231cac40285b480ff2e0c4ed827080e7237c0f78315076901a629782b480cf2e0c2c4812680cb1a1440880bc80ab157435e8ab90ef5013e00487b2806b034c07f400980122e140b9806d020e0404243813507d60a14233806905aa21ec01a8b8507d60a9a01acb83108a276c1288b090069011e0778814806b2e0c422802f0ab50026004804717022e14403806d020e070c4ed88450b722834584813b0272012c0a28b2b0e6a13e422e87f1025a1a0c14f8065150229f453f820714460fcc12287e1098614bc11683d509d2194200dc9db0b720d1c19183bd0ae6130c2fb81bf01460afc1674009970a0b140238845170216e45068b090036049c0398009020e0534237818909060b5c3bd8a810ed60a3c1f940098036049c0398047005e276c4228b09094a031c7818b85058a19547cf8b811d72349c0e68df10502059c6da81f708c6059403f8f1505e60f040048b81008e276c01781e480133cdc71783cf103a368c1db838d04da02443ce84d11eee002424181dd1a7200d410282c10b6e3b041f18187038206d41ec8f09038e3c64033850702820922004c4d1079e0e840178577048e0024255804f053206f41dc80f300aa0b441ad4091941a2cac02f407f901600bc4ed884516120a3409d8a0d0b722e14594810b12fe01fc1ef8533031e044c0ef876d04be2ad44af8959064901fe01789db108a2c24146897f12f62ca450685b90aee085c17581d7052e028c29984c31696103a00dc047161228345c282c5108a2e042dc84b105ce006c5c0804713b600bc0f2401b8036041c23781890ef61e643b583f304ba076c19083c10741006e5c282c505ce069406684b1005e28344ed801b10162e141628b09005e28344ed88450b722ca4424810b00fe0f7c0c781df02621c6c522876d0cf603bc555809680ff20f4048401b87820e841e783210636077415480090aee122400d83070412080c03f81e709ea052c0f08b90812f02d40c040918e6a146a033c2d31f0a1e6c7cb847b0d1a0e240b78148808f025c79b8f05008e2e140338b811c5e349c0e68df102ce0a8c231881d012637e41df8ecd05023ae4121847504da0f7c7bb8b830caa3e7c1698f8501220aec78a8da304e605a40d385611a720e2410081c7091600b405d4097970200ca023cb85170216e45c180670912123c1e082e709622cac04b80470d0a0acc32840bb83520b8a04bcb810e6a2cac5c18067012e201c2dc859d0826284c25886850216063c2af820b03ba01cc13e8a8309960c5405d821d13fa162a04bcb81012e019c5c18489165616e41c08549096e2adc120859f116e087a076ca830a9d017e15988070b721a1407884b7156e057413e8857109e1fd410986d911ca22dc21c805e812f2e142478b8300ce284c5c084890035011e00180a30a4a097403981dd008e0a4401a812e80371cd459583c1100e12c42dc851b0702195c2cf8591030a006c35884cb0006149410c84c080cf2e0c41e8b8317021cd440386c9166a2e1406682e7096216e404b887b058a01b402581070f4e03b44f189e1181e0a24343867d018207bc251806705de0774196884706ce0d7c1b08049000a01a409880030421025e5c08807170628343648b3505ce16e45c285771572025c036804b083e1f7408387f309e61ddc3d387f50f9a152c4f580a3116e162c53c4289941a09f4271878503720f5407d82b481db28341ae84e30f9a19f415085c4812f15dc55c8735100e28345c2814d091e0a24141868509b613e453b80ed09e620ec04b4127970600bc09342f5900a1a1455b80ec8583368c0508df1040105260a48f7905810bae55c876c85c71e6c7bc8f9702920b067c282d30b550ace2dc82b2856b18c415242b3900e1e9a158c91f05810a9629f84ce85470dbc15d8da2852f028c292825d052d0a762928130852f01cc2bc428f84ba076a106cdf106d20832144c735100a0a3a140c167001509ee4ed85850c5e161a133c3d708ca0b142bb41998e720662106c20d08420eba035c0f103e201aa130cab705e909560f8825482772d1409d406d970201b40a2813904ab03f400f417b82f60c045c2873b08ae1c54251811c84930b6410942338d0a088e134827c83af075c1194177832a05ac0bb421f914e055a103c45701b2289409f85350489070e4228aa906e101b60368b84833b349c25a417993ea21dc2bd403381e22d3c111873f006501b65c0806d01e203f411141178282184c2f981d480db2e040368a0d156e12f42f38b2b10ae1f742dc87ad0a92205c3364091956e28343b6819d15021482036cb83170201b401b825480db2e044028b8304e6008c78a8f051a4e07346f8816703ee118c0058eb902ca3b341df847504da11e47cf82db1e6e37e46da8d390a9219542dc85ef022e087c7028e2f057620741008da3012600b42b08f09038e3c640dd868d02f2070c24a82a3030e005c00e85b703fe081c036807d01220924223425b9eee065a12ac139050613e42ac42499402191a10fcdb51a4e)) (q (ReplayFast.packedGroup 6 0x2e043f280090e6e020c23f80730f7e1ebc42b863100c613e2016c01d17022e1422b80090e6e0f5c016887b09ee0b1a016cb810b7200b2012c02b05b62adc0048033004a00e40158b810b7200b201cc1f903f61b7c25e4033803a2e041258a0d019e1f94004873710ea0b242dc822b0afa2d2c3b7821d04d2101c44588890c1500b626a801d1702002c55b87e50106202c2a480730f5e055c318859f0f5500ae00e800b170203c41c0880500121cdc3428b2b02322cac3428ab71616283412580d70166124c1648234804b2e0400e80830bc1008622b8411027d002e5c2801d17021f9400580090e6e020c2dc847f09b6123c13f860909220a6c2ae400b801601ac00e400b9702002c02a801c80170f042328b81003a0b1400485b900ca064c015800b0aee1be401080830c121dec2ae401d803a2e040048737169e171c43b89cf101607942a489f502f20ac41e480b9123a045a00ec02d108a276c5c08025170a002439b80cf141a00cc0368107085e2cac3428805169609f41118a7f003a068c27f849105ea046401c84f30a5e150407b842a803b1cdc0e18b850cba244400e4033804a28345c08b2b097a1a14402827d118e16e4229402d970216e422d8b8305b600940048a0d165612f4120805f10ba28040fd8032804b2e14004802508b6010c1698b81077e349c0e68df105023ae471782431d9a11d40b3806d0546118c40e8775069a37e479b8f150576368c16a85a9034e3ddc2888ec1005a0f941ec8389038e03340d481450039009627f80248087116c5c080090e6e0f041578465058a202c2bb841902fe1a1426984d5006707e41a8402785721fea012cb8507d605cc142806c8037028c5794009970a00245c08032802f13dc11d400b88ca0f5c2bb400980122e0400b8b831612276c42284a50576006c005806d003b15242dc80f1100a041c4ed87350cba1a1416c865f09f202bc3f880430175006e5c18b0913b62114252858900b60dac1ff400b802e3c0c75c8d27039a0aec6d1836f0752002c6f8846302ca0f040048b8117062c244ed8845094a0b1439a802702fe0e64717881d076e09b421d88050cba243c27c87f1042a2d2c3428b2b141a0b4c7c280cf018e3c5479b8d39034e195416083e307ca007400d845701b2019c08a807d004a0f4a03ec21702da29dc517856480cf1a14145827b0909006e7cf8f7710d6006c0cb401d858a041c112801d10d6006e00d8560804f2e0440285b9058a0f042a485ef002e0abc23280c704ce15dc50983ed07de019c3bd811509ea023c20c802680cf2e0c4228b0913b628f4522852d03de2264024852f0262048404c833f011a17f411d40179702201c2dc80171656283406782b300961a142a48085046609f404d858e80ab1a140418b2b0fca16e450682c5091e20c430486af009e0a2c02a401d9f3e3cdc3ae825a802f2e042dc806706d603c400b89db066a051432f801d012d005e06a8b81100e019c1b5808904e6031c78a80d51e0a349c0e682bb1b460dbc1d48d390caa02841e28b8100ce002400c85591c5e207404985611d9a3ae40058165077e11d413684791e6e071c0dd86af05b6020c27d8f9f1b6a1cec00b815f005a06a40b78163032a056c1c18f9702d63de47bb83d708ae0ab405e811d084600340d084250716047a00ec12d059208e200bc5b9002e00742db81ff00fa058422386371402145a06acb8100ce16e40418b0b0e6a0b14232848f04ce15dc163860914261abc3bd851880cf2e040048067056605144ed85b90e6a0b6432e8213125624d40a080050539019e15d8da31a4e34e432a8df101d63ae40e6836f0752002c05083c502ca069c1398009018e3c5479b8f0501c62e042dc88070a920aec6d18d27034e37c469c8009018e3c140e6836f0752195405083c51c5e20741608eb9001605941db826d00ce38140ce83e31d821cd406780d5141a2cac34282830cae012c55b80fd0de2007c07d88570b1e29ea071c06d032213ec2d482d504da08347bb847901260e242b081c7019a06a401685111c5d035616d83c1055e13ec1398f150ac211e479b81c7037638bc0668685035203540da836106ce0f3400281ec819f2c1455384e6819b05bc7cf82d502c63ddc7bc8176813714bc38482a480cf0abc23284d507820b1416d826f0dfa0e84013830f061a0c2c0ee809b040607a427a81ab00cd00d60718034818f2e042dc853a817b128c1eb812908ae036425f85770256074425d841506f9028e6318af881370b94155409997062c241bf408f87821f12044cab705060b2439286570f221e2c2da84d903de2cac11e85490ace02242978631085627fc30f870d0a3901fe5c1865f0e99013e3428b2b1066013c262406b9616033a033cb8505b6185c162836306be0bb408e406587820b14137839905ee1d32027c72500c90026035806700122e04027807f01f22b9c0bd867b030501fe00c8b4b15ce2b745c2879d011d01ae004855500cf00245c0804f170a019c051809b013201ac033804f170a00245c087e50146026c0d9807e813716e45c0407f970601fc2c489db013502ee3428ab70df5028e00c8b4b15ce2b743ce808f8e3e201404782f3095e07aa047c2f50b720e143428ab70a5e15043c8878b04fa023c37881250902117a04bc0830a8d019e0048b810fca013c05180670496) (ReplayFast.packedGroup 6 0x30543d583b10b22165c43d84cb025a13e4293403b803e2e0c422800900520bcc4f18a0d16120004595803b073a06b401e868701d209f201dc01f1706002401481391702001c2178b45141a2c242dc802f100e1cd40008b2b007e00dc43d819b00761514096815d0b2e101433e893902a5005600a8082807b109c068877e806f211440382870cd213cc076818d10da22e401b401f801201d400f403b900e1cd4595804b083607d200fc00100de12c400f82e707560cb41b3800f007a025417d803b17022cac022803d012a000402783fb094501161d88a01141a001402280ed08ce15da022c8070bc500fe2c884e50f0500f6173800f00de12c400f83ab065a1d0c1cf84ff06720cec24f804705f500ee2dc8b80803f2c245c08001009e007c1f08009008a0b7c007806f07560f7c25881af035a13fc01d805309760a5419b8332803f000400f81ad035e124416f84b11702201c2dc842f07c228345a58b4500120eac27f806f001e014c2638a01155606e4522884702220cca00fc01f04b2002200fc2df0002013c2588b810b720f84506800900de076c06d871b005a0fec500832e802b013c08d801508a1000655b806110f62e04004807500022e0c3cf8b09005e001c4028735165600fc1798549003e2804036803d03de1efc42e838500e20e0201ec54917062c244028735165601ac2ea803c80e3167c2cb876906a2072c266825480db19e4129401f8a921b5c05f801e80c32e04004807500022e0c014879f161200bc00388050e6a2cac2bb8ab905e60ec4500813d0a9202fc1818061100a2e0c5848549017e15dc55c884513c61124084800d142a21d442c84f709d901861cd85d50c42165c16486d7003f01b40f7400d8a920c0c40284d709fa1ab4070400180ea00245c082e7001e000403a800905ce003c165801f0852003200fc00717020b2c00f807500120b9c00780071702201439a813509f210a4130401f894604dc00f40018e86002c1d885d505f628042bb879f157201d400482e7001e2e0440285490c42165c0388549000e201439a8b2b00ee0184006887500020b0c2d9407189f21e943e182c8803f0a0c00f403d8b221eac06486ce806f21ec164859700fd00b6025842f100e2d140dc401180960f544094007811200440428b09005e28345c085b9108a01c40db810d000e21ec179804b09a2127c073880b0a9200dc55b8aab08ae089c204852d06921f5c29980db14fe27641bc8427005a1a1c3d586f1016e1c241a240379702001c162808900e2039c01b8139021a0214004802f0b720ecc01e808900e2039c2a48b81101608bc060403d818215244058a0d0d0e00f40ba87d903961bc40a184f9047e0dec3ea40718116001e0038add15c6002403a82f3076228043cf8085108a02245848a0d170216e440585490a0202b427985631489001e004807505e60ec45008037011200440428b09005e28345c085b90aee001c4058549017e01c45c0880b001201d417983b114021e7c0258139010a21140448b09141a16e426d86ad09e6158c11f8a4505e22d14238407195721e3c2704007801201d417983b107860eec5c0804b010a21140448b09005e283408384c70ac611640d18247070e14cc0278259020e15dc22584c709e6072439784090ed6001c53f81e306f201c2045c00904ea128a044c08500520022008c07500120b9c0078010808f02540e74011801209d4277400f801e0044023408580122e0c173807504ea20f427783f507ee011e1668472806f00dc0048075058a202201bc73b006e2e0c00482750946011a041ca0d161229140838122808f0fac00485771572011c0418a0113ea0bcc1d840838a9229b4114407f85e60ec450086210baa1c640e2887501bd011e5c083eb0aee0a1455c8009008e1f6426d8562808f09d40178b81006e00244228b0907d6011c1f58284808f1f642a4880b09b61aac13b86f109e6011c39d8557017e07bc2d9887505921c6428b8621013e02ac098810f085901d603a8b8080fb2ae42bb4075939e01d40f240418e6a165c020407580ea002410780b3101626e44de89af123a1cfc11f83410a8617d43124075969e202c0fe809c809b078c17f80cb03fe0ba4095804d066101965068b0900c901ce5c1805f0a0a0cb2036c0e50a1d01ae05f818b04ad019e082857680cb1f5c0e98aab02a9018e584865f0dd1017e506851280b70b6c2e840198d220064315405986ea0a1202ac457046100061fd84290aae000426b4015895e0052027c08b170100fe2a481710b9e27ec4058139033200fa015c081155200aa021c54903e620b436b40398bf6152a019c87b10ee0712016c5d902f900ae29880dc80432e1422b802102b10096488890f003d008e078807e803b2e0439583528033280413540138b720162006c06100ea07c2005c00d00250026004800b0045002600c801d0016002439b835315d61c8c09c850c803300745c0801900f6155455b80910012009439b87e508fe1abc5c28457044204741668312804b28340274019803a2e040788019049601fa00cc01d170200645c2802b004a115c016803310f621d462a85b9007100ce5c085b9006500e65c0801d0fca002439b83fd168a2d2c0058ab701e211fc07e85490a1a140c2be821d062a18d43198851056e234c53c8adb0a7100ce0058ab7003a))) (q (q (ReplayFast.packedGroup 5 0x241d58033004d006e0138b810e6a2cac00d810300122e042dc82bd0bf2201c3d58020805f280400383a0804f00b45c080cf0062201439a8026805b00245c085bf100a008c03a8735005e165c17b824f0761008e5c0873510f6033c40280371702201443d87350b7e00e40048023170a01d409a84a301960b2c27a887b1556312c2548265016200b417b80b310520e7a016c0091702201406787351656006c5a5802d0d160ae42874039805e00245c085bf0e6a2cac0598575056600e43d540378062009e0258ab7004e195a018c0091702201439a8b2b042613e433f8141023200c40ea86050bca08ea018c0090bd2181c201402f8012152412685970be218aa016c0090c060172015c5d5103e2d142c740258e6a2cac00c80fd004900a600480750ba1008e5c088070b721cd4149402197020102000c00100c5006e000801a803b000410a40198002170200bc00115ed004642284f50ef62912005cb810e560b1c5c086ab00462adc5c28b810e56002403a82c709b60aec40582db0b72005c005801d168a004404388df1082010c25c832f0196099455580488023013c5c080091016152458587e50e5600442f883150cde03943b34011809e2e04004880b0a920b6c2dc86470f5628040f9832f0032002405380a917021cac16384db05762c2c07880210b1a032c27c84a104ca051c41d805515561c2c0088a4480431f54401401980320acc5c040198d8604c200bc00b170a002403a8b810e5601e404080030a82006416d85b910160b1c0348631063a136c3ea86d3140207cc0a8832f0152029c42e814708d203140ff400b80ea002443d800b17021f945c2872b0a92202c16385b905b6003c1d88a01063a02e400b800900ea0b6c1d88a0100422aac2ae4021816a08a44288592802f115c1f38016803f104423b401980f200aa00ac52b0031001e16d82f705e62e0c5c087350cb900065c280750002041c00f8b83005e00ec0168257006e21ec003835d0995001e00084ff10f6007c5c18845001200a40038b81007604e45068b090b72201c5958021003e2e0c42280090002005414f4021804204d40ae84a30d0e00f2010c12d09f2053c16e823b0a6e00c412e802100ca020c02b4037803e2e0c0178b81007600b412b800900520bcc2178b451696283458485b9100e000459583b1050e28040dc829f006d00ee004801f170600042378107058a00a413c402d93c62e0400f8b83085e2d145a585b90012201c00082f3005a04dc1ce81b9108a005414f402d970216e40048807005a136c303823a805b007c5c182f302722e042178b45169616e4004880713a600ec01682631402) (ReplayFast.packedGroup 4 0x6c40ff84b90e2e01ca00ac27d14f6135442e85b90029005e3e681050e76004e22283ca80232adc34286e680032e0401280070012006413a82f717022e145958a0d00022ae423385e701da00445008012802301d40048007170a0ec4029843f01cd000600380750012005c5068b81170a006417b82751222316c595801b0012001c13a8b81170a1cd4595800100ea001c0048a0d170a09d409b84a300a628042dc844508a60042000c00102661be4033401b81da006c09b829f00a62a0450080128037002403a8a0d17020bdc59580ed003a2d2c5a2890f12221cd4000801b076221ec07a8c4b00a1006e0038a0d17022cac50087190a8a11341ac8620802f001c0048b81170a006413a890f1222005c275821a80332e0439a8b2b0031005e003800901860c5c28f4007802e2e140038028802f00245c08b850036008c0168a0d004e21d45a58b4500ea2cac00b83ab004200bc2ea851700b208ca00bc009170201d439a8b2b17062c2442289db002e129417b84f9006100b6004802710f221d40118b8100ea1cd459580330012009c43c8023170201d41d5802f004200dc004802700462e045c285d506ea145c03e802d046e0b2430c8302806f00b412a403397062c2442289db094a13e4250801705ee00c61d88a010b7211fc2fc85168043)) (q (ReplayFast.packedGroup 3 0x1de4082827c801700240038075141a0eac5c28b2b0d0a2adc3288a7b0e7604144288857005e004c006400380ea00240038b81170a00045c182db001e002c13a804b00de0eac265831f0372000c29f849d0c5628042cf8259065e15fc0cf82e100990016004800117060b6c0058b850022136c03783ab06520cb4003800906ce211c13a8a0d1656076400280d3019607fc2518003099604c400f841701d9004e004807500250046003800900ea28340008b8317022e145958ab70022005c0038ab70d0a2e0c39a817f0a921bec5068b2b0006027c38480a5002a001c03a800917060eac2a4804b156e01bc542802b006a) (q (ReplayFast.packedGroup 1 0xc5c2805b1705000e0048b810e6a2cac00280011706017c5a280110f96000c1d5800b141a2e1403d80810a7e0c5403a8009000e2cac312862b005e) (ReplayFast.packedGroup 0 0xb81100e0acc00480750002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000a00000808000a000000004000000088010000420200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000a00000808000a000000004000000088010000420200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000a00000808000a000000004000000088010000420200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 58, 76, 87, 91, 122, 157, 159, 175, 183, 205, 207, 229, 231, 234, 243] 0x804a00000a00000808000a000000004000000088010000420200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

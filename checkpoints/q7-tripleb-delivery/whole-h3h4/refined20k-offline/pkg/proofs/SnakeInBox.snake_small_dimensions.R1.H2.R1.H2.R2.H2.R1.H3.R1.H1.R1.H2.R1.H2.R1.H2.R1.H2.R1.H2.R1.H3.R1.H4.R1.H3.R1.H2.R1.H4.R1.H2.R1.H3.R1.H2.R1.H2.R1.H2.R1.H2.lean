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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x213c46c4499965a1df224bc2d90e5a198c32e44958d060af2249c24b035208ea246c6810ddd121e0ce823e89030d941b082be88fb2d0c5838aad16c511ee46a8c5111b111e657d8c5f15ed11d650d8a1d057911ce47288df059d11c629888e5113d11a61ec849e88b725f422d42ff85fe0c0415d442b8856253422dc981059d11563408a1d0cb9112e37c8c330de510c64218a81147d0bee17d82f9057510ae5c1894904f6253220ec2e905ca0aea20bd007202d0d061a08e7c882b0d0473d440f868239e2206c3411ced0c7618e8d9288170c746c84405863a363a1ffc31d1b190ff618e8d8a864b0c946c243fb864a360a1fcc3251b010fc61928d7e87cb0c946be43338666359a1eac3331ac90f4e1998d6287a30ccc6b043cf8666357a1e6c00b1aad0f1e1a58d0c870f0d2c6854383869634221c0c34b1a0d0dfe07d8cea86870d0c66d437d868633621a3c34719990d361a38cca866f32f41a68337195d0dee1a68caa80eb2ddc03a43799652216c537437385ea0aea1b7c63d0c7e2e4a1b5c841150229021b4c841150221ca1a4ce8f10ba3a421a0ce71000239ca19fc78b0f1a1e3c3c882cf11f223ec5c9433999c63394039c58b00e62e0a199cd5b05b23572192cd790d0e35ea191cd69177e35aa18ecd8705d6362207ecd4b1a922ee4693400b801634e46a3400b86d203f41a58d0f067a34041a48cf106863384192832306660ce419f831d001640548098c708017002c63f431d863a323219fc33f192d0ce619c8ca486670ccc65a432386463312192c34119a503f61a5833d01f60d0c1a38d231a4a344c6868cfd19fe33d46768cdb199a0dac19b8325195a32bc6548c9d01fa326a1b5ccbd0c3a32e21b4c34b067a03ec69a8d371a4e0d3c68f8d0d19fe33ac6718bad19c90d3e6938d11176e344a1a6c34d19320b4c64d434d864a32721a5cd0305c6341219ec0fb069233ba07dc34b069a0cf419b8325197e330465c8cad195e32a464e80fb19350d361a38cce86970d0c66e434986920d1c1a08cd086930d0c66f4347998e000c664434399aa0b5c66b434186460cf4661432386660c8c659433386720ccc6514339867e0ce464a433f867e0d04809901118dd0d060058c7c867f0c74645433d86460cdc658432386660c8c650433386720ccc649433986720cf4808900f18d90cf60058c7a86730c74644433786460c9464f432386660c8c648433386660cdc807900d18d50cde0058c7886670c7464343258646323c1928333201640246334333801631d2192c31d19050c8e1918325201a402c6344325801631da191cc85063b2dec640400b96ee31ca004c0091816002a18cc0091812002a184c009180e002a17ec009180a002a176c00917f6002a003c00917c2002a002c0051746001a175c0051742001a171c005173e001a001c005173a001a000c0011736000a16cc0011732000a16bc001172e000a169c001172a000a167cb7d16f22e3a15fcb7b16ee2e3215ecb7916fa2e2a15dcb7716f62e2215cc00b16de002215bc00b16da002215ac00b16d60022159c00b16d20022158cb6500150aae5b0800a853b2d7c005429396ba002a148cb5b00150a3659e800a85172cec0054289958e002a143cac300150a16502800a850721c4003428190de001a13fc86d000d09f6435800684f721a4003427990ca001a13bc863000d09d6430800684e7217c0034271905e000a134c82d0005098e414800284c3209c00142559046000a129c81d001508a640d800a844f1a6c00342238d32001a110c697000d083e34a8006841b1a4c00342018d22001a0fbc68f000d07d6346800683e71a2c00341ef8d12001a0f6c6570005075e328800283ab193c00141d38b66001a0e8c5b1000d073e2d78006838f16b400341c58b56001a0e0c5a9000d06fe2d380068307169400341818b46001a0bfc5a1000d05f62b9800282e315c4001416f8ade000a0b6c56d000505ae2b2800282d3158c00141678abe001a0a8c55d000d052e2ad800682931564003413b8aae001a09cc555000d04ce2a9800682631544003412b8a9e001a091c54d000d048629180028237148400141098a3e000a07fc519000503f628b800281f7145400140f9800e144c00240f7800e144400240f5800e143c00240f3800e143400240f1800e142c00240ef800e142400240ed8006141c00040e58006141400040e38006140c00040dd8006140400040d5800613fc00040cf800613f400040c1801213ec00540bf801213e400540bd801213dc00540bb89e6002205cc4ef001102de2758008816b138400440ab88f20022054c3d30011029e15e8004814b0aec00240a385720012047c2b700090236146800081170a2c000408985120002043c287000102161418000810709fc004408184f60022038c279001101ae07d800480b303dc002405781ea001202ac0f10009014e077800480a302ec000404f81720002026c08f0009012e04680048093022c002404781120012022c0870009010e0428004807f020c00240378102001201ac0590001009e0288000804b013c0004023809a0012010c0270001007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xcc61988b82865f0cbc5c1469d85d61a723abc2d700b500a61698028889b11345c24447888e2e12224c4491709197616c865c889f113c5c2475586322d8a3a8c00916cd15d616b857489eb002427a43d38f1a138a1a3c3d3068e354c6a486371a950d1e69c834685870b0c16482ba8e9f2cac39a86488e9b1f942c4860e8a3714cc28d474b969e0e6203ac07300e91c066e487011b951d261f182ba8e8f002427a47459326266c5c94743889a2e1236dc6db19750d1e1a38d408d831b047ed473b8d823f6219cc33919cd1ad635a8cf68e6f2e0c42289dd12911c7604e81a70d511c6e0ef8bc103c50ebe5c183af0e3321144a846a985ae0ba435447179c321e4c70d47159e4a260c79347138a6a228237cc70f03260b3c00282be8ddb395c40a8e548dd3389c70c8bdd1c351b9e77088e71dc51b764ca8b928d2f167c03f877c8cd30e645da83a08c2f11cc34b82ce8bdb2c1c5818b928bbb0b6c1cf43bd874a0ef41d045258222092411e43d58b3a12621e6c46f020e11421c3c24f046d0dfe0de81bb05750d3e34286ee8697044411b433d81b617b2199c0db04b204fa192c6650cd20964016813e86470b4c292431d8cfa1e343c040fb86c60d7c5c8400b86460f5418e8325068635dc199838706fe002c07d833d0696355c6ac834f079a344c6a585dd19c90f366758cff079a344c6a5861719e90f366868cfb1a1634846988d391a850dfe1bf8d1b079a03f46964387879a03f41c38d311a8a002c6ac43d5822e3682191cdb31b620f541918da287ab0d0c6b983fb08160e0e08b8d9e86870f541c183471a8a0d0c1c38d32870735541a38d391a810d1e1a18d2f1a5a0d3c19b8d1686870cdc1bf8d1c866f0e0c36e86e706860d1c36d83368dcf0ce467446dd8d6a33e236dccb70a9632e236bce63000e3992369ce9d000a3a7a368ceab10f63ab2367cf5314023d52361cfad15563eaa360cfd7161a3f5235dcff706323fe21e3cfff001240021c3c37f1a420f1c35a833d19f90dfe1c386bb06720dfa35dc6b519f5045e6ca8d97022e2e1235cc685100a1e1235bce19043e386a35accf30b3e33d2322cd491a96192c32282ce8d673b6c7768eef1dc23b8c76a8bed1d9900ce29a8b7700651ac63428805094d1aa6033805a8d372c2c3928afa8d330aa4161828e8d2f20fc451469593b2274c5c946938f1e1e34239469191e22e4a347c8d111b614fc34582cf11d62e4a345c8e90d151a362c187668d1723bc16746898c8216d62da85b7057919d62c88623039e1e0a219cf9108663e4a335c6f303e6196e0b382ce8cb306fc0e886228caf251c5c14655832a2e420f9c6ef03e61bca329c8110cfe1bba328c07d057d193e7928f270ab226745c1464995e6316c57d437385e20dca323c5d310161882051c35101460d5a100c1ef04021bc2320c625030218fe31882ce8c7b2ebc0f0461d820e186e06981730289186610280d303c510be0d0805a885b10b421782be812f024c04b82ba8c2b0fdc1fa82ba8c0f114c22c8b908c0b2e0c42289c912122c2430041818c4a06043104603846e09045ef87dc8c0325245c145fd895a0f7c24f45fb840e0afa2fcc6470c922e4a2faca8314fe29f454082cf0c82190c5c945f39f222a147c945ef9332267c16745ed83ba2ea40f045e9970a11345f584468bcf27944f98b928a0b134428245e58afe182a2f1c7170e2a2e4a2f0c055057d128648f84a08bb321f415e45c98ad61a14595847514dd17163cd8795172516ce23982cf106622822d8c79f172516be239889c8a4727dc29145ad9b9e37922d5ce190416386a2d4c6330c6a14822d3c9f5138916962c887828b471a0c2b345a1982a18aa2c5cb8507d611942af457b92a22e0a2b9cabb088915c642d8ab7097515be5c283eb0adb119c2af456b9022165c39e84f8896715dc2594569965619f43be87850b2e089c2b3cb2b08ea15965398c5114ed158e332865c8a47205c2914445970a11145fe84488abf11145c2455d82fe070431342fd9f7e0bf47e044878fd61fec243855b97b208da2accf2506ce3c9a2abcaf7188e2bf22aac39d17e20e6226dc68509b5154e77f8f108aa33d7c1768f608a773f8429d454f93ea1536179839886130c247f5453b86123fa2285c50b170514e653f8a7d1725125e34f8681092d148e5a48b668a432c9458e8b928a331464313451f84fa0a0444c451d84722f5411a451b8fd616e43064519982618a228bcb4b164a203c5b3451594e2319453a427b838e09ec16745139402152427b45118b6a15d2287c9e3139e0e6a13dc27b04fe2262286c7270cb9142e1968be3065d09ee0e3827a8a130b3c23988751066227a283cabd088914160d1849e8a07226c62a889886133f941848fe68a031a1453744ff902213e227ec6dd0db613da279c54909e513ee3a0873f057913e659586850ef9139648d84e489ef1884612862289e7202c2dc862089e31cf439c82bc89df1fac2dc860a89d72fd41cd44e9836a08d2272c9190579138e3c38c450efd13860d4823689bf1bbc61b86f089bb23844718b9289b72cac55b877d0e7a1ce423a82bd10ae29ba262c60b184a1822243c7fb090d09ee13d82ce8977234c62a88d0896b21145848a3c885710ac5c144b3923e1cf42e08574894f1cd4595877c8943247415e449d8612138a24dc2cf08e6) (ReplayFast.packedGroup 6 0x241622f84509207276c29985890fea182a47fcb85023e157a47ec11f08de157a47dc6850b3a2ccc3be48c38fd6230a47cc62f0b06183a478c85f10d923be5c18b190e6d23ae04a8099057523a63f1888f0fb9239e55c844883730af44568322836f06e40db881c91bb1e143c186790b2211ca467c67d0f0923262cf862091871a843ee48c1957211223cdcb83052e0d84198456d820e15b23cac4730f361e5245ac1af035a2072316c5910c5e18b2459cab7069d22c62948322915b1ab435582bc91571abc22348a9821a0aea425c59f0c4120de41b884b0ec9224e13582409123234446a82750cd5223e35386a5057922362c887970efd22262958322910f032c074875a885f0bd404a842e9107032c080875a88fb2e0c2c08b1908f9220658c8845147d21ce352856288fb2e0c422847c90e31614317860e90df0b3c239885111b521b65228a43108219bc167427d948609f451e486b941e284415e486990761d92433c5910f1e21963c38c350f05218e04d882089af134426b8af290c3092c04d819d0481217e5408a83059d216650983eb16162bd242ac1a7034a207241ac447179a113a3a4c3e10e9120c601f82be905f00b404c8105005120b6156828e90572e0c2588067065120a614a828e82e705cc0bb8480904f039c3ad413d827a2f1409f482582e605dc15f482380de0ca2410c26b049e040c120442f80fe018c217481f8b9615d21dac3b513ba2e0a40ec2cb059a0aea40dca15142e0af23cac4dd0f2a11ca134ca1510aa1d92130c26104d229ba3fbc27104c629ba3dacf2f1e62156478c8f031e1111f65c189c90c010c664e683190fee11f237ccf071e2d1b5e7728ef88da73af476843f19d7a3b5a1bec37d07e11b4670f8e348d87387c71d46c187ca382235dcdf51c111ad66fa8e0e879f0f3c6f2406580ca37022d1cda71b8116660328dba8a23369c6dd450d87fa1b5c71043fd87ca1b4c70543e587ca1b446fb43e5879e1b0c6f343cf822e0ff46e8411780ca0f946de4065879e045c6d4405b85ae024c03281b300b5139e383818b0df113663558a1105b21a04333850c8967246c2be82d70e5e1664288447781c603542d143cb85ae163c25942a387960a8a01cc47700710a8626c82a08333139c0cc4337866e1ed21a6c3371a7a0d3435d8d50879f0cdc1e786b51a7d0bf617e86c08e770bf439d46cf8d9e1cea40ccf8f1f39204e7c68f9c901f3e3c7cd480d9f1a3e6a404cf751f05200e7ba8f808ff73d0c20647f39e463cd23f7cf211e691fa67918f328fcf3c8479947df9dfe3c4a3edcedd1de11f6676f8ef08faf3b7477947d59dbe3bca3e9c3491d910d0672083408fa3390c1a047c59c2e38aa3dfce151c551ef670b8e2c8f7737b4700400b801637723dcc00b1bb51ed669e83ce866f1ed419b8d188f6b345469543c79fde0f1a205cfed078d0fee7f78ff287073fb47f94343868637121bdc3431b85002e1a1800b1b8d0d1e1bd8daa86871ed41c1840b07f60d1c1a18d748f6b0dec6d747ad86f636b21e3cff1078d0c267f183088d833f4c360473b9fa21b02376cfcf0e751b6e7e6873a85fb3ea417e46cf9f4e0bf220acfa30829103e7d0840e881b3d4420644059e9e10122a8cf4d0aa21b3c7ac45518aa23d921a4ce8d06910ffe74583fe87f33a241fc43f19d0a0fc21a0ce5306810f4672883d08703393c1c0437d9c960df236bce070da737cc368cde30d8737341fecdb907cb045c6d243cf9a9e0d3208bc6bb022e0ff41f28d6d1a9a0f3a08bc1171b311aee69d86b59a2a34a219ccca90671105e6538338878f105c1e386bb1ff90f1e1e39004882f105c35a86bb1ff51ad61e3900285fb0bf47de86c31f650bf617e8fc6882b10547dd86c31f61105617e8fc4881f103c7dc86c31f5d103e17e8fc2881b10343678f5c881b15447b44405880a1b3c7ad44058aa23d9a1a4c405081a0d2474d440d8da63aa2202c6d11d6d0ffe1ff840506923a62202c6d31d4d0ffe3688eb487f30fe41ff83491d2d0ffe3698ea487f31b4475943f187e20fe41a48e9487f31b4c75143f18da23ac21a0c34107e21bb473043f18dae39ba1e8c41507a21bb472f43d18dae39b21c0c40f07021bb472e43818dae39aa1bec40d06fa1bb472d437d8dae39a21bdc37b080a0d1c6b883f886f7045c6ce434d869a0ffc1f883d11add0d3608b8d9a86730e0435a833906fa0d341bd86da8d233ed455c8fb68d1f285c333872d0cb91a2e3c5878f0f221e343478851059e14fc46a868b0d211eae12480d903c11b767928f270c9e1b723d4c111070d0ebe1d583ae8f4f0eac5c18b09075d1e9616b806300b51e7e50089a7073d1a66000869881870b641ee80cd018518f610280d30c7a18622b1c2d90ac517e616b807f00b510be16b842e8beb29f453f85f90be90bb617689931415179616b806505c2016a2dfc2d9023203a406145238b7e1792004c0090a45153e500854e8f330b5c28845178012145a1b4c00506d1115616c84548f27352c31b8d488eef0d5c5f383588eeb183460d86128ee308dc5e5823a8edf05045dd8142892f287424b409185c602423b5c00710410ca61948b828ecb000441844ed863213b23b1c94b17050a3e000828e8ec325345c14561800615823aec2ed14151d6e16c80c2864f0c9c5c1432b86562e0a196c32d1705))) (q (ReplayFast.packedGroup 6 0x206c5344b61902a1e125afca0d16522bfa272ca0d09c92d7612e80cb00452d6e070810d0eb5176e2ed84a089cb2ca42728afe84ff228c0a4827f059d2d665958af29463026c5184b5793b6278c5c182db07412d5616d809b078229aa0c9cdc91b96062c0c982be8c7f18bc31f4b53827e015c0a04b518c4a307c3144b4d83b601640ef4b478a921892063c0c701c21d6a5a0c10f027d2ab669c80fc940712bc5014a97883a256a54ac5cf0d4e15144444a35956e123451a84ba864f2e0c1938bef0651296e5c182df09620ca24a8c2eb059d253640d88689093275c4f08b9290332e0c58788488ec72e0c52d87628d231a447c58819155a25323fdc691152a2a5c7778efd1dd225423d6c6911299154654a87fa881f1a44207450d952a154220bc4170f590df64c2837c87f326141fc4339882e0ce42868e3a87ff26141ff47d3930a1f4a1bdc41706f50d1e20b834680cb0ce420b80648687105c1a146c1882e0ce436043fd882e0ce41fe45998672105c2cc4b3f8672105c2868e34879f105c19c83ce822f105c19c811681fb105c19c80fc87cb105c19c83e51c1d1eee00587ba8d9f1a4436742fd8d220bf239dc6910e751056348841490132a5c4044803952e200a202ca950809103654a8f4508192cf654b8f7096772a5c7b94b3993c21d5259bc0eb0eb5047615d8373055a0d42011c13f0046051208cc119023a0aea598c11117092cbe5c182bd162220e43004b27824a049c15d4b2581e614f43204b238d0a2adc3fb4b2187820e6258fc2cf10be214453a4b1b8e621ccc402868504c20af44568109069d2c5e1278111027d266642b899896271d8c62487609623243c48882bc96072cac503cb09140d142e5c182db0902142a571c549156e234256bce19043a386a2eec3ab0bb92b2e125877095932cac3428784958f2e0c1d5850a958b352c31b8d48958734442de8d128d272e0c78285590d252b0642f8a0d0ac92afe506885f14852abe08f826b04792ab62f98f969543210c1674a6d9f2229b47c94a9f888e30042244a9d80d2081c0f149f3897e27ca3bfc77f187a1df254dca010f3e0e8404a881c866f201c3998336953321d443c82bc850f0a1c1448a7689d713ac1ce47b987820b6c1a8400b882e1ee400589d11b69002e1bd800a952f3dac5098f6c882f35a406d8d6a86730ce429a8416952b3d244f18f46952717342cb8574952304442328450951f1c046d14a8b805a115c543c0d9027d05c604d895a807b05c40b68620805700f4015802894db2a8454f82ce87630ec41d98b90909b0eec1d144958b2219d43be8545092920ce419884d0ec928265048a7694d70eac1d14a69907628f22e8c5cd0ba20af2533c02d00512996313812b0c41298e318852f1236298660c860c9277164449d4a5f8c6618d45c94a5d8c5e16443154849970621242c4860094b7306c2bd4a59859e14fc3204a578c5e1644313403b805600ec0144a5587822804239897d10dd294645088a30a6a2aac09f47998b2e1e62526c7f50a661312525c6330fe2184a51cc535021e00a251bc59d09ed28d642b82bc83eb07d43784a3393fe0dbc4f585e30ac1017603d805c941309e4537463b970a026c50487a88c7318ec31c8b9294132e1450482cb059a263a504ca0901360e6c1d58b09170528c61278111047128a65c281111443115c2234a1f858a28661e0866892af11cc4ab82ce92f311cc4bc49519df63c3c78e8950941711cc1678841114528260d48b2b140f283457b4a05965625b24bbc9771145280e267849e92c309ac4b049f98dfa0b3a4f9c06f134d27be0e0817f0c4527b67c38f9493cb38643ce8e1a8d273c242d2cf191e550d3623986930b490cde2cb877c81fb0cdc07e834c93b33b0476a49d382e6051a4e8cdc902f6372a4e6cf2506ee3c9a37bc67b14ee088c37b49c78f420b3a4dfc383081504c61a78685026126de6e4870f1b9526ce6f88df8936319e437b82210f0d26ae33c878504421bda4d3c0d903b52696257849e934738643d08e1a8bdf3c942f78f2693431e0c0fa877c933f15ec0e3860087a719e41e9499990721d92163c2c705820aea4cbc1b103660aea4c7c1a5034e0aea4c6c8d5189e235a4c5c53f11a9262628386f0930f37243838dca930b39fc4238e809307074c3c1465f8cbe1972098c1310ded25f6500853f08f525463f987b50ff63cfc401840512a1259e3c5896692f30b3c30b883f12ef304445049739402152446a496f8cde2a0c51d496d8f1a233a4b5c02f057d25a632e82bc92cf1e445c949659e3a3cba02ec05d0ead258e5c282c511f9258608f823492bb1194227484f88e60b3c42788da92b70eac1cd49579082227a4aac667057925464068f73129a3df44a7cf891f2d2536367841506121b6c1c1853b0815252e3c782ce929309bc5c84947858e0b041bf4945873e2fa41cd46a38d3e1a8c15e49439bf2383241ac8351709250644e8c49113d24fe5c2846711fd15c62a4857092771e3c3c149378a560af2499c9fb0b3a1524310492f8afa15d2496c09b07560e7a493ca3d041e291211dc235178e08ea492c5270645248e33c878d0f09089e11381f70f092486422814991360524451491b8a5e18c43084917970a0444489cb8508ae17a21e6c457079924365c188451632180247ec8fd1709241e2998aa91135) (q (ReplayFast.packedGroup 6 0x33262fd871a992b276c64a4cc789a2327a65ac549196933165c08f88998712041954cc195022912454c115115132fe31e8cba8da31b441be405b80fe0b8402d4cbd8e922c9c2234cbb8bf60afc03681e29973214446b4bb186b22ec41ad427584ea0a045ba4cb784ee0a0c5ba4cb594020f0455b885116ea0a044694cb3827e036c51f4cb195561122657c303073132b64e789e3074132ae5618d39158a045a556cac31559313e6fd8e0d189d32a6039860e994f2f1c76c4ca59706276c2c48656994703dc079885110be2dd2650c2bb00fe0d4264fc3df05e6269264ec30d06b5326e5c1839d0732277417b857a99332e141ef8916992f2e0c4e4857a992b14a44504c93823e224a629ca7518a629da648c0db01b228f2647c3a70739323608a810d05fd23ee40888fa991709240d4834a968300b45a04c8980622282643c3811c4638e2642c2dd05752fbe1a88bef06a5320e34981849903036c09f4c7f833a08f263ec043057d261638386f081d703ac0614381930a0e021bec98506f90f464c283d08fa326143e84341930a0d0263dc99f059d31e627386f080ab16ec4e789c480a70154029814498ef16f44994c7593ea2242254c4a909d931ce40886850b221dfa638c67f0d1d00d6013803506a1010e1ad804306a131be124889298db2cac3418a0898d711ec29f886e98d3276c299860a98cf0b14630c46f08892d8606c8249131e019c0ed49b38b721f943ee493d9c4e1ba438b89b2927308e42ad8b60838f071c49e893904fd317625784cd05e606a424f4c59897e076a62acb0d1616076a4d8c543187126ae4d88c23135507ce2a4880b03e523ce77088f31dc5313e2d58e22926720444994a7194de31845384c4d90221a143c4495d970a25745e4858a885710ac5c14b7f800a0b3a215cb7f085531262a18bf88d3f0354071869f0cca19fc61b4c47969e2db2622c20904062e42621c72d0e5e0af261fc6830cb930f632182ec930b391c12e8e44868726141a18bd11b7d0d0e1a18dd697a337246e58bd11b6930ee77b82f71de930e62e188b0986f206c4b44c3385ce256a618cb0d16120cb20f6cab90abd05be0b781ed057930b6586847f15f530ae0cf83ef166d2f4e5e981d8984f00c412c8146983b2ae42328a7698372054403851c98332834519495d87d6257260bca3f1896290a0bcc5cb0b9e0af2022c17902ea2e4201bc2bf0bf601b40228049006e0242609c11f0481304604d824f0ab7156c11c4c0d8492263c11b4c0b96561c944b6894b0f0930262a48bf8912706744494c078b721f7238acf2b1e5a1c5478a86f8980b092c04b8236980701bc0ed4bff8bea1dd25fdc24b013608da483c83b120d2fe6408834e96df1614317861095432c2442f8abf16de19b45504bf787da0fbc5e04bf393f628da5d7c1e1175e078a5eece190432386a198cb83065e2ebc19847c5897a13b23bbc4810eed1ef63e287bd1c32386c7088bdd1c092fc65858a3c97db272448489c4967718340e0860a95fb06a4120428b947a0a2c5204a538022005c1b982a907820d42519caf5188a2bf22dfc0d10b7d22361788b209013293c29c885f14a62232401c53f14651036206880887f31034401438187020fe21bdc37b1bad26161a18dd890132cec40443ff96763dfa1a4c3ff130a0d247654beb87fe3b1a5e3c3ff1d8910167a08404978302745e34b678ab22e0c2f7870d0e121b7242ac24b10aa076a5adc0f117812536072894c964b092c04d811f1125208e5c184bf104526660628b5a92fb03c4592497390ea266248cc3c112e5207e1e0897c8adb15b45c24269923209a2394c7290b02207a443c101110d0f6e1ed82ad105110d648e8b6688673e447c9843308692fa61f082dd052a1a62589cb1317052dde0d9809d05ea17e214dc84716ee0a6a14cc84716ee0a622d1c4170b452f9e16d83c1055e0d625f2cb2915f92f8e3a4891697c30fb41f782ba97bf04e4167424388be11ac1214bdb88e62f6629788a097af3cfc202424d8a921bba020c0410051090e126824317212f2e4028890978f027c15d4bc5961e2bda5e1c09b01652f0642f866f147d2efe333865c977b28241674bb98496077a1f4c3e707d20aea5dbc09d0ead2ed642289068aa315444014b3d822e0f3c2d689d11b6900de01b803f03bd14367958185967a3cec286404b9b9206146e54049809201340ef4045808a012c0ef4bb38c1e303430849f98dfe27e25d6c8070fb92eae399873105792ea67708bed1dc5176643f85d8974f27d45d1c54911a92e864fa86208f031e0c6188780821f042c08782ba808f076c02381e0973f381438b8e0d1c452e7604e881c8bf708142fd4b9b85ce2e66258849e8deb19ec55b86f118761bd22cdc66d147912662cd873d09311ba671486e91c0a38322fec2df09a217f25cbca0d172b217c53b4b8f8fea2e1a5c6c3ed10592e2e15d809700512e264f289a3059d10d621a8b90970f273c299860c8323093c0a0418d831a06445c84b8196763df25bfc585059d2df606d8a3a96f70d5c5f283548bc3051401185e096f321741578b7594f230cc5394b6f961228345b74b738fca16243054b7194020d425b7ca3f185a29125b6c73516562bfa5b5c00306e20afa5b4cb0b15fd2d9e50a887c96cb032c5b1c25903b521f643e886886f32adc1bc4a69857a) (ReplayFast.packedGroup 6 0x2d6a06ec0dd129927560ce8b248e43284439047238afa1c8a486c90d170526664ea8c3c90e7152c40a86248e6321e454a471587de26621edc73114221a0c43942dd85ba0f6a349c7150d25313e6278ce682df046c0b74b3781b62cda477c3ab11dd36f60c084729b7706bc03181da9b7317d43ae853898df17d442f8585199d2cfe0818c6e86fb2cfc1be409180da024263fc7ed0fc214e23eec71f0fb9308671186c2870303cc610433986720e02629c24918fd29962ce8b3314ae189c532885f18a629e433e88530c7d36de12481a9047936ce0e28b12934f12bc4d3429385261dd240bc7e71e3a15447978bd70f5b3e147bb85f30f591d4640b87509b6316b435a4daf8a861bba665cf871f2e3e54207c415081e332a3bfcb330b3a2044342877e8b4b16942024ba5828a2e940a14dad8e2e388a4dfc1bf12a51bb67bc84151f0e0bf47ca8309137d14ee2398ba687f7204428943c785fa103c18486ed07f614ec1e34ccd831a0afa080c10119991ca62cb8728983f219c4b682ce928f0f044a3854c863b307c18e4d6780f6359a0a5c54b11a904ae0a5812b0de136ae52f8cce9b5311cc65c4d1b90a2346c53c4da7821e08da6d2cd271b4634e45628ac29b432a044288a7884af03e407980f7163d05d60ba8256977f0ffc7c44245848a0902345c96713d61a2a390c721177d33fe7708ee311e633fa6cfc85715c5367629f8b509b3718fc28c41398272182a5f7c85d17dd2f7e3058bdf0c1d366612e823c870f025c1c34d9781360e1a6caced519f9364e4c782409b23339c2d58e229b1f3c94793837586da0dd45c8482d85b220b45e04d8d85b603ec1ad4d8b82ca36d268dc2811a35362671e83d09b0f06944c7837310591686690863f0b4136166e98cf899430dcc6504d83931e34426c0cc4503bd35fe240835a9afb139c6e54d7b978208da6bcc3bb074e0e7a67ecee919f935de53f8a7d1016152431281811aeb0dbc42f4d73807e01345bd4d718062226a6b7cf251e4e34ac1ba836d031908864ed82208e671ccc68e4bbb83ba2eec0ef4d6d8b5a37ea6b5c19d0f5535a62d686ba8ca312043284d678fbe1fea60ac591182926fe4df840f0dda14ea1f4c4d107d1359603f871c9ac73c646b0cee919fa3c220f4c1e703d20d4255fcb09157d357e2908afe9abb14f43784d5b82621bda68bcd171ab300145c44d579b92372c0c982e31a31339e6fd8e05173e3834673465186b60d5c15386509aab38e41c04d538b5a37ec7064bbd85520d42360cd271a722b14360494f833a12dc10487aa851f0aa414743e987d2269237bc6f717791eb64068b81129e1eb2110c47304413546297889c9a9f2114584899e9a9b3e445428f929a8f0be45c6476d850615ea38acf0b1e321c543b68f2a84af095c0a04bbf8d062efa191c179057a15141914b7190ba2dc26a2c3ad1721323e36986d684ef09dc139857a97eb0eec647439d93962fd41ce4d4381a21d6a6a0c52d0c621dd269dcd1f1a7534fe33f865c9a7b211432b4d23986a348a69dcd231a4104e609c860e9a6f06ac39a82370491272e4f189cb073534d668c86f09a672804690439d93c6272c1ce490d8b122432698c1570edd34be4ff89eb0a7134b604f898e955f06745574ccb85fa1bb46654d2b939a0afc694cf2506e23c9a692c1ad1a211d464fe87509a4703cc07b8d129a43295c52c4b6b9e4a3c9c4e68b6b0bdd347e07880f51a2534762bf8798957f2114300483d81e203d43378abe8ecb210c6604707907a215c3b246f58e0e1bd268dc27911b53466383870f059d30ae0658c2a982b03dc07a863f0c56305452b4d179c32086470d4c218c7e25f429e8c210c55345642b88d69a27217c53c856510a219f41674d1181961d6a379c12b02961bca687c67d0ac908864a0852f0c2d07d611081f49a1b0dcc1cc4b2185ee24245904b2f93b62cba685cbb30c2214d409f4cf599ea0b3a681c2d90d02340c5e04d09848a099411e4d0782a60512635c47318d5236e46b8c1511b5341629782ce9a0729bc42e828e9a03151445847238e461e6267fc8ed059d334e13382388edb156478147698eda1da45374ccb861214ec4df46db8db614ea61dc2f3143d2cf6147803505752b0e6658ac316791a4666986908ff730ec66987fa8f5b334c3d646d798761b5a19ccac319960ce23efcc3b0fbd154e61d855280cb2b0c03246c19586332c36043fd9586332c1fe45999586166259fcac319962cfa1e7cac319960f3a08bcac3022d03f656180fc8b5b332c2d643e599962b0c1f247bb99961eea005cccb001637b4701430999a60c2229dccd30a7533f661d8efa99f7332c6f54cf9999637a203dcc3b1df9017e03d805f176d33de4ed85350c1524364ed890c99eb21444378c1511ad33ce403863f19e316843134cef8cf62a0c629494b8f1a252a676c0cd0eb5037e06f875a99d7265c4314ce98b563812673ce251be21aea672cb0900de2e0a671c66717e133862a481811121337e10a8b908a6f14dc49246c38d860e0262cc0d118b110265868409108a291264bc1c7192d33764fa8b4699b70f2427a4cd980d6078a66bc845192d031607080c50eb5335606c8c5897532ea47664cd39fba2cd47ef46e99c261ba2668c8ad10161f72667c60f181e184a10cc21d04320afa666c0cd104d332e6ef8de10355)))) (q (q (ReplayFast.packedGroup 6 0x127c5068aab08121d94541863f04c2217c4cf8585063e254c27583a1037e16f4500851884c3276c2978b24809f1104027887b0e0e37a443d89db09a22c24422860100e615fc45682610a8e26aa027cde9059606dc4ed8b09108a243430080730a4a2d84124826103ca013c0f145478a8e30e21b6c47319e909a65e08c8a84c320745bb40e18bae2e14070826901c2175c5c284cd05e609845cd88b5035a2e344758c3284d30bcc55c8dbb0cd61c1c134858f181109a61798a1f157236ec335870704d215241b6458f900a1ab4456858f09b50db640288b311aa1ab42398bab03ea2b22134cab9143e19ac12c8685140219a4220843b04d21504462885f0a2909a6402868511661bc445682d7103a032c0a286f51b523462130cab908ca36ec179866b0e6a2c24266880504b2211433c8441087622d424f89a5095612941b68735161220144228b2d04c209a42ca898086db0db41798dbb100a31741da85490b221ec454d879f1a4a1754343862b039e138a1b6c36d076a152456f84731232235446d8a9b10ba032c6928043028a1a1c63c436d887611046dd873505e61334402825908ca118c55c857b0a922b7c23989190e26236c3b78b5310ba0db41ad467985e619ac39a88050cd2280448c85490f6211cc5e5867903ea27da56fc67903ea27dc100498193f638222cac595130236cc3c149f795be1e123d8c65913de2c4a335c80510f619a450085490a46165c2e586208a47152443a8e2a8933267c13f857a84c30b5c24c8dd9103903865c28ab901c21a145848261141a2cac53b8523100a2db43588735168a2d2c56485f503062e5c29781310f9637ba291cab90d0a2cac5388a0d13b6211464585bd102234ec60a88a717b22e5a130cb851572038458482f30d0a276c5068b2b04c20e044028b1b16da1ac45648183172e14bc09888ad0f62148a1c0c6851656098443d8c8b1a0615ac15e810902422fe213bc0f1070103864ed8845170a2ae4232866b10f622d458484cd193e2e6c62e857b0c0215fc07088050a9226c440d820108e6236c45082771a09038645a82f3099a127c25284ab059610ec220846319162d841248b9d071631dc21180e1009e0d6c0a2836d86e20db2335cb8508ca276c4228ab9099a351c1798b091c5a38cc402866b1612276c422810d035a111c5cd8b2518ba15ec30085291c5e279a335cdc70a9216e439989b114ba206c5e58a010a9e2cf446f866b114e27da59ec4cd08ca2ae446d885d167a04546114e33961213344ed88451572322c08881a916b616f44088447173630546118549164a180423982010a5238ba5e5c80511aa2f2c23988ab08ae0802717c57f103538b643a887909e238b42a48d1d1c5538b66458bc105b2347415e4e2b953222b432949ab85b206b415e8b9b1bb509a6402873504d222b44d54e2993ea201c4338e209a6300b46988a668b4f174c2d34e2188e621bc29f847a880b3cac202414d819605340a24e1f954629f45224e1d8d2610125ffca110d06344c2b2852f18fe2ffa70bc7e10c1d36be4058dae982304446084e1594022fb2707cbeb1db1382e017876e9bdb3cb42024c23980237b4223478d8cf21e346114e0988e6213c2a0898c9c0f165c4564dbb82221a7a1a7c8050d5a150c1a74969915a25a232ec2d71b7622b415e80db0cb9380e0868d1090fb21ac43e82bc8baf175c6fa49f781ba22b24f3caab08ae291451e820f04fd20260778a5713ee279c4044e01800e2e4a6fbc85f10d629da6facb091b853206640865c9be731fc6374def8f621dd26f6caab114537ae2c2898112a530ae0868c2a840319e410086f10446305a6f4c4b105be14124dfc24903b5205e2a98cc7102d175e5c28c8b0bae027404f83970c2a28a44fa8111139221146458db7013a027c40a897d0c2a2c242238aab141a1d945228a8310be18fc2c289bf0a31379e15e886b0cce28f26f2c8ad057a151c402834e9bc71c7c4a587668def198432e431190161ac434281311656164437b4307860e0c441ab4d238d0a2822205cb2b04ae201c68f8d2086130c242054b338d0a2cca12bcd2304ad37865e08b3e9bbf2f042a74ddd832636126edc57f0c011bce37982ce98471e1c6118922973f2e7c6aa47058a520af2381c7030e0a2e4a6ecc6871a49375e4ed852916e535ee35d86d115ae35ea6eac0fd0a21374e76c8dd19dda331a6e7c24917821dc26e6c4b100de077a6e3c54910222fca1bbc1031b6d0db61bb836d1999371675c8d7c81f70b7c07d83569b8728346234b339666216c5384d919be237e435a8d909b833c7c797418f9b92063c6e54d7d87e21b9c67e43c79f2a0f1a1becdf107fa1b44674837c99bf386470d86b719bd35ee6d186d106fa268c6a7cd7d1b9134067c88a851f2533ee6e48d191b9533e61e0854c96c309246928d7a96af00540068b608fbf273c5ab47d190f216dc680469f83522fea2dfc0ed0e721a7a1eec3dd034a16fa1a4c7d106910d061a083488fa71f443e9438386821f4a184c309070501ee03d87de99cf01ec7874cc780f63c321bdc37b19f50d0e1a18cfa87a338fc1e84cbd9baa33e264dc55519350fa60d183e898cf32f45c24abf957e2e0a383ca0f0e0d31766a78b8288132aac2044c3d8346331a5adc3d918b926c635689b0964b2aac4228502952b319c5c2494d81ea) (q (ReplayFast.packedGroup 6 0x6ac07f88150a4903fe1c080c701862aec5c281110356365c34281ab170a044412485490de208dc2de8c15121e2cac50684f1172e34ec53b812101fe04ac0b387091a5e1dd44ef82ab108a22923d6cc6f14890e061c08abb18110e061c080c70d5a1aac58846b387be244a1c0c38115763022348c77d0d661e12160c2c1051d0e065c2869101862cc46db88151576031c6458dbb0b7a30544ed826906061a145778ae107020d24472852f123624c445047599d9a1b9c647475396561a1427c8ac902621ace0c183488d23031c0618ab91c62368c1a38db51b7e38141a18b3112222e141248d3901fa144465e8dff1c221a446c4800b0f7a204456484ff0b2224247cf89011e2a3cdc59582f71f921a1475c8383178e2a6c50f82c5164236942de809f013a276c5628c4f1aaa3b043598edb0faa01ec3d68b2b0ea61d6453184c5069203fc23a47ad9be229946be8ce71e3a1fcc3da8bd7081a2f8c3d64a9b9b460d1c6da8dbf197a3b3437385491db21bc40fa8eed08e62a6c0798a0919ea048423a4a9b9b460d1c1a1800b1bfe1ef41c187db00f633ec68c85ad189e35547608ed519fa339c78e87f30f6a2f5c20687ad08ae260606c8144905b268c291cad71a9d030e0638abd018624444878523115a152432989b11621148e48885228daf115c06c8b168da7276c29485028d2324f44c089b71b09030e348884501862e14600811113b6031c1818abd18b624445778c8b0492027440885bd182a152410084730da621ec4168a988da72e146118a5101962072348cb5b0187030c6008b848187030c7bb80c712023c544848f37121e24447e48e31157a368c1a38db51b7e38141a1800b170a3e7c23281111d9a3ae43738d3910222b142a480fd0a2232f46ff8e110f7a24f41c18d890fb62f1c76c8eed00f6092454d82371b2e16f46938da5182a313c6aa8ec11daa33f46738f1d0fde1ed42a88bd717021a447bc81850d261b5c3698d7b1be21c5c36886c119f62a043428b2b141a214453d4a9b970a069c0d2881d088e361c55582d310360af425a81d70ca5030e0618c011709030e55e8b851452044422b887b05960b344ed88450492303406c898f14a2051440885bd1782030c46f8c150a921a1c69a49819c4e35644c047fb8ff610aa532cd271b6a381469c8da51af5031e0638dc690131cd457b47fb907e1d8a1f8c259150d031e02780c70e6a2c0a1a4ca771412089c16740c79b460d1c6da8dbf14ca349c5568511197a38141a18dff1c2224f400587bd1c6236241a48b850222031c7cf804f16561a147c28fc915723c543fd8aab08ae3ae47bb8bc71612211458185f31832283451e87251a6e29dc504820f1be220442de86450dce34e46d288090fb235ec6278f371aaa0fc23fdcb8514ca031c0278ab91e2a1fea1f8cec10d663b6c1f88d668ff7276c6d183471b6a36fc6938aad0a2232f470283431bfe384449e800b0f7a38c46c4834902223e7c59586851f0a3f245848845160617cc60c8a0d14e21c9469b8a77141237c404e809f102216f45428a831a7236943228c4f1af635547618beb0d663b6c3ea807b10123cdc37387fb0222269451287491356319c43d84988ff73ddc3fd8ed51d9a231c69d480996561a145068a7714e226d45a1880912fa2e5a532cb850222013c04d8d37160528ce1278111151630324d2c2cb07c2111a06ec98f1809031e5c28111009e276c0638aab08ae2c942948b09108a2c0c39e873909e234dc40d8a9914d2037441b88110b7a2914451820f14c9031e5198b85134a044460080c7088d29964538d20818f0b3416582db022230041248c0d131e2e741c580cb018e380c0118423083e35fa519cb851466276c5558457164a14a42978b09108a2afc62e857f1036217c5224a33970a26940888c01088e0b3416581111802263c6068b9d084e380a4fbc549174126ae22b80d9097e104a4d2c04f0e6a2c0a4c0ce27127a2b5c6ee4953903628ca3c3c5910f0d065e001870f032d169e5a785a686ff0b2c1bf48db874e21323d8c70f0de11e3640588770ba627d45d385491b79175e402871f0f190bfe43d8446809f2e142eb804f0f620bfa399cdeb10bd0bfe17f8ab908ce284c1348733161122ce4fd8a648e6716e44038c150e66276c4228b2b16da102c3838b45169610e64f58bff15310bfe1348439087e0fdc1fa8467020e2ae44758d310c2a0bfc16b81af0f4a10bc4758d3105fe0e6c4ee88eb1a620bfc334859f1866201c45984a711ca207c3418a98918b16f412e8cce8f632e1402787b1170a013c083843b059622d44628b8510f6013c23389db108a2ae438948c59b9e09240a647b193b620d4592852f0a6a115c5558467020e211455c88c513b620d459285290a5e115c55588450f6123166458db7049216f440a8153161230540a3885f16f922ce5068b2b18ba344a3d8c8070b721ccc60a886b10be344c5678a448e27201c2dc8c150e0f28345958d1f17b6344a33cc71f100e16e448d8c1e829b0534441460190ea21e46f3437f86fe365a027cb850c02013a335c85d0b3e0d52300ca13157209a44b98601181109a61fb83f504d1180639988ac8b2b165c310458f83462e6a2b8c9fb0ae10c7e42d89fb15c5098638b86c281c315240c0404f81c2175c4228b8509a20bcc58489db009e04440da8a29088e) (ReplayFast.packedGroup 6 0x227a306c7e50c1a183c297858310bd01b60368365065909f63388b0b04f92026595880898f319c45858a4298df097463f8cb298cb041c2244c57961a12c457d463d833a092431e4c4f9556111a309c7750c26183403989e3065114ee43b853a870f0fd41fb8491070d162e161858a9807092c25881a918051a7e39a869e95271cf45494c39939e298a61ac85d10b60d52614c725165611e2611cab714e1115639f845498333cb40c24b698e562da2603c25d0fd6019c454802298031a1c19b49bf81b626fa5ffce0b057d2fc63388bf097c7167c27f4b5f96162d7a5edc72b057a206c333896896bf24545af4bd995721194537868092ab1a044b448f790ee2fb247aca130c2a28f41698954867f23dc47a833e8d330fd434c40418232010249ecdf91c2624f2599cab716650c161828c9c933b16f41cc48d3902216ec2a48ba084ff12dc13f43e5955a105c6df8d851bf60f946d68338903f2aac25a47ff908a2aa433285030a562c42335cb85020e115c4d24647969e242457a46238a662aa4366455d8b3e191a0f7c17f037e2c4a0abc2f30cd228045c281070ade21142ae809b12b613ac4ee8737133e1ffc5558449106a239c2448623147e159406d81ef03aa2e9452a8a9902ae0b5c41786148c472a0c42f881f08e614fc311866b11a51ffe42285ff0a0515765e582f30cd20f0c5008845170a041c70f899d075e13ac2ea8099012a185441a855f1556013c522831714fe15ec58986950ffe15745e6c85f103e14fc312499d932a0dd44ce8e0097972e140838461176b114c224420f947a29141078616974f23945ec4b8983de28fa1a4c349059d2dfe23b82bc84c30ff41304b5994260f7c57b43dd970a0f5c1ee8b3d903a24fa3cbc7970f291d6675c875888fb2e0c485847c9663215c4344b2d80ce1d5a58dc73516b12c5e12e80d9027d2b7e39a8af295af23ac1d582db07352b2e0d38aca951706ac56548d186ae2804468478984b22a2a361c457170916b659585910f110ce655684171b7e361428885ad1b2237c41fe833919d21b0a548c457152123de4b388f7067d1f762e987dc959f2aa4063460993b614cc30448c38bb201523a3c80b1185132e23a8c3e878b0f1426587468fbb201c3ee4973900e1cd44b945e591921792160c2f105812af64848df49577154c3f34a9b93b62aa442285330a0529d6475839a9293099c4a44a6593f21bea50dc9db176928662698cda94131cac587877293bf18940c0881e8c4718a461486229303276c299850292a72c244a949738fd6301a332caa90cca285c25a427f842e076210dc5d904fd085e10d8217057d24c60d6888691e73e7c20a46799196231c33c48ed86d60b3a0d7c1af0f49229615083b8899313245c8459b8b36126240fca7d14fe35d23fecb191bcd197e33b865e8fef0f041d147f392120bdc50c47d791ca207a3e1ca1b12e51dce57c8c6515e91c4e506874e8e0f3b343ed87d71dc23b8c4798ed911da2f1c5c486e59c460f42371c79d16fe086233cca79186a29d2051c0a31709170e5e38dd2887f03c43378de2887714bc318860c8873170c6eb414d8c6e02ca061c7fd0f09028e0a68ab902ce030c233804f01462aac42289db0da62c9429788070b72305442f847716210c0e4038d208147053402780c31572059c181846715721cd45708aef12122404488890f1a3e095c37184910912120c40380a307ea10fc1fb8bcd157219a44758a011a62125430a8a550f4a10e454c40a38146276c59585890cf1028e2dc85a11a663054124859f1a2618741ab80a3000610ea371cab908ce21145e682ff13b61c4a21dc049057d10e63418696874f0e9c1dd839e86ff21dc38f8e288647201c24a414d970a2ae40b387350186119c595837f05ee242462d8911121e1b8c506874f16962d140a68aab0876211437286690871053655c816701860dfc3838ab902ce030c3718a0d0e9e0dfc62d88451c3e2d145a58467141a2cac55c8d1f1212243c48882f70e6a1f343e787c1029a10fc3348a01092a344c52a853f15322d4423b8a7f06dd053604d8259179a111c17f82cb059a263c0a68c13103a054c03187570ede1a5c018868306451c1e2338a0d15721d3c5a28b4b122210e2372ca4514fe387c5008807092a344c29f836f16a21f3a371cab902ce030c2338a0d0e9e2d145a5837f08ae2f3448886e30873276c4228a0d1656201c2dc8c151a7610e438346e381b209640a2815a86ff2cac55c81670e6a281a1a4c67d0691059e061816708ce2e120b3c0c302ce040c0d48249047a0592149cc571949098e166837e82cf030c081816718b62cac1318b85141a095c68f81650d0a20442a48a310a4a147453b86fb035616f431f8c151a762bec5648d13056227ac114813b052614e2370ceed00f5059e0618b8502ce0592360cd271a721b04562837c89e316f460a437d8da21c5c1be43818a5e2c92155c45704e1098e0618165170a098c0d5852484c72e14061846702ca1b8437286e30daa098a138c2491301098e0818b2b09f22b245068a711412347c0c183490a3a16f469d863f114e14bc2b0417d87c62f020b3c04f160606ac29240ff94be1462061c0c315763022063c8451135030e1c080ff018e20140be80c315761a143e188ad04e2098c3fb8a750ee62a0454185a081ff2aec6048b850702))) (q (q (ReplayFast.packedGroup 6 0x19c44228a4708e2278c48783ab0b12195c281852b0a622c44621885f03a61d9c35f872088e31fd4487891108e20b4c2c386a3156e3122238caa9141a2c2c3388845148e16244648aa9108a24442388a99092d2326540890f1886252c3b345878b0e2424304811f013613ac16588b1931e2fea2c3caa9141a2c2c3388845148e161c42f853113b6140a304c9030fea16246128608912f14ac56745878ce21f8c585858701ee03bc6f14091819e176404843c584da11ac1e2489590ce25b41a68cf486ff0dfc403896c91132e14161855e90b71cd45d644c1922a13023e5ca451556319211cc815100a08e23d1caab157211322e7caab0bd1172e50085cf0b96152451a476f969a330a3abcaa917e11d5662588a08d3f09246c9446d88c211b45c8465d91ca11ea310c3af089a2ae453745f98d0a29922cdc2c519f1163615d874919d915e65958afa8aeb0bdc16d8b0317051536472898a8a2f2e14162895c8993132411a44d797060b6c03644c9902a2fca260cb2917ca3104579423f8496263c11f40918d4e222203ec07d01211156118822503bd110e1248afc886f276c58a8aa70fda1d521d7cb8508ce0fac226435989aa328219ec549156e1232192cbb106b2167c40384a685372acc14d432393ea23da151c0ed01c6036c61b429f8afa333a14dc9ff0a2d0a1664e88a284a7217442d8bb0833308240cc423789ae12820cdc3c309e9066621b849c832f09644f9416b898213220acc5790b1a15d20abc19d04962a72057c8791161020e50983f709220fd424788eb015e066c041887b103a0b5c50782bd0f5213ec0cb8add00c60662041c0af010621dc057808307ee0fd44758b090922123c6198a750e6e01cc0ab82d715321ea439c8b2b0331055e05783f707ea23ac61983df108a2c242478a75076a267c1cc8a0114260aec0ab8a1f02b222a40168a670a9605ac5228a3f15560cca0abc48f143e055a0b5ca4f149212ea0acc84502b1055e05783f707ea23ac61983df108a2c242478a75076a267c0ac8a1307be2c2442280af07ee0fd44758c33091e29d43e182bb0732280439b83ad033612443d488a909f6299c57f854b16962d142b88811046e05ac3e58157146908de6bb8621148a28fc0b48aab064a0af20accaa902b2140a0cdc19b05a6185405783f707ea23ac2418491091e0f7c50988790106110c595869f04a5066e16980630c2902be1fb83f511d60f7c2418491091e284c5788ae1015e0b4c30a806304a502be57883f707ea23ac2488b110f52066c454823707ee0fd4475819b103a242405784ea846f08dc487891107be211458484830922284c555881f11ea036c5b1423784b208da129c8451612387c2a285f90eae167c43c88450f52201c2e78783119218ac3cf89ff050a094c0e7820f154e259c5c987a3177508de509848301aa03b422a868109b20c9432e86148337123c24883f707ea23ac58887a915c22bc403181998eae1a0c4038696832f2c245b64083891e12441fb83f511d6020c3d4819b076a0eac55f80730eae167c03f86b081070fdc1fa88eb0922123c04183f707ea0aec16988eb07be211458484830922123c509891112122bc458887f3121e2b8427583a70a9a0ed41d68a01078622a453387a90a9611ec0cb8895147a23d41078325067a114c6228322832f2c941928454810708dc1fb83f505760ed4475884501060eac1ef8b09075e0fdc1fa88eb0922284c01883b5108a267c5938b8b032e2aa42cd4197876a2114127824102c6279c0188845027e06445a980db010228f460b8431112e1124541804f01560c6c4cf829b059e0a7c0cc819681072b3c44d88a1155622a40168a6709220fd41ef83b507562afc03988451612267c509848301062534239423783362c9c125823683370e6c2e98bce82b32aa42988aa081072eec199876f010601ac60b81590892217c02780ab032e0a6c151819a979f0e6c1d18b4f1c290ede15e854303710b5650082d509750dee1bd8dc906860d1c6d18bcf1b950ce65c189dd076d083e0a4820e84c3098419c495581aa25523fdcb8313b61fea528c97714a1280e0d18a0287cb0fac65243cf879e0f92020c0110081132e06a84ca887f03e421f4b3190ee21ec1cc41a1834234c2036c06d1705207e22b881e8f2f0ae43cb4a0f941e2cc258bc7eb162d1d1e2dc87468a8f1ab42a349a5934a2e12549ccd71705115635584548d33247c54942f985f21a62371c7a10dc5059e55c81668f87243c3e1479f93c61e7a685c01b0032064a00ec01f003a064a497c91f125d2fb63198e168d53183c12e8d0a8ba32c345858ce516c915761cb887b170a0b2c16689970ba22d3c2a489f50ba615745f68b8300aa0b64354881c80ab2d3c4d8805498eb12045d845d1970a0b1416682cb072e21ec4cb8961156e15244fa8ae310ae34d440a85d1025230322e8c9f518ea12342e881809a6b265c11d4d3180fe1aa2692c5ed1abd0156250805497932e142af8bc9089d2e265418b8914ed19863308c169a0b283458588f0956318bc3188685172e2ac455a8a5e9a071a145cb4ce9941a2f9266dc87b189d32ce2cf84f68ce719cc3308968879b0f7c1e647c588b21f125e9c8e50ac126ae06c84bf17a63352216c3d7057e10b414b89aa994b133c2c74c9f8e562c2c57d4a9187ae0b145484c9d981e) (ReplayFast.packedGroup 6 0x2d3c57989af03e50c9610a8489044a08cc115889103e6280463b8575064a1a12457cb450562233446388cb117a29e454185f50c56183c0bf896a842b027c10a84fb03e608cc112822b1346284c5c2861511222cac57d88bd115d268e5c282c5196124c64ed884510e210ec49382ce842b07cc5008a13006608cc2ea87b705622d145c2809b058a112455582150fbe24c210acb8305b60852498c43b0f5b2c2442287ac842b08cc5c28b4f058a11240f98a01074202dc63b835b0152278c555809b0f6e1f043e4822b09ea00cc2ea8b83060a0c3c1b1843b0d8611542298607188a085456444fb89f608cc5c288f508ca157a27dcbf717090c3606a80ed09f60a8c192830f061a076a415c0f901ea34623ecca0d16d10bbe5c182ef10550fce1f989308fab0eac53a47978faa1f645d48ed885f70aec17d8bbc8f2b2adc6044511955a144221fc7e50b122c6421f45b191c623843cb85b10f29262e4e7887713ca268c4b5c4731aa2282a080c8411502040230dcba711ca14bc30d495d903a19a2047c08f014e0d6a43ec85d10f9242e6df8d848e7f05e42ca82bc8ce7035407180ed0e7e19ca481ca1307d62dd247bcab9179112765c88a8509390d561ad83551402212a0c1c183039e146247ac2c517090996132826d172122be4578679144e0a12448c1ab0e6a08f22d3c8770b4d13ce55c824c86db3844713404d9d9a1b9c6ca403f807e01341ab42799b92372c3858711172509ce3508a6483e723d45c288f717ee13cc4818ab911ee2e1447a8bf704660e14279890308ce22b42ea880b0a920604312836d0066242c0f9889104e609e466d895d142e084a4aeca4103aa084a481c2331206157a485c8ad17ee202c126893f12072e7416c821289e7165c27948f7965617541b68549101631444be8181172e19ec428864091eb215c1b648a59426111a441c3bf06be2ec2429c8510605209e4478972902f18546f447ab85b631d237bcbf7070901de75c8bc700ed0db62ea836d0ded1e663f68b4516711bde5098ab70d0a1bda33bc63f0ced1df616287c480ef3ddc76686e71db21f6c03b47738e6a2bea3a3cb2b0d351c165868ce506510f261e48b908d9b13345cc436d86da2adc2a484ba8b93036c5be8c6314810db65c28233058a157c2328b85046617a455582c50abe1c14366836d10161b3443b89cf086a2d3c2ea89c5123e22b419e805486db17245068c770baa0b6439f86ab06da1a045ec8bc10a2a2cd45298a810e8d17261a780330ee61754405897d07821f7c2e4830b05b60e841688c7705b60f040198231044a2ec418787690baa202c2a486408ee72a0c33d85148ed32834420836b1982036c62a430b941a2e0c58488450eca2c444938c7a858331dc1e0809b013e00cc5e0837305820aa41d08bb1016e0c2c05380a90532229419c47478b3e366a382c233058a07b2366c9630d991bde59588070cba29ea2f0c5e11a411bd64858d1c8d9b1b3449f887b15c51b362ea88070cba28345958b748cbb2a0432e46c39a0a18bc33b465d95063482205ca0d081509d629f865c80d7214c65b827506d1016602c806b028919de3f288ea85030a0414245e190820a12285c7050c2110065068da0870b2e1423282c50abd039e073888286db19dc37b414f8c6a27a43134101948a30bc52040d18ce21b32046c54b0c4901de776881680eb100420381da80a703640114039966a30b2010c08d00420aea012c0250e9100ce0198b8507c20f8c5e04033945208cc11880330f921f343e087d1170a2e74068875b0d0e0b645c2845711921d0c213824d104e2cac080877d0f0a11d43b482bc806700cc39a8746806728a401980cd11ed00ce11986c3119208c451480750066026c1c285d5044a008c0a288f710f60b64676868700a6202c4d88549029e2c4437786f50de2142c3d9870f00e6333c317836c806700e40194075858a2e1201cc09b0fca28a41c8871f070a08cc11885d5044a1dcc03a80390b12257201cc06d0f36034401c40759452027440e8b848073350c3a386c30bc100ce04d809d1452008411982310baa089439a80330462026c51482330baa089401c807504621f0c39a8a29044a1ecc5c287d1173a335416c80730f320af203ac95d00e6316447b4039897e08c45148385072208cc112806d0f3600e43f58b8505560b2c36180d919aa1eac0358c07057d00e639a8a29046608c411280390ad62e145ce80d1019232ec3a386c3004500e639a8a2910f6175447a403397061dcc01980d1120500ce0ed804700e601d44ae80770fd600e45c28b9d0d862d740198b168ee72c34257877292bb31a467b86c3150d240e40e8b8491ef027440e8b8491eb283c66848eb8b06333a464cab908991da642b8768820333b40808b2b180112b625682df09a2127a3e2c3c10fbd1e6e5c182db0f351bce3ce88ce81bf33dc634813e8193032406f446d95722f220f9c1f30de5085e40585d313ed084e15e8a990a8d084610b8213042e0844236421388da084c15f461b989622720c8c2590c3625ac0c847678d4634fa08ec4d502390ece1d987c48d7f28044fa839e8cb319644f78656827b32244518aab0279196e16f848106b911a626684688b0f1e140c1877c8a63174c4fa81808a57092409e451f90f6111a238c2231132147c32d41d3970a18245548a0d1616)) (q (ReplayFast.packedGroup 6 0x42419e81b5102a1492090c1d7103e111a084c8110ea502860508b84818f092427040a196222bbc62d8911121e02840638111102a36da063c4270a8a0fac2da8a5d14520802050c3e71622044c5708aef15e2243c094811116220b4c4848aef18b60bdc1e0859b058a1d541d080a1013a278c30a85e91556115c19a89310a52211412e80c716de2914090810905f611c411e88fd07d104a609482690222059c40a8db682cf0444464844b10f6098c68d89db0a5216d45b7844d02ce211c43f83488897044422342018a8a0fac54c88f70401109e2a283eb022221ec13189db0a5216d45928b6f16b6080455c844c8403276c2948b25108a198464a820108e50fa640a844a87cf2c445708aef18b6243c5c283e707d604440da8129088e1134165842716c10f9e60885b5156e0fa443d89db0a522dbc61e83e687d316d455b83e907ea0fdc6ef88110c590fa60948111088d0f9e4228c95171211ca094caab108a1b4a089c11315c22bbc5788911121e0bdc332812915d62444487888f12e504a60948c8b1709044e089887b1435044e5778911121e0f9c44781130d7a2e1440f8269088d0f9e588890f0a8a16d40574129813606a404f82d91782027405083e716b60fa434189130eba04a40898b8508ae2692094c53318da197c265852d0c7e20545c281291b321dd2296cc6d14de1a44690852d1a8222dc45386c91281244e35187948ebb2ae447f8b9d17090ff61fe837c8c872384321875c8d5f1abc48948cf80de12c40d68b64910301bc5b2475585e6287a022c08305e630f42828881094a011408386c5984e2c945d245f98d2e1e920e2c0db020e05ec3628457174905fe0bf81c50f051636239875512d504f64bb813c8a7b2adc40285f885d32adc6f241b39152163200fc01f0a7901e63e182bc80c3018403c82e903662eda455c4730b62233a094c11f02521e52098c835089e22ac55c8130928f2c6469e43238ba62d3c19149458782177247ac457020e1d0a466cb0b141a34141678c4b12990d962998b3a840f1c7c403886680fb081c1b2807c9197249c24c41d38e4a074c58148af8d0a308a44fc4b1113b0fac24f448b8d5626ca1eac84914c50bee43b81b5102206ec0de848b03560f044a38685013e0f545f182fa8e7b1cf468e48818e62199415e487f93b62e9a3fbca25145a227a3f6caa912ad1ece43d82c50f5b11cc23d8ab70a8221ba330cb85020e0eba061c5b101861372276ca830cc1096e25e825b075213b23b4c10718c11bce5848e1e8ddf02243fb46cd940227d41d0461187d6184233cc3f71a21196e3a4891285bb0b2c16e40eb932e03ac15d462d92fa15240c0885f0aca100433d8a588c2306a42bb460f94c2184218fc87b058a0c7a2eac667110115e679289951e4d15de16f86cc8a7b006c153865a89f7115c06c81db00e61aa2231c45f176901060d381a5012e0aec161802d008111764c787a4864b21fc4d8431390220c4a18ac1110ab50c4e2a489f50c590c466da870112150c2e49e8d888157181c5c8844d01562e92160c2491b4d0a3e4f18944846711742318b9082b3247c0ac405981a601640f0422b81de14bc238889902661bc2044c1f314022e1416280890fbe13ec11981ed0af2202c04d82250456175450683110baa00cc27d809b011208cc2f48b85155607cc5008c77058a1f7c27a84590abe117c23581ed101608c411282c10f8e1ecc35686ab08760c2c16d828f178234440658687062603d407b862f064a333c1de88830aee26bc43e431390be231c28a42c1813615e404485d5006608cc2f48b85155607cc5008c77058a1f7c27a84590abe117c23581ed101608c411282c105b60a3c5e08d110d0e0932160c033141a07cc5008b85058a02243ef823303da17a4555857904622e0c5848845124e0b0440582d91a221a1c6d786ef0a7a0c2a160c2c110ee26bc64b860486230c443428b2b11221ecc21d8690851f0aa41478bb111060c4c18a8d808af302244b144f594c61b0a22ac52711390d166f98c7f08750c3604782be811307cc27d8b2b01122ae434288c714e1022604e8088842b1f843f68b9283e322442bc4089868a23d45aa8a1309f607cc04487ed0fc234bc33c408983e628043ef823303e2085404484fb0462089411585d5170a284c04f8bc10c2a0144186434583e208540448b8317822e141fb8712861b22445958afb16022c1462a8ab1195107c610a808914262f040288b2b04662d3c5c282c51962112404d8b4503e60ac43db87c10f92217427d8033140208c4112822b0baa11541198b85058a32c404d84fb006607cc5008231044a17541a283a113c6217421d86c303e201cc667830c83e31da40f181f10de60b3c3d086b888ab13d43ef843b0f5a1b0c5c182db07420ef405b8455150619f4539445588aa2a045ba44558876114c192433590823302192c63f059e183c03981c502fe078c6228864861b17d45ba4215942613ec0f98a010466175410a8b35064a0cd4465809b100e0c343db8b85058a0e8465889e3115d0c36465880718ee08541928335044a08cc115889109122cd450981f3140208c464f864915f600e45c1830d00a2315418788f507410c365e0802100020e84186830f0b2e11540f884f8861b2e0c47a8685115a0e8418682129197085459a8225046608ac44884891426) (ReplayFast.packedGroup 6 0x155426083810fca1cac12486ef13c616e4088845705a600ac61c88f91016043c0cd82370afa194406f860a83371f94395880b021e334425082370bb220cc4a88650831b265c3a486af0c0500de4a7863d1356067413884bf031a00dc03984fb000a17b448d85730c5e33bc16740df8a6a2d4a058c19901120b145c18b2100122834088845701b20e7406f819d187a0924120813f004616e429a80b105e20bd4584819b0f1202b40d981e50e35066e0cd819901120b145c18b21187a00245068b090aae2ca459a8457033a0444124824101b2008c59f839d0782079c2fd82a706a60dc43b0857b0afe20e4084821283371c6c039860b0f6e1ebc57a40b18a6a0924044839d164228341e0874b0dde0e640588b09033a191c5f287af098a01cc38d8cc9054e07a206fc2c5033202245c1839d16420024506811108ae0f043958b0f1032066c22b8009022206640448b83058a2c843f2858901b20bcc17a8a0907ce1f3c124878901bd066e3a58af5009e19e20ccc111033209242ad41998222027c04e83e681af2e0c4888dda80fb134c136846b033500260048a9b1705002612a8be90012359459384bf033a0e0416d845707820b141f18749178200ac2aa83a3090e16ec4f183a9074a14cc5c3860b0c6e01cc03e844908d6117c62281dd03be035c12184810331095622b8be91aca2c9c2f44199857e131c0cc400987020b6c5f483c1058a1fd42d48a1307ae0f8c5e085550746278c29986950e922c9c16985bb0b9a2e1c2be85330632125c2b984a10bb20af4419863f0cf600245528a891136095428a45a987021fd45f48457058a1f142998447164e2ddc03984c4801319ec2d48a7700122a3452f469596ee01cc262402b824e00aa0dac1b50bf91a3e6b68a8f08c519e61ef84508ce71aac638456f970a20742b74663970a20745144661805e0afa32dc23d1a5a147222ac47308aa185a225c44b1b0a32f45e885108233046412588928ca702cc2dc863719e1190e36881931ad118b66d88c8709c218ae2d585a28c4b0eac411462193a236122f6c3c100360a9c3d545cd8756278c52645218bda148457d45cb9612001c5b644cf899e068c44f45b58f3a1a722d1ce051ad10ae654c8868856f383437242b5965e2e0a159cb4b056e0ad415982b90a421f6207ec0fd1b0a32f45e88dd48b17059c6df8cbd0622368c6ea429385262e0a2bac4631ada368c3804293908a2c64149890c82d71eec0b5406582ce01922b3ceef198d151e7778ce680f73bbc03d453d9dda339a296cbeb1db513ce5e3879689db2f1c76d43d19c4a0f42270ce251aa90dee1bd8dfc89970dec6ff400b86f6002a1a1c3431bf912de1a18dfe894f0d0c00544a595861ad2245cac30d75118e5618dfa88972ab42d14417955a105a07ec0fd0b45109e3b78b8288130f042e543e98d4214f2087c727091503ae08780ea87cf196c5c242a381aa0a8a1e7c58b17090ede0bc83b684c30f3c13043d981da2552089c61502250ece4a38b82875f23d45c243138b760c4a1c0c2c516a90d262318b84868b043433c43418d662e1219ec769170905662e68158866b119c279431596121c120ccc4b703310c2e179857484bf097c1d9409181aa024217dc3d914050bb639c84ca85ab152c40a862484c7244439e421f902a167c315419f942e19ca073c19f01cd083655c82d4840321d450741e190f2151a0eac6371785034635089f901a106265068808830f2834614416b8f7a05aa0bac24f062905ae185834082cf03f420b41319c0a1c5c1b641218e3e038c35286630995044e5098746814305ec0a281470a6a2c9204acd6f030e06246c7404588420d42003c0071622028435687d0800f0bdc480890915e22bbc57081130142001c02288070d06161c3c28b8501aa316c0848107012a0ebc2b4824902422e1408380d907be0bfc4ed8473108a2942090c1671582124445a8130812b207c5558457041a1d944ed8381059d01164038683094e167c3c28b8505b203541278109020e011440f845908a6036c0eb809b0d1e0e9c0d4844302422522022cb850106041c3aa8587075e111c22682ff119218843488569103a11840518e2114aa21744728095108e1e7c35f8351074e32241d6817502d5001e16c80a102262bbc4848c5b1222243c17b8045000e0422022cb8501420a6c40384d10b722bbc5758c5b05ee068c61e84ed086e059c022889d182a07520b3caeb0142244457780d50d06042421b8845170a041c14d85b90226316c1d781670ace075442f848305fe21fa0eac0a1053616e45708aef15d6316c0f080f30862075456041e189da11cc21b89db0c7e1d34167891b087601cc49487e1137e305c6978db882cf211470f89db0b0a21c45b78bed0a6a1d1463789eb0c8501164ed8aab08122c943b285f5068a14bc47089eb05da0b3a003cb85187a041c14d842f108a2074041895d1c3e111c627850507760f0c22c84091922129453f80450156001c34a41098d560422090c4a5043e0782084c80b067902865c280a105b204245ce8c8a8213028408481210206044c57784470206207c06d89db164a14d412481a90a4a051c0a988fe82530c7444a412185b20fd45e08c8a8213028416c8aef15e22e14088854902120fac6458b9d0242141c329410999162adc08882d9013a027c5ce86150242))))) (q (q (q (ReplayFast.packedGroup 6 0x123c1fb83df07ea12442a4828f0b162f041bf882102e20614496437f851e1f945c2858b040203141fb83f51782047c1ef8549091e16e4312850108e60dfc500854f0f3e2cc440e843b0b1a0b5c42f852916fd0dfe205830308f62ae443d83da851f1f945a78b0b0b721cac6e1891f123a33420c2c87b1402081c0c2427d90f611ea0c2c47b04ea2c2c42f856708e5056e5a787e30fba1a9c0c240c5818a056c5548a0d18f229fc53e827d161620f42dc8533018a2aa42f68b0b0e5619c43f1860311ca0a3a14fc121030a0af42ee8a0102f2201c2ca428f90060c0a135c6cd03e5039e555844c818b2e1408f80c504d6039c1b88b8481cf218407340c58e560dfc5c285b902b6047c185828f018a026c14f887b19b621d443c895b17061b242ec429f81360a6c4038207141a1cac3b482750fae27ac2ee8b83098a21143798b4512ce2b22062c15b040e14044038a0d170a16e408f80c510f6336c27a81011a661f7a062cda3068e34e407e84b702621c5c7028ac51a4e118c70686e5170a047c0ad85b906fe1cac185828f094e1efc75c87d3040e14044038a0d16163cdc78a852114021abc4ed879f0fbe2e0c7828b9d0ab21da407980030b42167c0628b850b72047c0ad872b040e201c1bf830b051e1da4318829f0a022c2c50686af0a4228043ef879f173a0b641008212818b08c47e48677018a1dda073ca0d16162e142dc815b023e189428080e719b6040427a863f110a0a7c30040e782b618942808a0d16162e142dc811f0a421abc50089db0fbe2e0c16d879f01ce2e723b4cb2b112a1e8c68246af8c3625ac62586ae851f02242e78a1f051e13d2361c68509b20cdc54c458b8112166a1bfc37f13ea07cc59f452184ea189436185010b150dfe3958b8510ee056c08f820716561da4226837f170a047c0ad85b9157a2e0c10385cf1a0a0e0461c437f95561dbc682415b8a422e1408f815b04d621820adc37f170614845c2811f0eea115c1d7815b014610445d2437f970a0dfc1358521023e21821bfcb85023e1eac22b88c916561c7c290803305fe1ebc595871f06fd1ebe2ee87d7100e22523d5c52107022e123cbc5c713ea102a290c52100662cfa290cb850a42115c41a4521970a0b1443d871f061600cc5958ab70c4a201c50288951c421e7c30d431985362d3c3958319171e238447184d30c6628742904793969e171c395891f123a201c474436990a2237c1b4478f929616b22e1ceb91d9a1b9c2e14787921a243c33982128eeb0484364873100f11dbe4fa82748ed32ae4237837e809b3b04026476193c621d4483475d8c5e087a3aac6250a0211cc2dc87e50b12276c5b9813909ea222c55b8cf48b5f2e14083846f058a1df42d7474d8d0a2b0221fc7e50b12276c21f8bde8c4b16e407a862481bf3c543da80df1e39151e78a87ef0fce3c742ac8f030959037e29e80df0a8d1c0e32785790e05192e6a5864b1a911d1e69789de8e7b11cc65c82ce8e071c0c5b346b59d9a383c35a4729986a2342393c47b11ae1c6e5008bee8e0b201c39f410585a604140168c8116211b2648887288d7b386c3ce8e188d7703bc0788cfe8d6b1b9c6e8460d970a119c1eb83ae8aaf2cac2ab43db8abe32c42228a13020106d640d88ca830b0f6c3064133836a0612091c13302462262359c78f0f0d1abe4a6847311e22adc66d8cf48987130c24f46278c72189a352c85f1422175234ecaa90d8516ce54c85b305791a4e1e086928d2b2cac44a4693858a1552347c25702022aac473468d9b620f6233cc9cf051d19de7cf837100ed140607885008c4336fc3104651944628ac1424647940232b2312c0f70ced180e4a586028c1b12845858dc2879b0b141e64371858a0dc2301c68d059d17ee67e85468bdb1f945a28b0716710c464f183ab0621176642287fc895b3b0425645cb9ada36c22d7ccb109e916a653e88490c1912b6296818c83630b6c0d841b7970a0f7c0db857e836305c4431805b036220720dbc1b70959162e3d1886e8aff2e141ef8a208acf19bc60b4557941a327a28ac0f101ea140607c88cc89f738c404444d3939e12842d344c790162d1a262ca0d0b961c4a260c19908bd121e324800715fd117e6da8d391a4e2b142cc81dc87b316ac64343a39be218b2086cb850026003c08683e6853f1f9414f439d826237c449e4371970a11bc5e440d581c6035443583d886a7115c1a943578c4a2e0a1a9c115153d0c461b285ae85e3161c5604235902a201c11a420180020d4c10081bb037a2f0440e854f0621080617883eb0402001c5cd8b8286a7133417843118a922adc42b84ba861f2cac28042f190ae0a9a170c07317750a9e59588ae84e30b846424255958a122a121c5b90c8108de4ed8abe83d3115c01141dd9a721e4c34741b59e2a1a4a03dc6e101be01ea0cdc44b0622368a0cccdb50b1506366e8856701bf2ea476a40538492014a058c073176501f60888249048100de03f82e116590026162845700fa00240888a91141a066405882db070216e437789e307520e941248037049202c41c082c503320b6c37783c101121d2c00485b90aaa06d45f48a0d022201f422b872b0fca130406f83a50752278c16d83c100fe2ddc0308695061e14d45d8835716a6050415384c71999037e0c680b1036a0b141e0819901120b6c3a58009141a) (q (ReplayFast.packedGroup 6 0xbb47cb8f9f082a103c17e8f9506123e1c11b8f8507d637a20f2c2db0b7a05140888c2b17ee13545ce8bc1055a0d541b1835f0c0e08cc228418b9e6e02947bb8f051a4e105c6f88343033624f47188d890b8605ac1d98553170637e46da8d391b8e2b1478a85990ab20a7c2ca89650aa201345eb8f091e3214347bc82ed1f3e17cc1648f970b4102960528b848237191424540a58222115c5c184bf16ae092455b80a510f60bfc45289a502b61d2432d809f102a0d2c2d781ab16561a1434885b30b5a0aaa052c111049203645c185b303d2029412480d9022216cc15581e9156e2e0c3ca86850a92204437885ad1056062c39e82e3182a1644216811b09b502960888457097e2d5c12480d9033a35ac629855b03ca32fc04f82970e9206cc20982e50596029441445d58c5e333a2e6c4bf16ae198a1a5c2490695171e55b830e8b830f642ca45b38d0a2adc2a4881109bd16be25f819d16ae0b020d8c00d001e20740d845ad8a821ec22d0c415081e0bf47ca83091f0e08dc3088f848b2b38147068c87105a18b20cdc4170335159e5eb840d06322efc1a2c25b1f2e0d14184453d941a121a29bcf030b85020e4fd8082890f2c3c3928b2b090d14ae7668eb9194e01342804521846e0c2228dc5c312c9091e1238cd28a033b042a380df06e113d63cf8274894f026c0288103018d129650089f50bb9123e4fa85bb1a4104a613a81291c41118e55c83da878f33147cb84150fd214342a88f7906323e1c1e3444d90021daa21fca7f14fa10fc5e6436f86de0b3a21fc5910c4d10f6373853c88371b9c370406593a201921a3c813068d102e4ee839a880f08dc18443ff9ef20ae21d9cecd0dce1f6a1bfcf9706890dc62a88bd706a72034662834784b63e5c1848345882a08da18cc3ff101d0bb61ff8f8a85932e0440742b997023e2a15bcf1f1e610a7e78e87ee851f3c747984287894e1efa13ec4a70f79002e00587bc84b73f2436742539f921cea11bcfc90db502ae0558b84844b2634393420796f61ca2068c7e301a107ce0078d8281cb039415c41d186e22e120e2c46b143106c61a98b84835b17044974185846e2e0a087c80b021d038e07180ed0ecd00ae164802a82b72a7c5c24159818a12920a2c45904b504e60d6834482431cbc0ac411981c60bb2082c11111810316225846280bb017415d406580ca3612048c9e3112d013675c804c8107153442740779036338a02dc9fb11b10146004880713f6152451b40379426157a019c9cf12d500867028717056d00260048b830d921e1a004cb8500660084004809b0b7203141eb83ed07de177456b8a01100e295c28087b2806716e402d8b85018a002402887c10f9a0f5c0198bf7041a0fbc1f6862505b616e420d841916561c84280847300ee152401b40778ad615241098ab70d86345202dcb83121a24445c18589170a031400483d71616284c312843913b60ecc15a843f0506175201bc03706aa278c1b38a6306d22332028c0c5170a00241f5855680672e14062800907d6284c5858c2880432e1400480c50b721cac5a78859123e1f9448e8cd0801300245c18b8500420144062808300662c3c50988451c3e16e4587872b1656201c364874f10120c2c3e68b4b168a243c50f87210d0a2f6c54c8537156e1a2c2d68d12806700245c1877500662e14062800917062c3c028829b049e0f845fe80830e56284c59588070d921d3c40487cd168a2adc3428549020a1bec67581c5050e1ae461f8a990d15014602880090b722e0c2c487e50872276c6678237076604e458881d10d4901460048b830c1200245c180d90b7203145c28bfd0b121f9467b852a80672e1408f8a94804300245c18b0f018a284c4848c46801303145098b85004200242a480330042056a019c03301361d5c41d8731053d00ce1068671161616e434e87570c4a2aa460b85ed0a6613d4280847314fa29fc442880308f500260628b850012014401983e100b60462028cb85001203141f183e100661cac5098b2b00a2008409080c5170a0f7c3f18a13169e2c6c48f891d0bb6223c42d4051841a2b5c2ee887b140209d44038c1f196900265c280c507c60f845fe803300421cac509811f0a920144004807705b61cc401b85cd13c601cc2be851b16ee20741cc88e7140212ec42888570c7e0af4447865e806f13ac166881d132e00da03bc021018a2e141ef854900a200244fa85c710ee024418c847a80a3152401980210e562e14595812100a2083416d8533040e16e44038731140a0d3403b85cd13c615f453185b280ef13ac35f827c80a300840628b8507be284c5a78793163500865c2828f030a01dc0d882db0b720314509811f0c4a0d1c0f98a0106fe2e1403b834703e6280404e822505b6031408f843d004201440a2817304a60a9a1bfccad14c61a3c4664347967e01da106c0890d25061603b8033167d01de14782db170a1cac1038807140a01dc4968171143e280443d84730a9211ea03bc28f1e6e06147e485b913a2368c2ac80770a921cac4038a05040e0a3c16d8b85030a16e4062811f00662ff434984730aae083443d847b0f3e101c2c685350a5501de7cf83471a4e112c25b81311c0a129c38b87bf1e2a3ae42d787d30eaa3c1403b86e51c1a32ac6b6420d8e961114500885304190a3e0c28b4f0aad06160628a13170a) (ReplayFast.packedGroup 6 0xdde0818377018e2054278442d8b7210b2228c63107a110f64fd81f5086f18c46ce442d900e3052209cbe917821a4a0aec11f0492196c22b834b013e1d240d9815d0e850f4629f8bd2878f21ec43b839887670b142aa41478492040c0a3437f8876246c12e837e871f246c16742bf97060b6c25f806d0f360afa1bfc073134d0d7612e81da86b327c448a88c286ab33147cb8c190dd9045e78c86e71ac104266f88108809737c407e8df9022e05643168c870096337a084cdb10211046e07e8df91a4e383464384e10d7a046a1a9cf19078d0d1639a88050ea50c5e1a1827c8603276c2c2862f0d510bf659382c308890bee3878d5c85db0f5c23282c517910ba66f889cd1a52190c35e8bdd16d50b96075801306b10426372862b07a101665a284368047008c5c2805905ca098c100810905d10b9602c80230e6a2c0c487891102120ba20f2c5350b1901e6456807883af0bec1808b851856115c646881d02b505ae3e1821280472e1402c8d27082e37c41a1819b1c6205ac49e8d890766079478185531d9a37e46da8111004603c407986bb0c9626dc7cf82dd1f0a2ccc55b85f30d0a3c543ca8d391022098c2d98599091e16b46d1862d1e6e0aac1fe8e0f0d6a3ddc761829f1daa33f406f837104d2075c17f89db0c350b7608889db0a5e186c592887b02b5008e088824903ca01640d887951b8e098c16081d702b60b341658c0d131e2fdc5ce838b07221d0c61587150196380c051841f0846008c0478c7c83af21144ed8b091556115c369881b103e075c54c8b1111950b064088ab7141a2cac6898c150b2216f42db855b09b501e655b848d00f10ab655b868509bd098634282578bea159212ac67b130907d622d87fa83cb01145c2413f86120bb41bf4053914e0892022c04500a606741a585250b7a15c440a8a0d156e2cac15381ff03fa1c6c69d4053882e37c41a1819b127a38c46c48ecd1d72329c0b583b30dce1b8402c804513b62adc7c28df91b6a2cac34281b1166628342f98401108a0a9c6d18a771a3e044412485110b2a0134408848f1e6e3e7c0238f770a02322c2de8d3b182a22dc30d8b96808f115c06c8a25027e14d428140458c22156469384171be20d0c0cd8e3102d624f46c483b300b23b346fc8db51d721b9c65386e103ca06c46d181110492144469c8549158a27d42dd829705b6011c0268f77087a1fa402284d51856156c629855d00a60e3c40a82ad171a212c18b835c808b3ae46938df1033637e469c8db500b206c46d185111c622b1414b8ec1009a3e7c4fa854913b621dc30d8417068624f46c48ecd194e38146e388d310220c4c0528f1501be167c53683f904aa1d6470e81f506a60e5c1c7804484ab36d416041e58ae20444124854904aa06746298d090ab6205413681e484ab01640238f771a4e105c6f88343033624f47188d891d9a3ae465385711bf206c469c8db51b46144456282971d82013406f816b07661b9c37085591e2a1f9c79b8bd7081a1844702881106aa09542de8c151f3e08cc2868f1905ca3c2a12ac1b104c620440238111108a2c2416d89db0696069c0d2881d09d6155418d8513171a028c2c88c0d19620b4c281881b0a5e217c5224047808e06c64228aa91301016602c8b84814b349c12a405593ea21dc02a4059814a01640f0810909a5062e55b879680c32aac0ad404787ae011c0d285cc80b3029402c8a0d156e0a9c12b8b2b10ae347c2dc8cf30a92381c5fc40599706029402c83e50689016602c8e05185616ac6da8d271a722b1405288050b72152452e8b830ab215c478a8f05082e37c41a1819b127a09f475c87d31d9a1b9c3ed85530fce0b6c79b82490222067431e8061097e0b745ab81b101d501867bb85510b66368c0ac86e50b8625945eb818b0a1a3c64784804d04c237246858cfb1a9e001403082fd197510167bb837086ab35a4547848a868b08042b588ad0f290bf640e812f02b501666f88d27033637e47068d39158a029440285b90a9229745c185590ae23c547828417068624f413e8eb90fa63b3437387db0aa61f9c7cf8f370b66368c24583d10b8625945eb840d00b201347848f190a1a08cc7bb82dd0362263c02342e58eb20b0636085230da101666f88db51842148c13040478222092425f845700b2011a0d0ca0d156e20445958d3a80a706745e081a0808f044412480d900a6011c216418b9f3e2e141198f79099e0bb47c2818b0be6332a0d0c1a105810a5e2ca85c10d1a2a3c0ac40a5814a2e120c5c5f3059102965c1818b139e21dc30d80a5033a15242dd89f5022214941a58d09102a09b44fb81810a92371c3bd877903ca2b02119cf7905da0a5a052c18b10ee273c30d80a51eee3c1420b8df10686066c49e8e311b12170c0b583b30aa62e0c4698dc70a9227d418988110b3e3c5416d8a6d0e3a156414f896507f20444119804d1e123c642028f9f03ea027c1c78397008a0d4c25881a90c2a15dc24f8507166a340a022cf8517ee2b8c5e4885d008907d60888d37156e2b240fa873c852f17cc1648344846737c40cd8df91c0a38346da8595190e14444c58aa91b45062e0c58b83158a34e42d58f37014a3ddc7828d27082e37c41a1819b127a38c46c485c302d60ecc2a98dc71e2a156414f89650aa22f5c2f985b30592368c0ac8c87009a3c2478c850d1ef2))) (q (ReplayFast.packedGroup 6 0x15da00fcb83108a276c3698b091706211400381b48007007c0018045170a008c08381b113b621142dc8a0d16120164100829b04c62cac45687d104920af4341847702322a0453e8a7f008e288c49885030fc2085429784dd1a5e2664560406793b616e42bc864f0dba1c0c10a8a5f089a10ec2e285ee809f1e744e3401f970a0b140018845008a16e45068b09003e04cc039804f020e074423783cd09061f2c6588a8119220d74498404f803e04cc0398003000e276c4228b0901ae267c7818b85058a2b147cf80451d72349c20b8df1062e0d0c6da819b127a1f4c0338f1505e60f0402780450006276c00385a6809f3cdc2cd84fb153636246d184f30a22154c07f8c3d09a23ddc0278483177634e46b982050516353c76084ad07fa14b46e280df1e122f5c78c805316d6067c0b5404f89a22a6c1d080071792141402784ab011e0a6415083b9067202a4168835a81ff283459580d480cf202c00389db108a2c242bd8059141a16e45c28b2900d625fc03383df0de609dc215873319de240c55a895f12b203fa033c00713b62114584857b12fe25ec5948a0d0b722f24236848f03ea0dfc21d86f3042a2d2c3a8401f8006011400f80450006276c00385a6803f2e1416282e7077a05142588007141a276c00f880b170a0b145848007141a276c42285b9165237ac035806707be09dc39982cf148a33bc555810480cf37a4033401f87820e8454d832106362eec17c804f1792122400f83070412080c03f81e7115207141a48b9080cf1cd447d40538be63e146628f970fd214342a88319026d000e0018b8500ce0fd41fb805300463782001cb85008a16e45c1806709121df41e082e709622cac09c80030d0a10b45604139808a1cd45958b8300ce014c40385b90b3a053c50984b10d0a01ac13b8c4d04162eec03985651506217c31f8183199e27f463f4053808a04e40338b8309122cac2dc86b10a9222bc55b81a10b3e22dc02941499506343a06ac42d100e16e434281e1115e2adc19b856510ae37dc69d82131756239445b865101a904e65c2877d1706019c50980450912007a001c0030876246c12e807317762d342138d730619007e39a8b2b0782201c25885b911f61ac4564859f0b221ee400f8b7910be000c48d821905c1019e5c18de91706011439a880717362cd45c2814505ce12c42dc814910f60b14011829b020e30540ed89e313c2303c0f686870cfa04e4239881d00ce0bbc5dd832d108e0d9c1af8361050a0da407382cf000608420a4c045100e2e0c5068b9b166a0b9c2dc8b8517922ae40a480230536100468f81071a66313c6568c151a76344c4b589eb087622dc63f8a7883db28342b282f10f0a10fc697822908a1076e506861b05e2344c33e87a3141505265e48ab90e6a201c5068b8503a21df41a2856b0d0a04444568a770d22313c41d822a82672e0c0038184824720143428ab70d2103d637e866d0d42188a058c8770b1901ee5628d391a4e37e403284c0808b2e14645811104d20274022838506ca008a022c045165603d2022c249008a2e0c003818500e6269c7bb8b0913b621142bd8c5d170a09a47188d27082e37c41a180b11b46112c49e8d891d7234e45628cab05163c0c2568317070613cc760852d00f6322c2de81110a4a3e7c67f8133141a269c40a8b85058a173c2f483490abe29146608c9108b211ac42f863f03b6078c13b8123043e11fc242807106ea2dea099cecd009a127c7848f37087a3c542a380df0aa22f5c78c82491c623e142f9880d198a0adc7cb86f9081e323c2468f790a1a0ba45b586191c09011669384171be20c5c75c8e3107060d0c0588da3089624f46c484f3170a34e45628cab05163b04296807b191616f4292881502223e7c12484b1097e3e142f98269013a0b9c5cd8a0d166a03d402284bf170a09a45cd8b3501ea283417384b1191616f429288150222092464c81d1058a173c0f6877d1bd21a142b282970006246c1158073108e21142134045808a013455789d102ba38147bb8377091611cc1b58f150a8e037c1fc880d093e3cdc5eb8cc51f2e103c2468f79190604cc4ed875906fa362c15382c10342039c45b8148893f21dc1cb8c4f00650dae4598bf313f61e8c45f85e0852f1a1459a8d230ad60b3c348859114ba1ce456c84e30a8629a43d080db175d0526001891b124205240398847084d0a2e6d180c51be20a5a09bc40f1ef21232058c0b1097e06c45c140b1899e2e14645809d04d22aa429985bd0a4a20545cd8a0d166a03d414586cb0d8e02c42fb849f008a1144678815d0b2223b2058cb8504d22e6c59a80f505161b1c3658a0d09622aa42998c8b0b7a134c5548b850222092464c85e906d604dc31f80b103b5134e022850308a221041bb82ce899f06c45c144bf970a18421b2c3f30add03d607880f50cfa2b02145c28b170a09a45cd8b35141a12c464585bd0492036c0ed8073199e18c4317885f0aca1a12145cb85141a0b9c2588c8b013a2aa429985bd0a4a2054124836513c2275c24f804506ee05741b5863f1a420b3c30989ff08a2178c423828a86cb2aa4299843b0c160d94167807319aa0daa0aecb850cd6057224fc77d1709123e55c8cee87670fd41fb8bc1076512367c285f313d90d564f489710a722dd215bcf19056e37b41aa418d89da063222dc87b127d) (q (ReplayFast.packedGroup 6 0x1a5466d88f081ff105c0cd845f096e1ba40108b9f01fd01665c287250efa014c2de805881ff3ae47668ca71eee1b9c38b84171c0a0a1c1c184f30dc2353429540bd81fe15c405e8b851426044c2de8bf70a4a1c942e381ff03fa0c2c5b881a082270d2c5c2406b80d618fc3be8a63059e164c47c85190fe21fe44fe835481ff2e14162877d00a616f45fb8a630222031e59586850232030607b8044817b1c945c28a13017a16f404f809d17ee044c595881103422adc5648685056227ac3c58a770d2214e41488a62817b0d2c5c240738dc2016e7bb8f850be614aa02ccb2b170a0b145318c7310221a14088805880a70f04162869307320bdc48640458e4a02f2001c0c100b6000c029804500e6175c57381d70cf60de2039c00916962b9c56e8b85187a01ca060c0030a2a016a041c685156e1bea039c71f100a01cc17984af08d101ce09185b90d721a1455b852f0a821e443c5856502561bc414488490c1d016e5c2800300a61f94022807300b6136455b8add0b72080420082130afa18fc667405b8006016c5c283e5018101ce0298045170a2d3c2c5405b80e6014c001871f008a201402d8685156e2d2c5738add168a2b241308a770f221e2c2d4405b80b62e141f5857680e716e4029405b80060302029c0030182014c5c2805b013e027440b405b99162e12029c003021e2e14022800300a6016c43d807307be28a2039c59d15d61c8c56e8ae715da2b54088813713f62a643338c1710be18c407f405b80a6000c0228b8515ba2bb40888137018e1df44fd854908e6020c24d805b0a5e18c41e8897509f9014e0018045170a0444029887b0afe030416f8ad515da2b7409b8aeb0e462b9c54c8667182e217c318853f00e616f4531864716a101ce6458b8480a7000c0228aed15ba2e14088813715ce0bcc06389db13c6278460789d70efa11cc02986310a7e01cc22b8b5b0afe2694166815f04ea02744ff81b30d0e159409c88110f0901ce3188b83170a04440228add15ce2bb456a80030c2214941348c8b102a16f413a89ff03da01cc62786871c062e72039cb8309620bcc142884714b601cc3098a4b0ebe34bc52140539e2a031c4ed8b830ab23c147188eb900061c5c69384171c0a0a1c1c1804515aa2bb456e8b85022204dc67f877d1d9a1f6c2a98473139e3cdc6078f9f158a34e457382cf035a3ddc05787ed1b46112c06284b7173e38340988ec1009a1b94296818d01be3c245eb8f1900a60fac3d18cf4818f000c5c281110306031c53141838006011456a8aed15ba2e14088813715ce2bac16781ad030614a42c641ad82220f7c22b8b5b06821d0c55c8d1a83070b3c3918837057a199c5408c1682bf19e427a4139867e259c1448560818f16f40634137927620546db40b18b061752057c86d059e2104140407f911e02bc15e40458006011403f813716162e14060819f0402145450682130bfa02c209bc003008a01fc09b8003099a2e14179889f018104de5c2820109b2084c3f285b90afa333c50680c116162e140888ab70e56189431f829b0ad618c43198635108210040db8d051c3e2b845538d2481631ac40b68b6c808b011426880b10b1e09a45c24105956e1eb439e879f0c3502c60608002808b000c392804510222812022cdc7170a01141ef815f16561a140018725022220440828473027101160af8b2b0d0a01fc55b8f850dce3b347188eb91c0a105c0018717050e0e0c3ed8137033612dc0988d89194e1b846da87251eee030450685f30a7a10044088105172a3c1467d852f0a82170c1568da31f3e14446b68b9f009a3c240228f37139e02c20afc00301822e141f58576826f000c03f8b85026e0f7c0a7c3af0cd628a40b2815f059a08ec04e81b282732cac3428725141a0bc422b85650a5e0bfc3fb41379022145409b80c107d615da09bc2a704021a142b58851181618fc29783d10daa1f4463882bc8243237c239863f11d501160228bd71e2a15641a9410f8e4a2cac18e8a0481ff14fc31485bd099103ee317858310ce205411a88c5047903065c18589026502fe78a85590b4901fe001853d00fd02f634288110f1d02a66d180c480ff03fc5c28003170603041e282c505ce32640888d090692283408789cf0b7630e403f84b3029e2d7a03fc3c109a202f405f83a5110603ec426885d055201fc04f84351782185416c80a90b060484317850a817b13441e081111a122c2c1e281370272120c1fb83f5017a0d8c5e08d8d01f613a442e859f00fe079c21a8615093a0b4c60b8c430cce06b415e414f8e5a0d62087c1111a120f040a740c1858a0b9c3f285b90c4a202c087872b022226cc1e280890d5a19e464c834914c634140548aa715462c2c24484e50782162c37784a1074a0ea43ec82b302d62c740608dab1b1a15f443e41399722181c09c416b84ca09145c8414f858a0b9c1de83b3026f04441e282c505ce04dc3038905172204e61d48251095104de25184c2823334145cb8ab919610416408858681ff000c5c28b8310221a1407f85bb18721c9435982c5022202a45098b2b00b3217c02c40ff8e4a204434286b307821df416282e70766267453180a9858a044448b8c4f1a09016660f8c1d07b501162ac8dc0803f15643f4400380062e1428b8023020e0fcc2b782d707d615b423380e70c1a21ec00f8b8507d6) (ReplayFast.packedGroup 6 0x276c42280d701a200d4012802300cf15240f08805020e276c39a8b030d0a1f0c58888ad054609240508082806b2e0c58489db108a035c2c484390ce60ad2012c0591e063ae4693841701a2368c22584b704fa37c449e87d30782000c0108b831612276c42280d7058a1cd401a830b073213ec6c484f30aa626744028b03121e22b4124871316961a145958a0d0be63e1408680f51e2a3cdc69c8cab158a0a2c25685470112019c22b80d9014a0454062802500e90316236834f14ee28bc4b440a58d0a15cc1808d5a80cf3e7c7bb8e1f00ce0dc2044c2c5020e0cf40528e1f00cf019c4b24035804220142dc82c50782152452e8059055e119407a82ed1792284c1f683ef011232c408a88a90192106401a408987820b145c188451612276c522892708e6226429782cf0506326c04440598042201c2dc805916562834086842d05361a142a4874d04c2159407f8746814b3e7c79b8a950809016607a802100b2000c2ab80090f2a1f3202cc02100060164216826313b616e439a87c31606084c4958935033e0da41c7405981a2368c6938d39158a37c40ac8eb9082e112c25b827d018a1ba43e9802119560b6c2ac800301ea3c5479b8f0500b20084106405980461c1c21685491a02041c4e884670c1a154c0848f770fce170c2a8896517ae0404641804d0492016407d8c131c0a099c13780a518421af435b810510f6037a086cb05154e1e62080c3191f3e183412d8f771ef204fa07fc52f0e120f4203cc80b03c215243e1807881f7016459f40f5804216e449940d180421fac07a8aa90a6616e440580fb03c206c42a48b8305b6034401185bf085a043450080ff00b20404153410d885a16e421b85090e7d040642883e881ff14cc1cf83c7062103462dc87eb01ea2aa4299862501a2048442082850a0621ec4f1826b0a1d03ee01085b90fd603d4554853301120b14106877d170613bc21d827b164201ea075c9650809037e2aa84490776181a02ccbf700b203aa04ecc6315f101ee5c18b090e3100865c2811100f60084124823d069620542de8389072a0e5c06f80230d9a28340758b2b1a76027455588e681d72fdc2b640df84922e14088807b06961bdc4e788770c360b0204ec9cf10ee186c60a8149141501ee6e3802101be008c1248103047a20545c2834b0b7a305404e86e71c623ae420b8df1062e0e0c76687db068601ec3748d89194e1b844e88003141a17cc79b8f151f3e05747bb80eb0dce3ae469384171be20c5c1c18ecd0fb60d0c3748d89194e1b8401189db161221140d88da319560e8c02d8bf708ce039c22d820e81d72e0c78285590b861fa44b283711f0a2fdc4438b3c81bf2e14124811106961df450686f70582171c45d861a819b2f5c2068bbf068d03261e08d0c817b115c08887251022152418989f5156e12ec29d885d07a6248c2cf8b3502b60e4c1c683508043000c0358020816324245878a0d15ed00860108a0c815315ac54c80458e4a2b243c8878b140a219c2398b2b09f2152434a81290a5e18c42b089ff0c3e1c341ea4043970a043448b82c508260f845c18bc1161e2c845ac4021808615c40108043170a0a4c086841280870084373804313b6278c5c2877d156e152422b8111134a02a4022834b013e02745e0874903660334064868718a6092415f881509be07a2054cb850222008422b8ecd1f3e34e45c185591e0a3c542f98f371c62000c75c84171c0a1c5c392828707061f6c2a987e701621c945c281110042115c4d2814f07c62f0408780fb04760594222887b015102c60cd84c1096e1ba45cf8d890d6a01344b28c830ace3e140ad83d7021e13fc07d887b0e8611cc2cf8421044901165c2811108ae26940a7817d12c1010e0108ab700862e1422b8111134a0d2c2de809f013a298c0758044815f2e0c588890c808700845c28457022226944088ab70a920d2c2de809f013a2f045318a5d18ce06cc3a480cd02ba011443d838b07221a1c3a186f109be108c20f83510086167c27383d303ca050a054c30b020901163428b2b1a4601145ca402180060084035cb0b030d00860108293015214545948a0d0ae22e1434985bd00d502a60108571017a2e140888384804300845c281110152283455b80af0b7a314c40a8725165607fc1878d3b03fa0c2c5b840af86962e12054c515141a00845c28111017a152458580a90b7a027c04e80df0c5e02c412e87f10ff208f440a821f0302280469780af0239037e5c28111017a0e1401080a90b7a2adc2a484d508e6092411e80df19b6039c6278cf514aa10941c88631043e0d4206fc81508e6037c0808d050c7e1904531821f14021f7c43d822481bf2e0c4868845122208846718a98815f2cdc60b40a986962e12010c77f141a008202cc8871739008628a8e311d721c5c20b8e05050e0e0c00180bd170a044402c8ecd0dce1f6c4088f9f1e2a1c9479b8b0b1eee2cac49d80210e4a24ec34d8ac51a7238c475c87171a4e105c702828707063b3437387db1616019425b81311b12329c37080a9069a24ec2a4811108ce116c07380af12d614bc22889e113ae1b7c38686d911aa1e14158896681531d3402d852f08a22e7c37f80a88043066c22f80ff096e1ba40108b9f1f0a329c760804d0836151c2f98ab701be15445eb82c904b60c2411b84151f2e0ae47bc8c8305ba)))) (q (q (ReplayFast.packedGroup 6 0x14678a85fb009601445eb8035051e3c0c6b1405397ae01462a880528057092c2538725014a2e0c5c2811f00a2026c5fd89d50a3a2b2c0d281c9102a20740878867108a2c0c0e9806b141a0bdc488839b076a11cc0158a990cce207c6838448813b2e1422c84531b1e10cc04e40a5814a27545c240a980ca2adc29d40a581520eac04d894509d6177443d87d7014902a6253806a814b026c5958725170a047c0288bfb18362b2c0d28695183e207423140a181962eba029ccc50592014a04fcb11160501565eb8d61013d014e02980550a41027628683ff0139027e78c850d081a027a04ec3190139027e5df8813009a0c2411b85f300a502760268053080d0226662805280170dec005407f8996002a02cc059099501d62e583d90b461382039c5b90605019e13c899b19f5019607780c080bf0bd40d3805e80b7005c08581f280b306640b3862080ab3e5c12940539f2e23ca026cf9f04b5012e370829e808f1b843f340459ada1ba2021ca13088d00ee5a78398805704f4001402581da0392011cdc91b96063c32a401f8d660bec167400987de03a40d28e028007000c00f8570800700240d480028013008c012800900561f342ab402b8d0a201455b824c804b000c0d48dc70006067400f86e71d9a38c475c80230e2e105c702828707061f6c01281b11b46112c25b839d1b12329c370806b1e6e000c506884516561a145c281111f3e276c0e181a5034e00ec0158b9f00b6011c2b2402b970a2c3c4ed8263103a056c5558b2508ae14a4422881b19c602bc54c82db041e0c4c015403390ee00ca012cdc71706156478a801f1e0a38c46938417004a368c22584b7158a34e465585750dd236242e189650dce3b3475c827d07061f6c2a987e700063e7c0258f77156e06745c284570be604447cf8f151c62007c0118b9f102201340218f37190603347c283d70a3e0112025c003033a008c025806b1e6d012e5c185591e2a007c7828e311a4e105c22584b7158a34e465585750dd236242e1896500462e7c0268f09017e1b9c7668eb904fa0e0c3ed85530fce0fe46418232808716ec4fa80bd034100ae4088591182a144c4ce40258006067455b8023092e204400f80a90045007e00181a9003e008c00181ab004a2cac05883c1161e16244ed8a0d15ee0bdc5c2804302220b144ce891b018d00960018025037a06ec5c28111079d00960118003170a00940158052803f007c5c2403b9a4e112c65581dc803f007c0d48002806b3c542ac8964803f007c0358022805701ac011401f9706083420b802b033612dc13e80231e6e3c145c180031d7238c40ce81a702220e0c1ce8d39098236245cf84f3095a154c00f80351f0a17cc349877f013e3c547cf83e70ab203aa01ac00300460094029402b88de000c01181cb0392070c0e68b0b058a2e0c0d5819d02060694506896316560f6c0878af70c7e0bdc02983c10fbe16f45e0860f010e14d429989d30655008e0118035000606ac0d489091605008e5c2802b0046047c6e38b830006069c0d2803510ee273c46985bb062615244fa859f0342207416d8467196225ac47f82eb17ee2f8401d8481156e1064103402b805600d44848003035606a4581402b970a000c6e38035170606940d382c3022216ec02c8465070a32c42dd89cf10ee186c18988d300b2282c2cf802517c20bac5f3802b090100d602a884513b600d40258b85000606ac0868a0d00ca008c08384c516561a144028b4b0aca095c53f8067034622d424881230b0e030c627852f0a8211c42b04067835606c45c28b031222019a032c04b141a00d459582a70d0a20142b288c70b72197202ac0350b72371c5c182db0096000c5068b2b054e068406a885d140207ec02a4059854e231c0d0405583f20d42025cb851b8e000c01a8231034a069c40e84eb033a38140d4822f1e6e3c5469384171be20c5c1a181ab1d722834185839914020f040118d3908ce2b142dc880700ca197421b8df9127a38343e987071f3e24fc1ee8be11eee00ec68b804b0dca2e0c78285590aa6170c3f389650aa22f5c1198c83009a30842458da30a9215ac2df876100fd012e4228b090f9500d6001819d1c0a06a469384171be20c5c75c8e310706069c5ea81a51e6e371c1a181ab0dce00d476680230fb601543738d27082e37c418b8eb91c620e0c00181a9006a3b343ed8023034e069479b8dc71e2a0d0c5c28f9f07ba207408f84671eee24fc69c815b19622fdc5f08ac509d61474169806513c602dc0b1826f127a28e46c48503194e211441d86e117063c142ac8555074a170c3f4896507f615445eb859704660af464185bf009a368c0254055854e0c2c5068b2b10a2215c0a48645170a3e7c08f80551a720b0445c88b7102218fc03280ef0a5e1a241e8893d0b7e34646c48da30556329c08d807280ab207408f82c10c361f5c65640358782000c0d281a7058e06ac01a8003034a069c16387c507822f545c28465004a032444686930732049c17e8b8305ee22246588239108a2c2462e81851426140c10785df0bd622f45a34035854e0c2c463899d034100965c2822d0ded008604e8af280072e14001802500422d3c1928735006a2e0c10b805500b2167c16c80618e3a207202cc11110ee0154189819f006601840c5403592121bd44a940258006008402c8b831612) (q (ReplayFast.packedGroup 6 0x1204074808f022203ac5c184b904be03a40c78dcb1b9206544c3803f013e02f45fd408f87560cc203ccbaf01b6032c04784b9161a044400f8197141a09240c78dcb1b9206541d88c171502355c586807903e2301405d82a50609023e1978847147e2a046ab808f013e02f45fd40eb9706342c00e848101d201bc1d5832c807f023c01f819281d30b6c5c140e58352039205bc11117f616e46e58dc909ce202c05b40238786008a024c049032503960d58b2b004102d65c184b903be02d419640e189d62fd46a2409f877e0f2203fcb2b15e6027c5454077812e09c402e403b800600045c18b09165600ec50983f508f2026c057403b80022e0c5848c5f141a21dc03b4001802e0044012809b075610740578b2b070200045098087062a11e2000cb4f0006026c00b8bc9157227d443b854d0006093c0888c4f16922d0c00880010ab602bc60d8b2b04e200ec17880ad0cfa31aa01dc07f108e00ec06fc5b111b9035e1f08a2881ab044445840c3801a005406e40ad93ea12540bf869880af092c0ea4045926e0eda012c025170900be298840b0cb10096001809b004a0bcc017854f0f3e21ec30d402f81be009429f80f301e2000c32085b91b750096012800301360b9c00f88cf00ae29ac5008c3300de0eac6018dbb0b72044406f824b13ee030c2cf8bc30e3a00b409a8615088d00960018dbb004a00bc43d82c50a922adc216873c805f2e0c1798003005e2c2401280d5108a36ec2dc809b139602b416780451419015e17380df103a06bc2a484a5196501165c18003003e06a4584824b0222011402b40ad9706161406b81bf0cad015e6278764805f009417980d500062e0c422801f049606a408880451b7616e404d844301be284c1f583f507ee00bc5c18b08805f1a14017881d035e152455b875d163d00be4e580e10576018c0d7859f01ae0b3c0028765086202b455580db005e2e940f180571061035e317899f01ae1462070cb831b76299c016854b015a0b3c121899f01af28044d78cae815b1d942188aab066500960018b83108a36ec2dc809b01be2c24003819f13b604cc0f080d70bfe17c440d82bd153222845a388a70049011602280ad134d0356001809b01aa037e40a880b0925035606a81b117050356001801f0352092c04d82e718060eac6e680db0d7e152427b80d500060e0455b854901360b9c1d586bf10a212ea06ac59110be27e4167867b0b69033e55c855e813f2cac56f4009824a06940048bfa80f32cac3b94009941a2e0c16c824b01361f0c0bc807919262cac3898735013e1f342a28879124a0024091407980f21d045c182d9019e027a03ccb8300f1015e02b8cd881a3283462b40cd805e05dc0a340c997060eac19340b1803e2e0c1ab8197052a263a030c09b003e092c5c1806f07560b6c2ee8ac7016213ac19d8060817f007c0d2888080bb263c02e4077970a04445148c4f1706272403b40b1834a3162054c84700ff0b2c5c64077908a232a029c5c312ca3404029406b8bca2072032c28704fa1c5c6f8834280ab321c75c87db00a901664c8899319f5014622084ea808b115c1f840438496003422e80630b3e194a01ac03513b202fa01dcba30f3e228a015c80b19c1007e5c2801f07022e0c088802b00762c6442280b08077007c5c2838117060b143928b2b141a1fcc5e2402b970a044400f838117060f04162809b0e4a2cac50687f3161e121c57b82f31876326401d806b070e173a00fcb85005616cc088809b049e08e400f8ab70a9209541558514803f011401585b300a22e0c3428b850222026c1278239156e1524378879500ca11cc0218b85005601142d9857101360194239805117061a14088824f04722adc2a486f10f2a016422b89a507ae056c28f8743059a1ecc52a8cf5084a27fc17280f30e1a04ec56480a3003e25043458847053a3222021c04310f633d42d682aa80872cac5c28457156e044404d8a29088a010c69184871a321f345d281750806028a02cc1ab0f8e365a028c02b0a921e5455b8b850222026c12782390756129406384bb0a9a367c3d680c910a2252c2c885b902de05d44324045805601dc599872506162adc59584011f0a17cc7bb8b8501363b3438b8db51a7216cc3ca8065033201646d18cff19f601fc6ea80451d7202a43e98f370fb603345c1853d0f9a38c40ba8d891c0a329c6a98c8700a2001c31d40cd8136034203bc72506162adc04d8065015203440158685170a044404d824f04722adc2a486f100ca11cc054872506162e0c03b884510f603343d940d1875624b40638a54819b33d43cf813b114103262a484a51b7a2e8a063c87b10ee13aa02ac9d90dce2aec2e1896500a9031657b847905ee256a03bc02b0a922e0c4228b0f170a026c0ad84eb155601dc33789271476284c11181f7131101de1da854917062114587809b00ee0bdc48789110732031450088790cb2115203bc3b51706211458788ef0932160403b40c59036338c15e407790f201dc54c40c38c6e131a060c63906dd007e55b872510222cac342896d0b66007c0a040bf9e2a3c0c08b828e817b2adc3c640519d723b343738050816f27d407040b1868225bc2e78a13129901ae5c189c918ba211458c806b142e338a057c1ab0f921ea2052c0e7189e0214051405193b20142035cb8308fa2a4c4e488450435) (ReplayFast.packedGroup 6 0x2e12011c815100e08fa00ec6e71d9a3ae478a8ca7008e012c2ac8536800f2404001801f1be2242404d824b1e6e3c5400382f70002287c1d38eb91d9a1b9c00e895b09d619a478183ad1a720f0c0b3834304fa00ac0118e31070600a4649811f048e2b2c702851d088a0f742308d8b1f0a337c6c7890b06da250c6c480548057242448082f70006007433483c3013613ac4ee895b143e0e9c0038911121e1ffc0888c1b0d8a00ac2a488ad0f2a05ec041402b9e6e3ddc78a8003013613ac1d689dd02221b1404a8f031d9a1b9c75c8d3902ce007c6f8834304fa368c07e893d0fa61f6c55d8551000238c428e8d890102170c4b28bd700560444001809b0a3a13ac4ee86c502a900ae6da8dd500ea27640298d611f0a3c6404e815a8053008c001809b1222243c3ca86a301ae28ca011c00312120bdc3348a1f1222243c01182f70006242404d86690496047c60d8c93088a2ae423380291402244439a873108ea2c442b48c6d00e500a6155878901ae054c34f4023915a2adc405824d00461a0454c402390162804204802a803b000c00e82cd0596263c43d82f70136092c00f8911121e00a40118911121e1994022402380fa205401182d90425008e40e8063085e1e940f1859f16561cd43c0802316220edc293802f019a1b8a017c8ad0f2900a600182cd0596263c04d834a803b044416682cb000622c4488890f003a22b4014402385b219fc0114029859a0b2c4c7824b013609044588b2b0e6a1a1455b88150a921e5464981550b0e09cc15540238bf2207200ec00305ee242443d88df107e03dc07980f901362adc48c839f13ba32244bc86d68003000c012801d1a9e2e14014805f0002002440e4001803a353c0148b8500060004011802f05ee007c6e48cfb02222e0c5728ad100662b6c03480050136063c6e581950496342c33483c3196a038413f815b15561d92019c0db01b210c2017c01d1a9e000402f802917062e140888cfb0006026c6e4802f01b604bc06c80cb103a2c2445284eb13ba0122017c01d1a9e008c001809b170a02bc08880690496007c0ab8239005e2c340ec821d159100be0008025000600746a78b2b00be00a45c1802301362e140578111130e26dc57b8a13005e20742758c4f13ba1e9c39b85ff04f500be5c281110006092c04d8023003e00746a7815704722cac0578069034a016c0f18687043a1e12014cb850002051400183ab003a353c04d818f1b9637240ca82db0bba017c27583a7078620745c884b9017d00765c2802f05b6007401784b9022200a46e58dc9032a00cc0018001013601f413684bd074e05aa017c0010066008c0128111000600a46cb8b4b168a1f3c3e0801d161a026c6e58dc90e161c445c18009108a1d1401f8b8305ee10bc40e895d0a922804017403f962607bc0e08cf08067008c08880030052365c3e0809b015e2cac3428586805306940d3881d0066069c0d2881d033a008c001809b015e044400e8b0d1706211402c401d970a00a45c18845003a03dc00080250006026c6e58dc90e161c440118111015e002403380230006026c0578111170626dc00f881d059a0b2c0d3806301861a7c5dd87c1168a2d2c027803f0ec62b6c17b87a50b3e079c3c1406780b205d43e087cf168a2d2c3a28c9b140215240c0405997060004001809b04962cac11c817f09d6277432b81bf130500a600e8b85141a008c00180bf00521f0404d80af075601bc012801f1b922cac57b80c505ee215440e82cb025a010a014c0230006026c0578111004a00a2019c0030002026c1d584ea8053016440e8b2b01890076171819300062c246728b8307560b6c01c400180462d3c00e8a13004601dc5c18025170a000c037811100b22d245a1824b0136365c4e189b514620eac03381a51602207413c8001116200b401480b30c9a21ca00ec023004a2e14001811100b22d245a18dcb1b921c2c388807910ee00cc04780330006008c03b8b83004a2e14037801d1a1600ec0458085013e019c58684810655023e04780dd012e00b40338b010bce137440e80cf02962e2a019c023170a00cc165803a80672e14001811100b2261c04780dd05a6206c40e8c4f079600ca04fc09b0005023e5c28003001e035203cca0d1b922e1408885e9025e000c03b8b8300de008c5c2811100b226dc125801f1a1601e45868ad3159a02fc0ec82c300761a143718097127101e601280030136019a03bc025141a2c24001809b00cf008c5c28003015e2cac23c40598006004c061402380062e1401281110046026c69b40239656008c3248a0c8093210c3b68a3e807f0164033402380062e0c01181ab1656034403780e91a16007424083ab0659008e01280e9170601bc00f824900462e1401f8b0d075630c401c8048807f33a448a831f02e100e661880a70629008e5c280e9170601bc00f824904be008c0888b83141a09240c78dcb1b92065407584b9007e00e403b83b10172224203bc03f166a03ac58687010222342c5c1801d0902007c0cb8a0d01d201bc124832f108e01e40028a81194633040c98a3f085210642108aab01b61d6c5a08077010a113a03cc987136e0b3c17180b68047026c1d5892d074e02d4011403f970603ac25c8b0d04be0444685801d0902009400f8197141a03a40378249031e372c6e48195130e01e45c18d0b003a))) (q (q (ReplayFast.packedGroup 5 0x1524263803d0bca015c40e803105b2011c06581b900e202ac5f08b22803716cc001802900c2026c17b8aa9049614cc00d81710076005c4c7881107560e7c0378a0110f62cac3b887350e62009c586804b15ca2d143e787cd005e00fc29f86eb12ae158c19b866d14d1012e39a8b2b141a315a013c0030e6a204443d8b2b0652012c4238027050a10b411384728037000c1c08b848033000c00c801b0059005e0018011002e0b2c54b40258dca146c0204009804a0022010c02500410176012818880b700945034059804a192202ac02515ed00066f88943000201d470c8e1b1a1626dc371402d904a00b2020cf7717ae0fe47c28f770be60102013c4110b91000661080011ad1008e01380230d2d010640680890081010e00a80930085014e55480a4809b024c00a845c808f069400f80468027004c061404180820094026404f812e0172025c01f10a900e667280388093007c5dc404784920282020c041061101165938bfa803f007c0014041846e0092017c591005e1e0a01fc8070e6a2cac14d88ab08f500ee0078011059a1f52019c28d018100be0e78cf080572aa425a4029800600a40888bfb0056270c4de80e4805700ac01480031822044404d8d3714622054019803f005600a4001811117f606940d3881d004a3044595809b1a6e28c440a8a0d00fe26b44da89c1007622c402082d314ce00bc2b4854b05aa05845c1867508f632c40a88616806713e42c88032807f00ac014800302222fec0d281a7103a3044595809b1a6e28c440a82f71376242448e8b830756051403780d111b60cb4056836300662f2c4a44033965633743428ab702562e5a015c029000604445fd81a5034e20745188815013600cc17b89a9137224245c183ab00de056c5558cdd0056015c60680a91ae100ce014800302222fec0d281a7103a00946088b2b013634dc518881502b62aac01089ad136a270401d88b105a6299c0198b830c0a01ec62e88451612071c4f389a102d2206a019c3ab005621ca014c9cf0b4e085c0b689b9137a26bc01480031016242448e8b83115a0e0455b8ce0805f0eac417802b011900a6012873516562d3c0148020805b0964083861d17fd00a64dc89af135200cc40385d3005e2e0c39a8b2b005a2d3c01480030162034404d8b3f17060eac03787351656041c03680c9065a211c053817303222aac142850311be309c18182270b9100ce39a8b2b169e008448e891f104d00be4848b4f161228345b6402d804a000c16685d3105e27d42a582d3169e2cac39a880716a22e842cb802d08ea1922016cb83075600ae04c802d04b201bc0a6402985b60c8c5c14007800e) (ReplayFast.packedGroup 4 0x4595805a800f0004595803700a90016003800d002200140008b2b00b5001e0018011059a003c5c1802915ad001600181ab0e6a0112000c00305ee007c6f88b2b1c0a026c00d8b831e06242462d8901000e3c5406d8eb9005e2ba45728001170a009c08f8d391022059c032834301b2034c065881f005612d460b80191b462a9c55182271a5603f41ce89430fa61c1c55d800b059a0b2c40e80dd009e01342dc8b4b005a167c678800500661e02005c0031af23cdc1cd86691796056c1d683c319be0092000cb850222000c17b801b170600bc574890f12222cac000800d002a013400980230cfe084a000c0030036002417b8b83121224040138ecd003e37c46da837b001600bc5728ae91d72001c06d8f3718b63c0c04d8e05103a0e6c69c8199073a250c3e9870700022114169887901220aec64880531962021c0514001962234fc07187cd1b4638c406c881f1baa3624000815b0b86007401a8040805f000c00d8b8301362cac5c281111a6e283402c4027943e000a00dcb8500060eac04d82f7003624240038171073e00ec00b8a010006026c408898f0a92009c2dc80cb00d5009e001898f01361ea200dc00301360bdc014803b002e263c00d87a90b72044434f825f02e2092c40883ab073e0f0c1d3801f00de02d4500887b1656)) (q (ReplayFast.packedGroup 3 0xc088800b0002003459580111612015450980e7142e2854002800f11621524422809b0d7e1b4c382401381be228a004c00305b600241b94011800604440008005001e22c402e800317060b6c1d5801f00de002c0148111001a001c002800f1162263c1258811161a174401c84d7169a1984021881c800f000c04d84eb000e0eac5848b82801f000c088800d0052002c04d801705962e0c5848006801700a40058b83001e2cac000805a8017000c595800f013620443428ab90016001400083ab002e129402880c71162153401082f10f9a0cd2007c00d0221002e088800307022e0c005800d800606ac39a8bfa8017) (ReplayFast.packedGroup 2 0x8003033a2cac5c2800502222fec43087350f9a1aac35681eb000e1cd45958b1100b5001e5c1806f01a20122002c00100062e144ea879480032e14001881100022cac002800b005204440068021001e22c45a28b4b000e21ec0088b09108a015450980e7001200544f18012802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a00000a00000808000a000000004000000088010000820200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a00000a00000808000a000000004000000088010000820200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a00000a00000808000a000000004000000088010000820200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 59, 76, 87, 91, 122, 157, 159, 175, 183, 205, 207, 229, 231, 234, 243] 0x804a00000a00000808000a000000004000000088010000820200040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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

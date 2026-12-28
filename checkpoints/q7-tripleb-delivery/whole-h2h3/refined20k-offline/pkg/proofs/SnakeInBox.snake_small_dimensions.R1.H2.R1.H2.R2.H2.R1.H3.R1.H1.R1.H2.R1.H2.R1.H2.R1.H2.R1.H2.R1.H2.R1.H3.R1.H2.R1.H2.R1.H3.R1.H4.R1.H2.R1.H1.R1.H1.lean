import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c698c3)) (.fork (leaf 0xe61ac33863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d239c72869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcb58f240)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da394668c5)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe45c1380)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a433849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3946686d)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12581a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc70881)) (.fork (leaf 0x1762744d81b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf1ddc256)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ce1dc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3ac5586b)) (.fork (leaf 0x11e23445883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1141df)) (.fork (leaf 0x1e61d439863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xea5cd252)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xdfdb824c)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xee1cc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc3d802fe)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x13a2544681d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12e8ac)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3646a895)) (.fork (leaf 0xe61ac31823) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18624c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021c434851) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728e3)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c7250)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x20238440861)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1101ef)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1ea1d439835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x4f01e)) (.fork (leaf 0x17a2744d895) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ce19c23827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844f821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61ec39833) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d88b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee5d5254)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762bc568ab) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16625449883) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc758730c)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfcdf23e2)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c69893)) (.fork (leaf 0xe619c31843) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239464869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xcd593242)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1d62bc5588b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe65c5250)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac738af)) (.fork (leaf 0x15e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d439835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce19c31827) (leaf 0x106e06262))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15626c45883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd4da2246)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb5563234)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x1b22644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12a8a4)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722a453889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021e43a859) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11f88e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1aa3144a855)) (.fork (leaf 0xd219c31847) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd159b244)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb155b2b4)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x129822)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d61bc35863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x11218f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12689c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11e88c)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x6604c)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf85e925a)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x398370680ce18823026) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844e891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2744680d) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd85a9248)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12b8a6)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x114621440))) (.fork (.fork (leaf 0x10213d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762b45588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe35bf37c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120890)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x15222414809)) (.fork (leaf 0x14227c4781f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfedf625e)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635c69853)) (.fork (leaf 0xd619c31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23a472869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121812)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x109159) (leaf 0x1288a0)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xa213c2684b)) (.fork (leaf 0x16629451883) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc758e7)) (.fork (leaf 0x10f18d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdb5af24a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x20238460881)) (.fork (leaf 0x1b627c4d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12c828)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee19c31847) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844f899) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d632c5586b)) (.fork (leaf 0x15623c45883) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123896)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4561234)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xeb5cf252)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c6585b)) (.fork (leaf 0xe21b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1111a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e638c59873)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b924c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc4d82302)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfb5ef25c)) (leaf 0x1101d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 21 4 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba35462855)) (.fork (leaf 0x10a163) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x13224444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf61dc3a873) (leaf 0x13783e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xe7dc8250)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0xf61b435863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc35863)) (.fork (leaf 0x10f1a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0x10d18f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdd5b3364)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d42a835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc157b2f4)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x5702e)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf75e725a)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844e899) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124898)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xeedd63aa)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc3384f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3986b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc8589310)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12f8ae)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea35469855)) (.fork (leaf 0x1c61cc33863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xba1540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xce595242)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1d239c728e3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe6dc6250)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15e27c4780f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b1360)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e63ac71863)) (.fork (leaf 0xfa1d439835) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbf57723a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x87)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10760740c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c48821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4246)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb6565234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xed5d3254)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1da1b43584d) (leaf 0x13583a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a228448889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12781e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc6d8623e)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x11620c05803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xfc5f13e0)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ce1a433863) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x19226444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd1d9c336)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb255d2b8)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xe95cb252)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec35863) (leaf 0x110619268))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x12223c46889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdf5b724c)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc357f23c)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x73066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf95eb25a)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227448821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd95ab248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba56d236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc778bf)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xf0dda256)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762b45582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x102a03) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xca58d240)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c868))) (.fork (.fork (leaf 0x10218428821) (leaf 0xff5f725e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c69893)) (.fork (leaf 0xd619c31843) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d239c54869)) (.fork (leaf 0x1021fc3d877) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746689d)) (.fork (leaf 0xde1ac2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa25449815) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x128820)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433829) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x15629451883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3945686d)) (.fork (leaf 0x10e18d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12589a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f470881)) (.fork (leaf 0x17627c4d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf25dd256)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1bc33863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f899) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d638c5586b)) (.fork (leaf 0x13623445883) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61d439853) (leaf 0x138840))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x11a804)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xeadce252)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x10d1a7) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e638c69873)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdfdb836e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc4581300)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2f44e895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfadee25c)) (leaf 0x3a03c0700d119c32048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 21 3 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235462895)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3b4758ab)) (.fork (leaf 0x18628c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x122814)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe75c738c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x10a169) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee1cc33863)) (.fork (leaf 0x10e1a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x114a27)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdd5b324a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d42a835) (leaf 0x128649276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc0d7a2f2)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5602c)) (.fork (leaf 0x13a26c4681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12d82a)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be35c698c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124818)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb7d68236)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x110a1f)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xee5d53a8)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16625c49883) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc7d8830e)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f82e)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1aa34c62855)) (.fork (leaf 0xe619c31823) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7a0d40e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239454869)) (.fork (leaf 0x12622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xcdd94242)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe65c5388)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e27c4788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d88a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19626c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd55a3246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb5d64234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22844c889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xecdd2254)) (leaf 0x1ba344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22a452889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16228448889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba372)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de39c63867)) (.fork (leaf 0x1021e434839) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc658523e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfbdf03de)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3544a855)) (.fork (leaf 0xd219c31827) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15226444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd1d9c244)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61d439863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb1d5c2b6)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1298a2)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235464859)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3d479873)) (.fork (leaf 0x11318f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdedb624c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc2d7e23c)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x6a054)) (.fork (leaf 0x17a2844e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf8dea25a)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 13 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd8daa248)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d893) (leaf 0x148860))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf05d9256)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc35867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc024e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc9d8c240)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x19222424809)) (.fork (leaf 0x17e2844f81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfedf63ea)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c698c3)) (.fork (leaf 0x1c61ac33863) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a472869)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x121892)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3546689d)) (.fork (leaf 0xde19c2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe5dc4250)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e2444788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb024a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5)) (.fork (leaf 0x17627c4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c8a8)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce19c31847) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623c45883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd45a1246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb4d62234)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12a824)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x15229c52889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e634c59873)) (.fork (leaf 0x16224446889) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11f80e)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfb5ef3dc)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3746a855)) (.fork (leaf 0xee1a433863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15224444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd0d9a244)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1d439863) (leaf 0x1378be))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb0d5a2b2)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe7dc838e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646b859)) (.fork (leaf 0x1d61b435863) (leaf 0x134838))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778d1)) (.fork (leaf 0x11018f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12681c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11e80c)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5d03a)) (.fork (leaf 0x17a2844e895) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf7de825a)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744c821) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639471863)) (.fork (leaf 0x1e61cc29833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12b826)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc3382f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe35bf24e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x120810)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f88f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xfe5f525e)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe61ac31843) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1101e9)) (.fork (leaf 0x14624c41803) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xced96242)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe6dc638a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2b452825) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb224a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x4e01c)) (.fork (leaf 0x1422744d895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x620bc1682b)) (.fork (leaf 0x1822844f821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd5da4346)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec39853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb6d66234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d893) (leaf 0x1478de))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xeddd4254)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a22c448889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12789e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc758723e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x12620c09803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfcdf225c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1a433827) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1922a444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd259d338)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0xea1cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb2d5e2ba)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe9dcc252)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14224447889) (leaf 0x143856))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdf5b736c)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc357f2fc)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x79072)) (.fork (leaf 0x17a2744a88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12e82c)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1822844e821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da394668ad)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd9dac248)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf15db256)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2744a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d875) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcad8e240)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xff5f73ec)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfb472d445391f623e44f54451932e26444f5443f91e62772216c42d0c2510c640383ea885b298430a4429899e276a212c9d50852108c0da441f8cf6274a1fec5d10bae184a1fdc5af0ae90fe6241831a87ef133c0ec84be87eb133c25f43f193aa120c0d943ef90aa27aa1f6ce5702e239621f5c6d10d9e04fa1f1c80307c50f9e36686cb027d0f461e889ce87c7200409f41b9837227521e8c5e714d217921e7c78313b90f364e98a750d250f064c9899913d50e3e4e78735071d0e9e403813e873f0c745218318872b1b244ef43938cf6274a1c8c4bd13bd0e3e4e7887b0b7e179a1c5c9d502b611fc0d742f185ae0bc208fc837023e20f21b8c15b08650d8e0a7823686c31dfc41b4359907e2a1441e41b3836627521abc8c5118e04fa190c99b13bd0c3e2f589ce861b1004185c4e109710bd61a8835302790bce2f789ce85e30b4409e42ef846e28b411942ed86920d1409e42e9939e0f5c172c08301c90b8e1a7834d02790b36191832902890b0e73c8e88845f08bc65e42c1845e32ea15fc22f19710af61178cb6857708bc65a419183222f4215cc191179d0ade0c88bcc856b06445e542b383222f220afc15f17850ac60af8bc0855b057c5df42a782be2ef2152c15f177506b60d68ba4853706b45d14295835a2e82149c1ad173d0a460d68b9c851b002c5ca428b84562cf2144c22b16750a1e1158b38850b08ac59b428383e62c6a10ac215161509fe10a8b088437086c57e424784362bea0f6caed048e07b456f427d848e2b6a132c99b12d1098e1e183b084c318a431589ea84af1dbc47e88d880f301e409e4251999e1e0c668422f99620004659421f8e0a1c1c384870b02c207e63ec87dd13d506be0d789d483ef020c03d41f196262c54048c09113b506b65cc81671735057e5db8bb902bb057432f815f13b905760ae89d483572e9c5138ba883232f140b58bc6831317044eb4105970a2e0c5ab8a2116b1002e0058b7f16d9002e128810504562cfc1138b31043e2c8410a8b11035606440d681f103ee06240058e871d0a2a82005c00b155d06260c48abc83ef07dc56341f183e22b520d6c1ad15c906460c88af4835707e458141058456089c0f9821504362d4c5aa8b43167a2cb45978b25163a2c2c57e822f03da06ac56e8adf15b22b340828aca845f2bb4574822e84a308ac11381f316d22dac5ab8b5904922d3c59e8b2f16362c4c5078b1484932d645ab8b4114362d0a123c2471592058c565424783562b32117c5fd13a108ae59981691669089e0f9821f163d07ce113822b03e607b40d58aef15e22ba456e8adf15b22b340818aca8457086c57f4227842a2c3210fc21f043607e4580421f842a2c3a10dcaf700062be210acb0502ca2c1a0fcc19103e62bca0c8c1ad03222b8a0d6c1f1035a2b4a0f8c1f703e22b120fbc1f703f23a147418a9e83f3002c55641f783122aea0f9c19103da2b820c8c1ad03222b420d6c1f1035a2b0a0f8c1f103e63a0c7408a9c83e7002c55541f183122ae20f6c19103562b3a0c8c1ad03222b020d6c1ad03da3a0473f8a9a83db002c55441ad83122ada0d5c191157e06ac0d68e7d1cf62a5a0d6c00b154906ae0c48ab2832306440d58e7f1cfa2a620d5c00b154d064655a818993962ac2005c9c7154500260048a5d001505ce0048a5b001505c60048a59001505be0048a57001505b60048a510015001e0048a3f0015001600289fb000d05ae00289f9000d05a600289f7000d000e00289f5000d000600089f30005059e00089f10005059600089ef0005058e00089ed000505864e689c913cd05164e589c713c904fe4e489cd13c504f64e389cb13c104ee4da800a827326b4005412792ae002a092c8a50015048e451800a82431e3c003411f8f12001a08ec7590015046e3358006823316ac00341178b4e001a08ac5a5000d044e2b58006822315a4003410f8ac6001a086c561000d042e2af80068213157400341078a4a000a082c5230005040e29080028203001c28f800481ff001c28e800481fb001c28d800481f7001c28c800481f3001c28b800481ef001c28a800481eb000c289800081e7000c288800081e3000c287800081c3000c286800081bf000c285800081bb141c00440db8a0a002206cc50300110356276800881a713ac00440c787f60022062c3f7001102f6161800481770b0400240b9857e001205bc2bd000902ce15d800481630ae400240af856e0012056c2b5000902ae159800481530ac400240a7852a0002052c2930001028e148800081430a2c004409f8512002204ec1710009026e0b78004813305b4002409782d60012049c1690009023e0b3800480ff05940024079827e000203bc139000101d6059800480e702c40024071815e0012037c0ad000901b6055800480d302a40024067814e0012032c0a50009018e051800480c30284002405f80ee000202ec0710001016e037800080af01b4000405580d20012028c0670009013e03280048097018c002404980c20012023c05f000900ae02e80048053016c002402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x338a153c55519e108be11782a70ac23282153c559195d0a4e16082930ac2327a149c55919590a1615f82850ac23272142c559195509fe15e827f0ac2326a13fc559195109f613e82b704362ebc156427d8a8a2f62123c247056a0a9c1498bac848f15145eb41f1850a15040f8827f048e09f42ad44078a7200fc4e7418d880e22bc4ee418b913a27420b3c18b13b2063404d850c8283059c0c18155028105ce0b989b680f70594040807a8a0308ec0a4851f0a3113fe0b28514898323e447d850309fd124e0b283fa8903266c4ee89a106e10ff61fe89d0861b0c344ef44758d4a07445c28b830c4e18842b1812d139d110623a816f08820cbc2494009890200241f284f90a11068e1e4817308ce13cc28041a193a6068451281a2897b277c2608a4f097902d60b480b4897312e44ef44c38986277a219c43313b91816003875a86cf0d9c4ed460380021d8a300c16f12b117fe47789dc8bfb23dc4ee417182e226ba2fdc8ed13b917e647a89dc8bef05cc28040e981d2273a2f3c5e7139d17a62f489ce8be71c944eb429780020a5a2f8c7cf13b117be3e689d88bdb059c0a0436586ca276a1b4c36913b50dae1b589da86df0dbc4ed43ff82da0ffa1b6c36d13b517ae0b5866e8bcb059403d40e381c6273a076c0ed139d039607289ce81cf039c4e740eb81d6273a17dc2fb13b100b60b1802c836b06d44ea42f985f227622f0c43513b910f621e89dc887710ec4ee4439887227720bac16b02e917660b78492836306c44ea41a7834e274a2ebc1a113a501ae001806a833b06744e945d18346274a0d2c1a513a50a3e003828e86070c0c4ec43018602276217ec2fd13b1173e34989d28b831f144ec45b78f8e27622d8c173136d16be3e589d88b5b25b44ef45ab92e2277a2d4c009137d169e4b489de8b4b25cc4ef45a392de277a2ccc96b13bd12ee25d89de8b1b184c4e8457582ca15d22c5c61713a114f630689d0888f18544e842958c1e2742143c61113a10106220844713d100fe020803f13b214f44e9421b852a0a1c5c68b8f020a162c1438b8d020a2e0c5c28b8f0c422dbc5b98b5d04362d040c48b428b17273c5b68b7316ba086c5a080c316850a1e1438b6c8b1335cc26e8d748b0f275c53c8724833f067c4e9458393aa060c0aa81ae8b0327540a781bd037115fe60386a31811156e2ad8aea850f0a1c5bb454f8a9e39322bdc54f1c9507c60f88b168a8315045934573838a1aac4ea457193b200ec02a82fc8adf1f244ec456b9c4e38a42b5848913b915b615784870a1d15ae713894b1c510cae691832b1a4915a662b870d18b1159e44c89d08acb276417d80b105f9158e35481d302c200140a24561992e08ac64a455f98ca319c62b8c59189628f462143af875e28641dc42ff85fe27622aec15b087510de4ec830313fe0bfa1f4c2f5098906de0db89d486170c2c4ef428d847208d2144c3bd07c20ee2141c48302f6118a124c6770cfe04fa115c9d70ea62742113c3e913a207ce2d0860c835b0dec4ed41ab8d1a1a3c09f4191886e27720a5c14b0c9e274a0afcd2306763492005c1ab0aba06440af8215176a06b41448283001607cc113822b172a2e5c124828d16862d045c28b8316262c5406685cf139d0a3658d8b2f051a2d0c5c28b250be62742146cb3d16562cec5a88b6516da2dea141c28316960a340828b6085130a34082828916ca2df40058b968abb15145ee41ab97e22fbc2ae8bdf03562f822aec21517620ac415c829b8a8a2f6a10ac29b0aba0a1c5be821505122d9a2aecb93050e2ddc5b64287842a2d8c5b08249043707b45a3421583da0a0c5a641ed850e15742af82150436156c0f6455f83e22c622aec5411651156e2ad89d115d21534573455b93aa2ba402c8ae68ab3328c0038ca48aaf33740028cde8aab33ac1708cec8aa727446d6889d1b5d15462a88e1f128238722a8c9d90aa238744a18e1e8aa3274c70e84731c3d153e72484d11c8d152e73481731cd50a2e73880091ce50a261418b51051615041138b2c85070a242a581f10505152e2a08b2a8a8b2f4c34889d684a333446678251055e27722a1c151037a06da2a0cb2309222c9229fcb83170a18f431b81608a6337f42228dfe8a17054c285452f94f6249a25fc4bf13bd14b64e885c90e9a1832295c9df133622f44b44529916622d409f44d192fe13444ef411593a2184408a85278c360582292c1d503ae04f2291c73904da274a290c5ed139d147e50882028a3b274c0bd851b93a605240de81a48a3308ec0a482048a2f134c11f82008a2b075c03d45138822103c09e451188ca11a44f4450f863e22744e842c58fae1f840b040d3800a035406982c4822b274430881150c19143616682fc8a1708ec11a407f845a08cc03f8507847a0512282c08d01c9140e31c863b13d513fe47f88fb11f223f40b086330c6a27aa277cdfd120237fa1d3c809074d13b63cc813e89d716d443544e993ae1d24364872489bb2164429816089af19c44eb44c9945206d220fc3e312d100be017841f13ad12de46088bf027d12ae3cd87c68953303461144a398ae090462c44a19082299c41d449f9c6205bc719449791320d6224ac3b314960eba248c5a313a1123e6a38d5a890b36ec0b68dbc88b7394c22d447b880212e2236ca4d098111864eb85bf0e490fb61f68e5c88b7) (ReplayFast.packedGroup 6 0x19341e64173926605ca14bc2ab052d0a7e14f829d11aa24bc4ec43d993b622441ec89d88f1b00d4016478b817a0e040a247898b421c0a3c3c3310289091e27084c480fb025403e41ed9be2380a0e7cc07039e3022082c1ed020a091a3c2c0890d211e0e161803f03e11dde69687739a06345a3b8cc070d5a30223b6cdfd121637fa025c0e9009603923b5cc07038a30220c8c9dd0322290c21d47679bbe37c23b1c29b05711d866178c368ebf04bc0a2475d85be0b6409e475b997e1dd4660470b9336139c4ee43dd9b3a0f746cf47058e0a1c2a3accb8517061d5e0968133028907360e685d88e171c2c4f547559ad6360203ec07d0bc91d4e65f82a319811d3e02984768e970f1c1d847479bea381a39cc1ad02891cde334861707da189414d845b05711c2638481608e530ed452483b08e4b30dc625471d8d5e173a08dc8d50236237238ac58b14ce0a1a088c5b7022217c2389c5330c361482388c92f114e08722cbc9d10c32165c2c6470f899e12ea386c59d0ae9087636186d68433086410e81ae8e0302fc060813c85470a8c4ed46ff90e221f422946fd93b211ac01e82fa846708c451482328df702fc06086a08df324ac49340e7939e00dc09980e6826f274c2b286910bad04d609b813513d11a0e53b85f28a47148c2f946818d061a0409f46798cf219d409f46f78062141237ac13d0a4a1ba2206c8cd13be103446189dc8de708ac248853c8de3051c0ab85ec8d4b273c05f86a48dd3051c0bb85ec8daf237446d876f0c960582090c8db02422352369c86f10f2114a366c8ab115a04fa365c7690c051b0e47e88ff02c106360c6840112fa166235cc22b0be51ace4e981c100760682264c9d5099206ca358c4cf09a2166233bc2d3018219da282c9cf04d21412355c27b050227a223bc031018205e4016441b93aa070c23b85d9083606d2174c7330e5e273c05f82e88d53276c267808506cd0fde1fb89de8d4f078c0f0813c8d4b273c134808101c91a8e3a287270be509d613a85f28d43102c204813c8d270674517819e8d2306f40e081448d13020427f467f84da13a233ec9d304d2051c0cf46778066061401646718b8615d21eec3dd13b519be45c88bb027d19b633889d68cd7273c096808901d1140e70085028c67376c6f946139bb637ba15ecdcf1b460af2308cd791b190a9e1538d688c1f353c6b4460d9a9e358a305cd291a7d18261288d128c0f33fc689455999fe34622aac5590aa9158e62e8c728ac3317463c455b87f6311a2abcc33188d154e6198c4c85670acc611429185222ffa2a8cbe517fd153e1488bf88a972f945fc45458a9615143098dd08a97154c6ee45458a820af43088da48a8314e43078d8e8a730aec3068d7a85770a9c3058d64854f0a9c3048d50854f09fc3038d4084ff09fc2b08d2a84ff09442ab8d1484a3094413f82a70576331a128c2511a0109fe28f827f0ac6322a28fc5150ab631d228ac4fd0aa2317a27ec3fb0a9631221fdc3fb0a8a30d21fdc2b30a823092159c2a50a72303a152c29105662fea0fbc16500260b8c0fb4291854a0a445f343f3900615f40b286c30b3a0fea1c2c3f3070909e627e827883db07b4319424783da2dcc123851f17150a960f682a50a2a2dd224fc49f0a9d188e311854e8c53127c31446698c4618a2333cdfb1c1919966fc8e0c8cc737ec70546619bf2382a32fcdd71bd119766eb8de68cab366416046539ae2361a328cd6f1b0d193e6b88d848c9335bc6c246479a8e3572322cd1f1a69190e6908d368c830adc685422f98fe08ba31fcc81045d18f662a8c688c77314c634463998aa31aa31bcc2b187d002e0058c1a8c6b002c60c463396e60a920f6c63303da2d22319cb4516bd0a2e730828a8573397c14542b19cc2399214dce5f1cc9085610a8c0284fb0854600400b842a002c602421b84fa2fa210ac63305360ae4158821b042a2eca319c27d17d918ae13e8bea8517398c14543ed9caa0fb22a7ce450a9d18a6721854e8af739042bd46259c7e15ea24fce1b093d188e70c849e8a13385c28446179c2a1422281ce130a05185670885028aa7184c6e642c19b560b0215fcda9057d12166d384850aa636d2242c4851b85184e30886131b42154c6d84613890a36fa308cd8b0c1f35dc306cd610c173534304cd3d0c0f349c2b0cd110aaf094467e42b7999a0ada15acccb05690ab666482ac8aab33141534251857615542ab8cc304a2334a2abc55719c115562aa8cee845f32441174293991e0a4a142cc8d05091566644827e8577158c15d8559190e158464c45598ab2329a2b1cc710ab7316c2a8cc450a9730c42a2cc210a83302c29ccbf705670a445f142a59712091a148c51f0a720acc1528bab170e0a4229cc54517a9147e5b88515968a2d6a0f8cad903e10b0e56b81f085170b0c145854b1cdd0a2e1458e7685870b0c28a854b1cd914561458e74893f127c71785511c49127e24f8e388a13142471685511c45142624f8e368a07140c71585511c41140e24f8e3485830b042a98db8858312146e342bf857e154c6db42bf890a371215ec2bd0aa636ca15ec4851b810ade15b82bd04a2336a15ec55719d10ade2aa8cf6856b0ad415b825119b10ade2ab8ce6856b155467a42ad855a0ad41288cd6856b155c67242ad8aaa33ca153c2a7055a094466a42ad8aae))) (q (ReplayFast.packedGroup 6 0x80c50882048fc3315c12d8c588fbf276c1b68a1106dd18f626a85f682e326140b846398c7a18e462b8c59189e28f4621465f9a46349419587df13b1197622989eb130a235a160c2c10cbd0ab6160865c850b0a14156427d84fa30523bdc215182d197e405865e8e83202c6f24541890a35e46c942b7857a1d4c02181f10a810ad615a8753056e3432246c2b51a11122615a8d06890b121440642bf9b2e0afa138c48913ba252424689d484db09b44e982710e82273a38cc77b10c1195607986548de3267c4cd870b0fed1ade3f089de8d4703e438c46838b661d1430e82868b231a8c4eb455d82ee1bc2298c9dd09c215720fbc00d03ed0b6e16d8884858f102416341d38ffe074a225cdfd1bfe14c422545798d6e15e42c885748ce31a0c4eb443593ba02ac05d84348b1f1af42c785790ce11546315855091271e9c3d2813e9123266c2d2488d933e168a445c403080a04f2444c6bf0b31221e4ef85130975221620182969103365415f487f89ce169243bc053005921d623885f6831322f44ef40c3818606244e742c38586197219cc335067227a22a6c2a5056612a43b58bf287030e044ed405980b215344ea406180c2019410048739afa21b64068d91090921a64828dfe8d8f01bc03a820080d301a403882008d8b1b1c362813e870335cc1c08d7490cf008400f8759139e1fa44e847e5854623623e4cdd91bbe37dc333866907da1f2422d86250fca185a431c74913a10ce669183391a49218636687650c050cd669283351a45184630882bc8f5f349419587af13b11e7e3d281aa89db1e7c276485f93ae1d0c39585f28b77274c0d38a0303490d362dd857d0d6e0d32074c0e9139d2176326893111a9216e05c81448a87150c4ea45078476141a42ac9cf007a09a4071484d868e133c262484b886602bc21d46f7939e0f1c4e780c10ded21264ef84e103b212f22cfc7fb0ffe04fa1a6c7ff0b3e15d2163c34d053a0b1c14b442d885a274238bc29d0609112e22589e8879f315c38b8c58855f0abc1e742ff93b20bfc52082fc809f013c02880e28ae315942b88144908f36047038d951bea0afc422c80b1bc520b64e9817f1059210e398893b0b61210604689da907b02440ff483b94820daa226c44d120227722e6c5cd0b9604fa41cc14b11a520d63648775933e25d2151c2a30eea2762419c9db06de28341b448318cf2275a417c16d13d520b64e9846b033d20a63cb80030289067e01e819e8a1b2764165850c904f1dfc301482592fa25d23c0c77f0f01208e0a3826903f91bf64ec83d70df91e563ca81448d971e6436547818f0210ca3cac9d906860f5c01c82fc8cdf04fc3378794904317244e8438f939e14dc1c7481f9152266c4ba481b9152206a399c72d0e66175a40ec08b06d5206e4cd83e312e9171634289d483a7171438641d1980e30240e881d30289149e30c85268127067c04985d6812f07f404b8200903327641508302902f04145b6481585da1d2a409c4cf06cd1cde4ea8151037a06d232ac66f0d95188e441888f13d5086e0f88bf513aa274c5f0876b04362ff4608456b8ad61cda1eec56b0c450b0e1ee8654857b0b0c1ee82bc8a0715ac28146158ad618522a2c1f105860f7402187530a8a37ca242c3dd090918ae0f8862a8aab1d4c2aa425183e21d4c02182511a310ab63a982ac8a2b07c4021851518f10ad63a982b48c831d4c320427d83e209f2408c1f104350a4602181f1052108560f882148c13010c0f887530c11156e0f880430ab513f60f8804309f90aee021875303e20aea13fc04303e21d4c13f8d3e8a9f010c0f8854e8a3f07c4021851e901f010c0f8851518e50ace0f8804305650a960f88043054904160f8804302090fee0f8804307f6313231bc00b0c6d0a9e0f8875300860a9a334c56b0cd1127e2b5849e8c5315ac31445098ad6142230bc56b0c2d197e161865e8cbb0b0c32e42bf87ba0afa160c3dd1b360b02406c2c31ba5202e1618dd48b7b16e42de813e900f223c2d8415982b217b23fcc68513ad1fde4ee87f582b608d23f9c4a318c91fc6494892d13d51c664e880fb0a92045238bc7190e2e05823f7c7dd07fe27a2074c0eb13fa03a23f6c0b3028900ce4e783cb0066039216ac9d9065200e418042cf859e0b5409e47eb93be1b244cf85a68fd32e143108b828fcf275c53b84e88fcb381c70484ef1bda37c23f1c04303e20a9425482b30afe2fd23f0c8b10b491f76192832713d11f5e16682a9063d1f46043823d040914164e7803d07ae14123e7c15b036d1f361958d170f9733e468147c79a5a34bc1958cf90c0d1e0e1f6862508b61f223adc901089e277231ac483091a1e742b6c92f124d14ee287856d079d002e0f886350a762fcc20387c7001514ee13e800a880f1dac5ef42c39b9210346e541f1974e052c5d44043808607c420382c28087274c02181f10f06273c29d82c280872764161804303e11d4e3a9875b13b10f766cf8d9d07ba0f644e747c99cce0a2a3e3c21b04291f1623e84628f6715fc5f047b188fa10ca3d1cd0f1a2d1e5e485890902c11e563b488d48f2722c44ba47918b1a042c29e478f939e186c29985950e7b298c2f447138c3a187c4f545958e26273a022c9d10c3216542c6402f805e0114016459b88fe118a249c59b09250f464e7873d0a6e0f421e6c9d3127e) (q (ReplayFast.packedGroup 6 0x27cc2aa41a7834e052c46a424f8a7e1822125cc5718b2093c12582cc8ebf06fc3af49f58e8237d24f9c9b70ac527c667d89d91a1e0cac4ab49ef97c2274c4ea8bf50ed626fa4f6cd171381279e2518c6093971a144e545298a52249a4f2c037034d0a3613d828c93c731ec48a49e19bfa11346ff44cd8d6a1cbc2f943c989e20f2426649cd8d4221224e5c48713a9015602a885a939330443c142f985f20bea4e3c323103127160a381589387211443687c8938334b44c1430782d6189a17cc30705f1098613086c2867b0cf446b49bf8a9612a24dec1dd03be04f22f5c65911fe192c38385ea93770b0c440898a935334c432487090586355c3308d6b135107fe0ff8a25040126e62548c38936f12a42ab49b59a46349432f87db13d526ce30a89b18af6116a4d7cd051a2d26b669689831aa50cc669183311a491c3e3878982935711c44f449a9908e15aa4d0cc770509265e5ab89cf13a22db43f4855a9323185c1014303860627624c7c8a70ad9133613584cc8eef1ddc4c143038606280c180498d8136051228fc51f0aa910b6248842c9317198442287478e8e15aa2b7c5330add261e6fe850b1bfd1d7e13385d68c1704a43af46098c1209fc305896b865633e24abc6070c1524e62aa856318ae093c62c449387ce124a3e3c67b13ad1d4e5f9875313a91dde68789d919f60cac3bb47538a9e1d4a3bdc509040514e624f857b0a711d8e03981448ea712a43d982b68e1f343c6828d170f8d16a644d85a8880b051c202470b8e1613842d2425b98ae096c62c46258a4e1a8c2a4858b94ce162a300c65902c115ce4ef83470e1d15360b481608a730fb422d87628697189422d42bd8ae6180215bc95712721532149c34b12ae24e415b41f1869624e44ab829280870d2c49c89570ef60af43a9804303e214e46c6422f869625ac11747c992d61f223f1c95712721f8a2b5c96b0ad515161a5895712721dec2a2460b8696182a128c95712721dec12845159272255c28a46478696191a247c34b091d0a4649c82908c1324e44ab86088ab724e44ab855a89fb24e44ab84fc85770d2c4ab89390ef60aea2a7c9390a9d147e49c89570a3d203e49c8957101d0ace49c895705650a9649c82a4820b24e408244a992ae12a21fdc95712720fea31bc9570c6d002e4ab800b18563102153c34b12ae24e43bd82a687db25ac1f6445b92d6116a4c1c34b1a8526064ab8c288f07255c613470986963512261c9df098628ec25d465793ba195c47f891a8de71c1c384427f92ae0d2c49c8d0f04fd080e4b586290f05026e4e981490b76026c101450b889a05a43cb415382a608ec28586f3046125fe00389e891df25c4477497b88e6175a0cfc92f13b211cc498819f13a525c604689da92df11342f045618ac20a12444c9df12fa22224b6ca4505f117b635084c4829b01cc028885a813b22c42b64099813a02640d34143829a050c2f6496b92d6277472789a71ca125ae72784e71ca10d2e69c89db069634ea2afcc510abd25a611585f292b3277c45e85aa85e70c3c52f82f284bf16cc4e8425b84be096c0a2468b8d1605f44ea4957983a076c60f47f39886313c3f944859be235f4242495580760ca417f450d807614324a9c8451be9253e280894e92a3158c2aa494f8a0e05140458204929b315c1258c589297273c04483d701d1250e13487d0928304fc2cf8602927b21ec1ec83b8927724e44e88b6d0fd20a9211bc507046d205e40b89399682030c5a148299872312c41449358912346a499c79b0f4204fa495c92f11b9247e35d86bd027d095616682550fb9246e21f8a850bf120360a588d4877f0efc4064917850a318463b489d81360512242c86d1bbd01be1b3806f06dd0ade3bd848503e21d4c02185391b250a163bd828485271dec15b422f8ef618e4628822f18ca190463d86450526123c24486491a360b0c69886611a8a22742b545558ef6155248ac77b052518fe3bd863e92271dec11746098ef6182213fc77b04fd24462da887b10d5243e3258526921b13442d24473928211cc4ec490987ae276a3c2c36f06d60a843c24903898e132c45148f7899617da3bac7fd0ee923d602e805f045923ce4ef88f18ffa169a3b0cc650abe15a43b048ef89a225f40fe444d889a1d6c0a248ed897e11741c846af980e1abc6044829894631822ffc75b1051133626685f68bf727742fd8a8d0bfd23a66918d2502be1e1a414c44d1051238e361877d0bf91ec63d889dc91c30b341fc48d7847e08e44f448d3802e004417a48cf9a460b1469248cd93ba121c1b8447388e624c44e9477b990a09b464142158ef608544658bfc842b085460a48cb980e30245fa8a3517e523264698a8d11a9230e268836a8c4f189c3168160918316cc4e848bf89a212642d5440583aa10140ac48bb8d0a275a45bc08d04d207f451b81fa8053011c01481a6916b22c435848af8b421e42360c0a9015a0db205ec0bd016e0db2172c9cf027a1c04172447b8d7e1b044ef84e1068e13ec23d437193ba13841b848ad91ae2a0446d48a58b86171c09f48a3838606fc4f448a1828a141c045889f80d21b1c03080b4913b355c7038d6b1bea3604440884490170b2440548978e9216cc2c6484f90020d821f7c84f07dd016602c89d0910b02441794861811a07f2406c3c913d1202e1e183b88fef) (ReplayFast.packedGroup 6 0x223454887ea8b5b1afc4be85ac958f27743508ac585522332129c2cd04a62b0e04581fe958335b432982c30cc219a4145834b0c2e2afe7038df5108a220455eca171b052aee26884cf0b552ae60c5850f14120c7255bc4d112fa130a55ac92f0a5d1a1e34389d6937f2fcc4ea89d317be15fc4df48578cf6274a428c85110ae27aa559c769104d2ac623e82ab0629010e0218d4a8a07184c2814825905226821c7c091011a0e3a1b0cd7f10d90c16150830486871afc412407f8032019c03f433f91320d8212ac23b047a095419f834302892a960458aa503fd14364ec846b0032006c2864aaf8d0a275a196c32d11ad21861348860955b01b45524aab811203a2554c1bd029e06da553c08301d11f4e4be8786867323a412183388f0f1ff440f474393ae1c9c3a185f28e0b27540bd848313cd0f4e3c389de843f1c143e9821e8257273c04483d30256038a41dc9db10760da2552c9db00ea20ec5524761986e1fcc6288760954b01d40368368876b062c44c83b49053205c3158bfd139230e41fd882909511d7e3af89d29547381c101c6170405292e292850714950a1627e8284901f310c40741a5834a274a300c6010e05164e2c9857483a319ec0be89d2839f003417180850bc907266038c0903a2274c2bf89d5039e0722550c6c90b4d2a7e0ed86bf03fd2a764ef87fd0a5513ae43d87fd09d523ce4ef899b11e5279e0e0804d099105ce39d897902e512a640b862b17fa27242a584a913ce30bc27e84a30ac128ae0c585968fab14245158e048e0b1c143ea821e8f0f13841c844ed89da244219dc33b0f0d13d627a84df14b502ae18c80ab06292a6e109820095330abc18a425d8456097254bc3eb0b3128d64e7826914692a56247864884a70c8c19482529527053c0a24a4b812a08ca199c5070666235a198c6910375096638083b084a70964129415f9382292c198815f04b62542547c4d717e918be5c2862f170529ae0ae891a913f141c44f8144852b111c5358294911b277c364888c951b0f841cf4a898a0e04c446b44e5830604f4029838a839307240a240b7816e1392543c04d06352a160268318950704ac098814489cb02a42f041c7838e27a213cc701076d00262728281001109de13c82768d331c041e583ba830706140c1425d82ba1a640d7425984ba09640a2455d83ba1572540c407139121a64348dfc80f7077c03d43b387ca0eca44fc087113d29fe059850694f304c4035426191f223ec1304a7780b214f253ac2af063529ce270815b04591fd627087f494e311ac14141f38e9207ca1abc357104d060e0c1813c94db014c33b4a69916220d248acc611229299e23988a7124d10fe2fe8a73087d29962d984cc94c734c43234a6192a215a41a049ed88e623523e1c7c3124d0b664748169119d0ac6687832b13d90a5e16c829685170ac41454a5d8702184252dc1db0d7e12e252cc1d9109927de2358a06850b15844fb8284940f00f4503451581f2145252bcd7d057d29462468d1a949b35fc15f49f993f2233a49bc27311ed138e22989eb126e2362202c99b09c60fd20bfc17f080928461618a109497343c68288491a2e33e419589c08573024c0a2429b85360ae2523c0350a2529164e888990089290e5c28627170529062b98a5307e910ae2158423097128fe52984ba947b04142a54a3b9a62260251ccd5f0c1928de17a830a87eb0d1c1fa4a35807a0f2c0724a31899e02341004135970a04d45c14a2b9bb2184a514ccf91091279e6178c370aa6279a506cd6d1b011e8e3d189c0909315644c18d0f0c0d116e701845a868330bc27e84a312a10cf6267884884ab235c1a0833c84a7095412987dc9227181c4c14785890a380a2ffcdfd0bfe37fa1a8c7410f910a5e1a882968e33276c1eb8784892703cc06f84928c7f03840798718856b18fc15a470992260ad2320c63f0c810fb6489864085630fb4158429b87da0a6a323c7090c8d28063848d5893031c246ab427d84fa260210ac2151301245663e89148f07304c3c149c583aa2712266c4cd13ad25564aa89d8912f225c4e8465581c2195213bc26d04ed104e2068412938728344eb43c988e20f22179c2f3139d25a606189689237246c4ee46838d0627422b1c8811385056650081588aab158c2aa4a27899e22da511c347078e1ca2510c8630be5196e4d2865b0f11287e3a487908cfb274c0bb867c82f305e40bb813c901f203c2aa4a1d8e761cac22949919c7a264250dc22d00ca08d250ccc610ac1282e1a38a029053282c414433d867a141a50bcd5f1acd20f650a826d144a20f42f34625829607f228ac9d101f61892142c515050917be2f78a870b8101164e885a113ba2694022858d0f221b0c48d85fd0cb21df42934a158a02133c450458b93a2149c2c58114942735ac1618d8114232204507cdeb13ba3764277898a8e8f19843a349fd8952154a2b1c55b0946158a2e8c347101513ae3ce889909d514e630b86150a7106960d289fd0ba1086e10d8782930734bc4c14529925e1a3434789330a5128362d987490999282e4fb8c60940f0f2c1824a0593aa2fd43b5827e94070f0c1db457b859e1e32183cb8517060c1c3ac445b893e18541f6857b0562116c14542f993b200f41ef847105f128060a588da93ff1d142f949fb838201aa4fcc16b11d127de2b48c4293e7)))) (q (q (ReplayFast.packedGroup 6 0x1ada21bc473033e10dc03b80a5027908b64e88287088e12441164839829620e454888d892db053c0de8a0882a30dbc239896d13b1019602681c10375011e0ad80470fea29cc032815094fb29f44ef45858e5e16124bfcd731aea0ddc4bf885096572cac4ea411f8b42226408f4b2b890e06ba589c13301c525b64b68b1296531a3c2cf4b2785da17da3c4c7490f112c964ef84e108d92c8e26a8874964319ec4e94a37946e277a374c1550dd12c7e26881588caf195c4ee46ad838a1ab44e94b1d93ba145458dc69f0d361b0c48d4b199ae60ddc6ba4a85859a121c54287d6962f0b34154831a8cef0b841648676816b276c363808b155a02d258ac47312621aca582c32316092c4e239836f05f52c464ed808d099e17da587c93300bd2c364ef86cf11e52c2e4ef86d115392c264e8861f112a1632537c8dd14de23620c6c513081a277c47987fd031915862ad84a30ac11c5638a89d093470a8418145a993461d444a385a88e27186430d8713130a1c4257ccaf913bd2c0e4f5898504390d8e11d8362952f21446ba49ef86460ca445044a98ed612a232bc9490cad225e1648a968b0b161417941cb839627a22f3c57d0bcd1f1e401870c8f1b37ac56041b393aa07040d947358afa074a349c9df117a222233bc98f13b116664e8818b0b42225a28dc68513aa299c33d89d285e3051419d82a90a1d07a6440886d03cf0b041a841e58cf6275a0c6c18d13b9068e40b89ee826f2c0c4ea89d903aa075c17881d9116204dc09e89db07860a7417687c713a611ac0bd86b31032068c26885f700de079428d81448347076c4b941378ffa22c40ec81db161222c40ec89d703b6166458185c909a204dc02989d4826f27540ad847f13b2276c1e1818503aa075c17881db0cee0e2c0da89cf05021ae439a826d13a6068c23580350f1a1a4c09b83a503ce20740f44b0991e62772583c9d308d606f40d04aa39bea198c5514b0585420c020f4c3751145079e0f381e910752c0e34289d691e3354c4fc89c085af277c21d835f11e106060c082d70f19033e06780cd06cd28264ea81b7141206e2580c67b13ad0cfe2d089a5067d1dc64e885a111321d242e4858c8a9b1dc42a681c887670b241d9443f887e277257fc1db0d7e0c2a57cc8b115f118962c480030e710546312815102892bf61f1883495f711ac16587c495f325f44b94af788220bd257ac9d908d600f42b24af39bd623946f64a7b8d1609c453d89e6956f0d1c27d8ab6846312442d082308faf1f5c0a24abf8cf6299c4e94a119bb235b43298abd142115ae6a98d6d0ca60b0c3308abf0ad52bc6031823294fb266c4448a7d0b4d2b664368a39947235fa477c08d03fa23bc26785a4947f277c51f84be94bf19e44e94a338d7e1cbc35c49a78afa0bca3e7c9d508fe1f3a2f8c9d914be17c21d3c3a713bd1f8e4ef83e30a551d4e0bd859a89cf205c3a942b78fc60adc4e9435f89ce269c4ee411981fe03f452189d0822f046408b829484fb09f4603821510222f845ef8a331811032606180c886bb0d7c1ae4a9395b2273a162c2c513b1292e54989d4905300545254285850a12a2272c4e513a9206640c89d8806700cc4e742b3856620a2412c2b310492aa634089d686af03cc1ab4a218186288254cc0df035501fe010807e93cf279c4ea41cf83be073a538caa913a922ae4558ab282e7223c0b941f383e62742533c2cb14e124de2358a6687b70f6c49b43f587ea277a520ca4113bd27de16989f689731a144eb433d867a277a236c9df08da12e24b9c9df0b562a2c2cc489192e6277a3a7c18b15310a5614a89d085bf0b7c3a7429788120a5a39cc7391ae5222644889de883f038407a89df1336107a410c023003e0722116c22b0e9208b237cc9cf13a619f4352813c862b251437c40a790421ae203cc4d112fa25c4411405f91622ad2013c0a7004e01e2024c31f00920c5202dc05b00be07fa2c9c8b1111115de2bb85928d271a4c4e94aef83b613444af84ba95db0afc6bf8aeb9a9618322fbc5f713b52ba6454889095432a844ef4ae785520c72516c16b0b1126fe51689da8ea71d4c4df4a97859a0c7244eca9713bd18960db804711390c7618e8a09063d0d76151835d0c4a2352572c9df137a15ca516c4cf03b2235e4ed808d06ce0dac04b80b3113d1dee7018e3b0ef510f64ee843d145a10e231ec4690c79176646b85111146176255dc803100206ac4eb46db93b602341b388b115751b6636d86d905e52b8e1e283bd11452b86151836695bf08ec0de817495bb138452c4adb8546203239ccd7507021ce249cc3810c920b0c3308d81110221146fa8e070c520a6c1a585091c0637c46ef886d1afa359c6a989390e1d13e627c83e50771238e07f80fb13ba2524471481993b60a8440c80b90fbd17de14e8366836701340d944f389e617da56cc9db078e020c56b80e906d601cc3f64ad793b60f1c041836695ab1e3c0b04a5f94be16ba40ec9db09a60df440e456f88d60bfa162c161058a15ba569c9db099e0d1c1b34a6594ca275a568c1d905192b1656289dc952713240db804d15252b3e151836c808f06dc02381ae945f09740d8ca2f03610c3e39785e9061e14cc2c286c295932b244ef4acd83b61afc28c436f926224bc4e9803d13b100ce380803302790156037805506dd2b2e4ef87fd1593) (q (ReplayFast.packedGroup 6 0x1b363078a391b060afc156891083cf360c6be8541057e079a070c0e101e60bec15186cd104d204e046881280e301c457849a78e5e269a2e2c4870b892ed60e0804d00d52e266818b88976704fc2cf877f0d952ec624881ce975f030c1d84bad801e1a9c0a045858b0a273a2d7cd050ab1042608485ae94a70b4c1e58bac887327742f08a5308712eb627d8258960b2c144ec4bab93a222642e48b538e9222ba465c4d116a51a1e0c3868713a911d64dc8c09180e27445b6847511951ace4e9817b08d61aca483cdfd120e37fa5a6c46b16992ea64ef83e31591233e467832b13b11fae4ef88010fd52e9e473864293ff16cc39589fe902b02fc40a4ac38aa22d145f04a49847a2b0a43acbf310e925be4c088e79a1e345a18bc31b14920c5a465c9b90f661d923c1c8e712dd15462a889c90f06232c2a54ba58d0a275a53cc69114f205121a8cdd91ad6194c1618ded1ace2af456088811bfa37fc3b683510eb62e5a0d8c1b113a92e8e05e86c10bc106be4ea81af09920a045a78690974313444be84be973f0d7c27085fc973b136426f87dc973719ec4eb4b9993fa128c48b4b9790da18946be486393a22db44314b9587c62222431c7e90a9d1f264e4840716f51ec63a087c8880726dc20385568557100c15587b0887b277423e843c8acf159c53b433390c617ca196c32d066e141a196c32d06652e4e40b87f2972313840ec8606971f310c2518b8d9896245216bc9dd02b614c416b4b7b820a27243c188cb147921d65bc8bfd0f062d145f08a3c8aff1d944dc8be10afe21d45ef4b438c6e2d0a58ec553102e18e43f98b7a88a322a42284437925e10da500c69d16390a465bc8290930334cc4c046479a662802321cd330c8d123624686429717123468e44898912190a5c4c4891a39268663189a084fb09f461d4b8784fa30f2005c27d0015085610a8c3a902f085461e4553842a002a15bc2b70aa5155e15b85568ecb0adc61c4551902e1542315c8170c5504160828550861f0c3c4e745618eca04fa023c04713a90ace1598560954f0054553430b8616277a414c01910510a16159828495d32ba44ef4b3d803e2cf2479c8f313bd271e4e389d890872624421463d84d618f22c9c59313bd2e0633d89d686af03841ab44ab89562762143c05904560a1a290c521139d295652a89de8dd307543744a9981c22a62435c8990b3e21aa25cc67b0972068a5bfc79916ef1fec4554b758d2213220d1cbf504fa086c5ba8c6d0e12278c0d18b76968718e45a14b7d94860fea5bdc9e30e112d0e5a1870896f304143154b77987a30e42af475388021d4a597cc4309462cba5bac00b187a18e25b9c9d714cb1d2453245c384fa30bc0058c3b0c7113f627e85c28c632e143188b82839f004c0e74a2f93aa08ac0ae8a2e895f12bc4e785b313a1282e1648a0a96e32c4409e4a61811a133c2e3480f92e201e42fb813c895f12bc4e845c783ba208a2e1ca61101d12be5ba85c916e227641e585c70d1a170c09f84af01860b245b98b7700020b7c09e81dd0dd12dde33d89d296eb1a144ea4b73895a12cc1d84b718b8e170c346813f07c62d02257c9db095e030c4e885c9144512be25785b313a117be2f789d896d70f8c1a144af895e19ec4e944af893a12bc258899b01862dac45e8165068620040d54b6b810209a404b82690102276c5b4ca93078e012a5b3c08d1045140e28189b08ce308ac3384b658d1e275a50fc9d1114a287a1abc0f507c60d5a15cc9d3054211ac15c4a399a96183c51c4aa7939e1c045534b498e9a1c524c1c9df13ae16cc3f348758ed62752402c80513bd098e009800d05da098a303c4cf09f6100426243df9306343c303427387be09cc43a49bd9692276a484c9db169226f22fbc9090bed2d8e24f829a96c3277415588cc96bf277c4018ac896bb19ec4eb4b5b8cf6275a2d6c99b0b591e2e26e80030f152d561a489da96a725f451f4b518ed204fa5a7c37906e6228a279c4d504d60f142794b4d85a613ec2314b4b84d2146239ec08d0a2d148639e852081bf038406f8a5e96530d7c4cd846c836306c40d74aa39a1e190c322896b091124464228aa2833b22643ce89110d1a2ca2036c07500da0db20b3c16703392d261eb8b10865f0cbc196456593b200f423583cb05a615925a3c68513ad2d164ea8bf30afe04ea5a1c76113c512ae497876909552d063cd88aa967f13844264a55897e29541c8430b8d4e0c2a59ec01900422282273c4e70aad25b64b689d4894f10341af84a711212cee395873b13d525063bf8940945b28b439c40af93aa27742988371015e011a54bca971ae52ce645483428d53276c1a786a88abb102c2ae4b37878e0962321c6431a1e346a2a5c8170a952cae0ad8b2a966b13c427b89e8935312243228d1b091e26a23b7c76f11fa29ba599c2af087d04ee5fe89c882730f2c12c41238276048c09c89ea921b02341008a31121923ce45488f29663020c2f24adb88e62b6a3bcc9d70e9217ca3b2c7790eca25020ddc8a303752cbe6278c64956b1e7455a4151925e0542357c51314cd19de16e86768a9b1abc2a6451f985e128c28f4025911600941c544a997ea27544e98be10951161629385848b571b242d54b2d89a225c41b3445188a227ac4bb8974917f1d9446e47f18d061fc235bc79d131d10c626888bf0862) (ReplayFast.packedGroup 6 0x1c820dcc1db0be5065648188a309b212fa036c72f03ea17cc0ca84fb1c1e27641958d0f0d2e01b433d81a30c8a33ec6368be11022086c40b87f313c624d453186bf1c7a36241258d4a832b07d44ec806d13ba01642e88a2b032a383c4538a0113b20b2439785f30d7e120c2e883e5068e0a240ed83c3037205ec264890311da136431e88a2832b27640368b6d13a21fa42e8818b0e5e07d42f986bf1c7a31b41a383c31b12277417c80030d4604342a38bf5181212dc4ee84ef1bb227641958d0f16f22ff44e48b1d0c8a33ec40b87f313c624d45318d5f188637ac6a58a3b1ad615ac32987770586283c4408d810e72253448b8c4b137228f42a786e517c22d5c0ca885c85f32764164806d16da2de40fa85d11456357c39785f30d7e38f4636832b1a1e0f0c6c48cfb13ba0be43b58dd9114e1b0c5008bf517fa272440b87f3163a278c322893514c6038432482c3141e22046c08d6b1476352a17cc67b13a5092e4ee84ef1bb233ec687867b17c2204410d88170fe6278c49a89d30ed62fd44ec832b188637ac51d8ac11aa61ddc5b686fe837319ec4e941958546204a070c9d9145a16244aa83290c9611cc3f2830280db01b42df81f5099901b64ed89d90656343c34b810708c238f44ef85bf19f607d4397805900da13ec2788c6d0be619ec0d1868d0d7a247c4e98be10436191440888170fe6278c49a8a6319f6343c40888170fe6278c49a8e0f13b20cac6218d4b1476352c4ee84ef02fa1dac25b889313b20f0c1648bf51bd6357c4a08d6b0546194c18189a704960c941938c4b122e1ddc6a98abd1ace376415686610406381c6fa8845057e35f46b98d7503720dfc355406d83ea1a342308e3d13be16fc397806d0d7a17ca036c1070b3e357c4ec832b1a1e1a5c5fa800b0cf62f84408821b102e18e467d87f30c8219144e9817d0ed60f0c1a382c91886277402c813f112612dc4a082a30606092c19283270646352c63685f3091e278c0ed8935147635ac32989a71896245c3bb8d531ace0be4707851b08d6120c07084c9006a06540df86910a2623dc5ce809500da08ca17ccdd9157a0ab44ee84ef0cf6274c0be876b17c22fd46f586cd13e2283c4a882bf1afa35cc6ba838103720dfc34886ab09920be44cb49a78a9626e2230c1f50d7e1cbc2304181830204f23e9c6bf0fa5248e5d088da908f26e45c747c393be100427d8a368ea3312c57841f58e3e07d2390c68d0fc51a766a58a3a8beb2704323411d823a13022f4c3e1120516063618711061f29bc2688ae084bb1c045114103914e24bc39785e9134e0c3c0818a6f0d1a2d420fac69d0456016433d89d314d61a7433d89d300b216042418a2f045607d4490892304ba211c4ef84fb05ba05f434681070e4227443a887450bea294c4ed8b2b068e246c14488fb11f2188c18783c705be1d2c05f84f90a261f0a535c9cd13b91f0e48184c28b030974390810713a231b434e8bf516da2de45fe87c9170e19ec4e9876b17c228f44dc855f13c61d246218c4b0f8601641158d4b03462a8c24788471c1e38f43468a531b122fd45bc8bfd0f922e1c33d89d30ed62f8451e89b90abe278c6878a5102fa2cac4ee8d4b0f9a357c6b5865313b606e46c08881058237642c04a5390f624e63ce886a908f1a741158059020e19ec34689d3139a2ee44ee425d95f209743a489d086a3357c6b586531bb20ab46f68881108a37d433389dd1abe0d441018d531c0e270419a844a8b0305f427789cd037237ac3dc425d8d3a08ac02c884713b6160471e8d0f19f61a745fa8b6d0cf62f8451e8c4313a61dac5bc8bfd0f9226e462587c31a06345c5c98b8f126a1ddc32389d90656002c5c386390c8219145318059045627346f584ef1bb20974707893913b2343c67d869d17ea2db433d8be1147a310c4e9876b16f22ff43e489b918961f0c6818d1717262e3c49a87770c8e0cac0058b870c7219043228a631abe35ac3298059045627346f584ef1bb2097470787d302fa38f40dc8d81055a19841018e071bea211415f8d7d1ace354c6a549399b122b046a98d4a908f27744e6867b13a516064be881f020e1a341f141b98b0227344538d731aea0e04312873906f61a4447f8a7b14d606e237fca3d176d160e52887cc8717340c423425d89f6061c67d89d91abe2db434e8bf516f22ff43e4822b00b2276c6a5838b13b201642df848304ba041c346851b124624944908401123627744e887510e8a1bfc435438b9b120b4c1a383c313a21d246218b9318da07940d1838b13c6274c5f081070d1a27746f584890ed611ac2c08a3d09de2ee424789b91c7a312c6ec87c31a06211c6b584830a3606cc4e38583081e051452989971271072e6b98d75145a0dfc1bb81ca976f26e45db4bbb937227f25c6cc3717192ee64be881a898323e447d84c10c46210a4e6c15b090e06c243ac86711d1211e5c5896e8f8731b457847b98cc2211a2b5cd4b0ad50fc63dc87c283eb05ec1f841ef83de07d42dd4717939a277a378c5070de119b623583c30e2d15be2b789d88867028c219410596f204145fe8be10cda2fd223ac87517e627545b689cf16ae1fa42a7847493e7310c25189f2972f2e5c6ef49819b022af41c088f08f9b28ec3e68980908f211c1014bb798962bc62518916922330bc5cc4827947221b2158c2b11451))) (q (ReplayFast.packedGroup 6 0xa0e4be86bf0d1a206a10ec0f701f2233c4ee89cf13b6288c6368b590c56043433d8be10aa2205c0858b8516da0a9425f855f13c6343c60489d10a922fd44128a510aa618e415a8aa314c6151c0618deb1bb2383c277821d1c7a357c6a580f701f2233c6878b6d104a294451d89d11b12276c2b586ff0e1e33e42aa85d11886062c5a94123825605b44ee89cf13b60f1c1a385c9020e1adc4a388a70f3a0c543468695113224e431e859f123e21e4437859d03a60d640488591031a048c4288acf12550666141810703310a0e33d89d284e712fc62541c58d6a28820ccc16d13ba08744e7827313b6288c05f8e3d033207140bc421d8d7e1a345dc41c5939e276c1e3834705060294409419982da04ac1398c6d033219ec5f0419993ba24bc453876f13a22db46c4876b1a96383c5ac81990c56154c2a888170c72357c6ec876b1a1e2774138869f038a2fd44f3854b145a26e42af89e3056a2a8c24786490586283c4408d811ad608742f584cd0b05066649381990d0a2fd20ccc62b0aa6154440b86391abe27743b78dd91a96343c2778deb0a9626e42af89e3056a2a8c247821d01fa192c47f88d912361ed432c8cf9033108763158551102e152c4dc855f13c62df410e42838ae6276a139c16d13ba041c34689db139e18f42cf85cb078e274435e89db114e24bc386858f068e02442c04199899a1bfa0cbc6b50d1a2ee20c6c6d31086114a0c3c59f04e505061118229036104ae4e789db068e0b741e380590282041c0b689dd0f3a2ddc4ed86850fa6120c02c891f030e13240d58165032e273c198818d0255065e33d89d28283288c14484f9017e030428982dd09062e940cb817b0506050426441978cf6274a0a0c4690326240c451814109b20fa2095c2dd09060d1c231846d0976065c0cc84df120604ac1f080ab0d21043e35a897d0ee90426087810882db13844ed84f5068e232c4e783c7087611dc4e784e113b613d41e3834702b6016424382df02da1004204840b0df61a8412e8165010601f455a868d0c7a05f418d443b93a62174151881287831e5c36b431b97462dd20b6c68d068e091c26384cb09c211b452d82df090e13d446583c702b624bc02c831b068e091c26384cb09c211b452d82df090e13d4465892f0f3a1ff43c3879305ae2b145b08371055e19542e6816d02ca06aa18dc729018602fc083881b07c610ec5628b61068605b60ad8179027a056418d8905088a1aac35c816d0e4e1cc41e044f5881a22c4236447788ee29044ed41e79ace37b430686cd03ce37f46ff876d0eb61892271c903036911de4cf88b10686200c40081aa885705ec5a6433185ce11da18dca1b06610a3e1648258848719ec0be89d282070a3c39189db068e009c14786bf03b628fc2688aff0816102423d86bd0d7607d427182431266263c4a3825d02062742121c02709c21afc4ed834703b628fc26384cb15fe109c35a842b02b601644ec82c910160a2418d83e506460c9c19487dd0d5608d450d82430289138e1a38027051e1afc0ed8a3f098e132c21586bd0d76056c02c863d0cf61a144ec89d3036205f4140827b0992065416487dd15190a3e14785b313a10a3e0fa872f0be50916122828e879f277c45483e30b5909ce2bc813e80db27f4578402793ba009c4ef86bf0a56200c40081aa804f009c6af8d4b00da37ac4ee805909f6383c636868d09de0e4c3428d0f0ed62fd413986b50d7e1af471e863d126636244c7867b04e229ec5f0821b034605f42648811102e1fcc0de89e30e722a8c247864916da28f42668a510f9a35ac6c08881058219841018e071bea376442242738e5e07d42f985b313a1092e1ef8d52804f009c2dc86bd03ea1cbc2f9402793ba0f3c01382dd0906276c12f884703b60d1c351806d13ba07d402c8393125e229c0bd876f13a216a4139840f08220974081824b09a21b744c489851742187c30e85270c320984389835f09be1364271816b0cae13244a282a315c617f402a8a74879f277c35f897d13362562139c9dd13a216a4036839302f6229c1a382dd0512120c12f86bf03b607d402c8aef097613d40818903075e13245158a00804f009c2d989d0804f0f3c4ee806d125e211c35d893318da263c4a38271114e1a5c3b783931c1e1afc71e86b503b6276c1a38dd91a1e13bc3518d5f1bd607d402c802713ba01b43728604804f2744293824b144602fc013810f0a8e247c000876902f217c426485d107ca0f8448182730329009e4ed8a2316da2fd45bc8bfd0f9202fc1a38d891a9605842c48a2b0ba20ebc67c802705f213240de82d8879f211c35f81db0ae6276a125c72f05e61b84081421d9bb2357c1e78589122e192452887cd1425040e453892f0ede1814293872f0b0a040c36c82f3043a223c44188ad0daa04341254847908e16cc4e8484783ea1cbc2f947e590a205c23ccc0ff0b091bfe6878d4b1a060e2c68b8d6b1302194c4dd46a393ba01b44538695035518f6453863c8d2b1e643fd8ab28c7b041c5d941c580b21a540e284c88c0b03e407e821c80db01b44ed44cd98862eda25fc765080e26e225bcb6d16f627443f4893b08c32de45c988470ed62f7c3b28b8e85f32e4c58e89e3135101b6397806d0d7a16e40fa85f280db01b44e189d084971814229406d80da16cc4e8406d93ba01b44ef86bf020e) (q (ReplayFast.packedGroup 6 0xfa40c5889907710fa64ed8347078e22b446a890b0eb60a8c3b481ab13b6200c2ce808d107e1e2c1b643cf93ba00241a3833f078e0f3c3808aa70d0a0eec06283e8888705ec23f868d0d0a1a3c083856907d2029c14443cf85be15aa06fc44313a6037c1e7844313b60f1c21189d30c9a24fc55b834711920a8c40943cf8cea0f3a221c9db030e27741a38b9088472afc4ec41038996038608180e081ef349407b87ad0f52108a09ac13508861d620f4cd4b1a1e1c3c6a98d6d157a194c0f48a3912ae07742a38d5f1acd15c64348907105e112a29ac9d30a6a1c722b5c9dd0d422d8409e45699656011c02986a6861f27641eb82c7160a1a9c0234237861e236a04ac095046d15263d8886d1472151c0ee89568a8f28e46be89570a5703dc51644e393b60f5c1718b70899727442e481f2897f0b24501447789c2056c3538a73015e011c3508057174511b64ec83c31345117e243817d13cd116602989cc88771a3c48e886a886f16cc3478a52884b223c42144238d8629ba073c0e70cd6051209ac759089204d21f4c17b0d56228c3e743db84c2237a1bec7bb0f7a29ba1acc6910456292a19fc46907b50cc635a874904e9055e3158bfd02ae153c25f8750862b18bc5c28b83023218c43168b0281fb273c2d980fd0f310be63258a4282eb239c323413393f21e8a04cc9d304d22e145c1813310ce1d642838691029202640ba42eb9bd61b32147c2cd176a05120d3c97b034d0a0e07b8956849b273c1e5829d05c9090e4ed84c9035e1c62117cc590482315a080c023004223a207bc0f701f2233a07fc0ff0202233a0eec019003623a20d8c0e1030f277c35f8af882db2d3c38c415795021542095ccf914521564323412393b6077417189088243276c45189030d2202241be836a81c30764070410f90f2210a086c2a30cb9042e23883da820f25f41f18a6881c7220471e898a81c32d6431580e1021a19ec5f08551102e302408389b90abe274c0718d8902162e1407b80f9119e043c6a589db139e048c4ec84b919f6343c51182df0c8a27445b68c6d017e1abc24785470a92278c7078bf5126a209451d87771aa6055c50882831c79038e4e8810f0fa638f46a580e101ee03e4467812319f6343c5ac862b021a19ec5f08551102e302408389b90abe273c4e98c6d13c624d451d89d90972191424789db1bb2042c5c284ef00b215245fa80e31c1e04840b689cd050205f4095842482db37ac68780f701f2233c67d8b6d1756209462187770aaa354c4ab816c824313bc07b80f9119e1f4c71e80e31c1e2fd46a58cfb1a1e2d643158be10aa2205c4dc855f18da278c49a8a3b0972191424789db1bb22c946f58d5f1ad6194c5d58c43099a1ddc6a986cd13e204820b6cd6d0ca61b32090cb6d0aa9038e4e789d313b2276c01e83d702f611ac53382cb04860f6c3af89c70ade02240718b9d00e22152083c9d10a9615245fa40e181c219ec4e940e193a2273c083812313b2043c4ed81571b12229c4e789d9007a1dac27789db07ae343c1958a2305920b7c5b680c3017e357c58286af1c1e0484453858911fe0382090c16d139204844cd8b391002200c0d541219bb2352c6f58c6d19f618ac71e82f91c7a376463689db068e273c4ec803d07ae352c67d8b590c56154c2b486b50ef209b43968be10aa2205c11787651622204c37786eb15ca0c1c37c817905d610dc090416d96b218ac5fe829117ea046458d4157868e0f5c0b68b29164a2ce440088030355041e08389d0823f1c0403e4107974a2fd408781b116022f84707876b18da1f4c71e81570246061c2e4810f0d6a1a343a48107023d061e6af8d4b13b20cac67d8d0f0c562ff44e48b9313c624d451d8d6b13b6310c2a584cd0eee354c6b38b6d157a273c4ec84b91a1e0cac322848f0ca637ac45384ef07ae2d646ec86cd055a27c450782c90aaa0afc08c8d7d0d86038208fc59f0b42269419f811f030e1bcc30041b1939e2e94087812313b601640d8424382f6117c22c8af516e906c64ec846b02f6229c01e83d709060b2c26486fd037a15c415181690d86246453741578246043c3e989cf02b601645d289db164a108c0d8824309920a044ec812b964a102c20482c9068e1a642f48a3e821f04ac4e8810f13ba276c09189d9139e01642a48487058e055c0878549024601642e489dd090e273c4ec803d13b60f5c44c84e102b627345d5822b050209ec3c88243046213240e1834705922c143488071155a252c126807509960e743f741578ba2288c1a3825d07c20f9437d815702ee138c123410f821e274210ec9db068e273c1eb855d011a2c444e78701146905b6204840b051d04b623f84010855043e4ee89db139e043c51186fb167e2772095c67b13a5038e4e985c9139e0f5c35a874903a209d42eb86910112038c0968770821f048c4ec89dd025601644ee89db1c1e37640b6821d13ba13846a589cf13b212e41958d0f0c8a123c1648d5f13b62db42e484871bda0f5c67d8b590c561dac01e8b0518da2e945fa89cd17fa08ac3e482430cf6205c26489e70e6e2f843488a2d130e1d640448649104a1d943bb855f1aa6278c6b3838b1afa35ac6c082ad057e21143a38e3d0d7e043c13a8198843b19ec4e9419980e2038a0b6c4e109e904ae2008a671702274a091c16d0256066410e812313a1) (ReplayFast.packedGroup 6 0x276c6c482df1c1e03842e8818b03e613343bb8d5303621afc4be881f100620040d540eb93b233e4497898f1a1e25245fa8bfd1392205c31c83ed0cf61a345f0817d0d1e152c08389b91c7a157c4f18489091e03ac0618dd9044205644128deb0b06340c5608d171aa627044898d231a4a15543ed8c430d6a07143a1808d0e621bac229823681d7352c0168187022631b45ac862b0aa61dac041894917ea2ff44e488170c720fb45f0854b1372157c4f18489091e38f40be82711a1e24bc4ed8b6d1b120b7c2d48347078e229c2778e0f144613c427b8dd9044220946818d17044a2fd43b58c6d104a340c68b8dd91a9618ac2a98bfd1392205c31c83ed0a9626e42af89e30912123c49a8e3d04e2276c1a383c703d228ec4e08d53158237ac07582a3102508962c183b707c205646f58ac11aa627040cacd2302020c440ca4159925e229c4728a6f05461da414b81ab0d4e05940ac813c844324bc4538b851706046418a862d13121c420f4cd23066a0404184819482b31a84472815909a20f4a06fcd89114e13bc0c38e0f124e1a3434781071c7a037c3c641e7864a04d426441d1830e044c33d803d05be06620d8ce3d02da28420ccc9db068e0f1c4098b1105ee1be206fc2c9068e0f1c16386fb09c223943538279163e0e42003cd731aea2a5c1bf800712fe1f7406f416d868e0b1c37d830a8287044c28289da826b05b44ed41078d7e2ee2073c8a71252251449340df88de0bf2053c05105920bf2044c48f0c9d020e0c3811313ba276c0838089014e0b7c4e886850d1a10dc1e38347010616fc22f82470d4e22644ec803d015727440ad84e1078e1574134808d0a0e1c0407787f50462188406f40a794ca2742044c0890d7a02ac016818713b60f1c1a3811305be022435a80831a9618ac636876b13a2041c3428bf517fa272458e88170fe6278c551848f13ba117c5b686bf02b6310c35d86bd112638f468784871c1e19ec5f08a3d099a160c34781ab0b3e15846ec818713ba13845ac89db068e352c18385550e1e354c6b68653014e27c449786cb0ed20abc3c08a6f099e178437d86a1089e2a4a055c8b30355020e4ee815b09c2121c4ed8ac701062e8a053cd5f03cd02264ee89db01121034458833c8113041c4e885c913ba121c08982df030e276c1a383c701122d1c4e88749020e17242d0856703a2044c198889913ba121c4ed83c70e6e02aa044c4e102b6091c35386850d1611dc11580a704ea039c08989dd030e1a1422f82df048e1a9c27089db078e00f404440e793b2039c37d86a1010601f42f284910ace0c6a073c92f020e1a34347859f0b9222644ee8487030e0b5c46682af0d9606ac0e9859d0b1e1bb43c883c08157132c3b881b107520e6c1d680ab01cd022617482e50d422b1c0a181450112066208bc7350355041e083840d1162276c19e89dc820f27740898187048e041c38086fb02ee2712083c685030e041c089817d13b6288c27b83c713b200f41648b05068e13c450583e1024227742438221099211cc18882fc820f1a144ed8187020e091c08989dd090e0b7c1a383c7022e05f4347847713a216cc397892f0d72247c3b48242822f00b40c38113020e24bc6c48b6d13b6288c6368b790ed62fd45fe89c9102e1fcc4f18d4b163a2a8c2478117044233e44ee848713ce376427b84f109c2310c68783c71bda383c5ac867b17c228f426685831a0607a425684b1158a14c46af81351ad615543298a290586354c55e8d670a8e220443688451bbe37d46f886671c12185c24f828b13621854701822513c107a6687876b18da2de45fa8bfd13922f8451e84cd1a06345c40b87f313c6352c2c18b59163a2a8c24784f709e227740ad84e1188638f40f48ad10aaa357c1a881191ad62602123c9dd08122d82121c6df0dca2352112c071155508864ed8a2313ba121c4f384f709e2056c16f8347078e0b1c50586a707c2088424d86a100fa2b5c12182a3062629bc22684388443277424388cd158a0c4c0cac1210991045e3458112820f044c4ee8187020e06140e2410793a2061c4ed8a650d1e2774243811305be0d1c1e3868502fa1a340838269099e023408b8716830b276c1a383c70aba204c37786eb053e1c020b6c121120605b208bc04b09fe2a4c1108a70822719ec4e940eb91ca29ba016c02d09f6061a06fc22b0b1900b60c3848305ba0dc44ed83c701be10344e880e1081e10441a3825d0e020ed41dd82470fa60f841f2802d02f60b7c19f85130d4e065403e81f709220a54296853d045628245258225000a2bd45d0892f0c0a149c3138aa6805b27444ed82dd01be103c208870104ba0dc4241840d13a61cb432680eb16fe24fc12b8113030a014c016803f079a173c52f84c90d5a1ffc2c783b88227274c28981650cf103ae4e880df081e104438089db078e0d1c1da837101c209744e9864d0e5a10344ec8a6d0a261a9c0b2808303ee124414a8931046e23f447f85270c4e03ac01f85cf14be044c3fd86c3022e125a1dcc53502c10dc606f89dd0802061a06fc0df06e21afc4be881f100620040d5437193b6277c1a384cf0985091e2e48bae81bf061c4ee847f06e20abc0ad84e1109614c44ed834701be0cfc55b817b084624bc23d83c713a20b742cd846505be2d84004830b0d4e22c412384c708861cbc1e78bad0296))))) (q (q (q (ReplayFast.packedGroup 6 0x12e401681130106026416480eb01ee33ec0c389db0b7e2744636867b17c22044342821b102e270c3f989e30912123c34685a91bb20f1c01e8b050fa638f41958bf501ce0d1c3b58e0f01c20eec08583e107ca2db46af8d0f024228f449a84cd14761ddc6b58d530ca62af46b382ad02fa1a3c43585dd10fa1c54003822b1afa282415f815b141d03de2df898f10f61a3421d89d081d70cac1648113007a12e401680830cf62f8440886850436205c5fa818713b60d1c1e38d4b013213bc3b58e0f1b12288c25f8c6d09e213dc4e88b6d1abe062c1f081350b66270c51e8d0f0fe6133432289e30b06123c6b5865301d602644e88083005a16a40c3868501ce044c16f89db068e13bc707898f084a1a34138817d0d1e041c2648e3d02b201646ec8deb0d060b0c54b87b881d72c143bb8d53015638f4074cb650d1a041a055cdd9007a0b7c4ed8ac11bd60b1c22f86a70155033614889c88133026449789d9022624c4239836f05be276c1e38151053a1be204ccd0f0106026471e86bf12fa207c40188010355026607b8cfb13b20cac0168187022631b416f80830d0a2fd407480bf16da276c1e380eb05c200f458280cd188619ec04c89570c561dac5fe89c9102e1fcc4f18d4b17c2152c266838b097212242478d031a2e27046a98d6d0ca637642778e0f05d603dc4ec8113043a061a04cc03d0ed602640bb84e2819b276c1e380f701d6044c25c8cfb01d22db45ac862b0ed600b404188a70d0a2fd45fe89c9102e27442d48187068e352c63684ef0d1e065c0e2867b1c7a1cc45f0854b1372157c4f18489091e040c5fa8be118da209437580cc8207340c0828865075a040a082cd0f1b1231b4315876b17ea2ff44e488170a9626e42af89e31bb227641958cfb1a96383c49a8a3b1a2e27046a98ac1043a37aa07bcb6d0c56044c3b5802d0106229c3428bf517fa272440b89d1030e276c1a383c71a9603ac63684ef1c1e1e7433d8d0f1b122f840d1854b1372157c4f18aa3091e041467c8dd90ede04640168083114e1dbc6ec8187022631b45ac862b0ed61a145fa8bfd1392205c4e8867b17c2152c4dc855f13c6343c0828cf9126a352c0d18aa3091e03a406180eb0f361e8448f85910f3a36245b685a913b60d1c1e384ef1c1e065c0e28e3d0e6203dc17c80cc81ef04cc4d28d250cbe03dc4da821f07de043a099c8251476340c68b89c11aa62b040c28dea8233310c26681550b06340c5148d5302321e843468106823338f45608deb08be37646c48c6d0c561dac5fa8bfd1392205c2a589b90abe278c6a584cd0b0633e46818a291aa635b455e8653055a357c0a1410f91f605c2082c187022619ec16f803d033103a608989db01d214144ec40e981d6020c3d080e91c7a1a3408340e981d2276c282811281d333e46a5802d030e044c04188a70d0a274433d81a318da2d64315876b01d61e6c3d0891f13b60d1c5b681051392205c5fa8be10a9626e42af89e31546123c3b78dd905c20f1c3ce83b71abe0f840c5874b09ee362468780e9005a061c0898c6d0c561dac07589d113b60d1c5b681051392205c04188a70d0a2fd433d8be10a9626e42af89e31a1e33e46a581a31546123c3b78dd90f3a36241e382df1c1e121c087818709c2121c3cd87a10d1a065c3a485a1114a24cc0be8a7702ca132410c86a1120612f2087cc43099a160c6818d6b0ca60b0c0aa81430d16279a074cdeb021e276c4d2868d0e92168450f86f3114a163438186590c4e0234074410f988613342c18d031ad6194c3428bf51a1e352c2778e0f021e2b042aa8d5310ce0464099415593b62d642aa8b8517060464521808d0c5a1b0c3258236828733e46ec8d4b1452354c6b38abd0a8e158a087ccf91a9628a46a98d67157a22041608548819b2e145c18119019a098411b40eb805a061c0898c6d0c56020c277876b1c1e276c6a583c713a20b7c07587d3113217243428e3d0cf62fd45f0821b0346152c40b89b90abe278c08689d919f600f4164832b09123764582848f021e0eb45b6868b01c205b40f98deb188613341c58d03013215644e08d531ada194c4f886cc821f00b4089808301d6276c1e389d1021a14144ec409997c22d642aa8759029e0262086c5c90b52061c4ed834701ce229c497898f16fe043c346843b0d1e06ac48f886f03a616440c689eb01222654537823705461b9c3f2836c81d7044c16f8083005a27442d4818713b60d1c1e38d4b01ce31b45ac862b0aa6229c277876b1c1e36245b680eb02260b7c4e8802d030e276c1a383c71a96020c0738c6d0c561dac25c803d05920cac0a186850cf62fd45f0821b0a96205c4dc855f13c6074467d84891bb2123c68789351476088427884f7073205541958d4b19f600b40c3811318da2d64315821b102e1dac5fa8be10a9626e42af89e31a1e24d451d84b90912123c4ed8dd9078e030c0418b6d1b1216a41a388a709de383c35a868f032e07143a18e3d0e6206945fa8be113b631b441288130dd618c408641a58eee354c56081851bd5055626687771aa61a2c06f847302a20bf43af829d173a0c943ee86a704f204d426381550e660694504807712d21afc1c842218656352c0e88cfb005a061c0898c6d0c56020c342867b0436205c3b58bf517c2152c4dc855f13c6343c49a8a3b0972122424781430186) (q (ReplayFast.packedGroup 6 0x1f3408081dd04b6245a19acb57066a273a196cb57139e27445b6832c84ff219c13f434b96ae218c4e743339a960cca19fca63174e0cac3e5423793ba37ac11b433593a22db43f484e6866728ec071433189462452197c4cf09c20d1c2f6418d9bc20632149c29304890be670382f8865b1fa413f418d9bda19946f88e09031a0a2c3ea818484cb22a4132431b9bc2079a130ce0709de098210ec1e9043901b6578806d0f6602aa18ac1d30cca13bc6f64283850628b2188c62b15850c3e21a846c8617381c6ef8df105f108666f8828b1c120862183ce071ace121417cc1d30ef507ce1b08ddf1be238240c6828b030a142470181f314ba2782175cd531102359c0d242e993be1ff445e8a7c85b30614145422583a6377c0bb81e704490b5e1158a7685a3254c70386170c9e21cc1618ddf03d237c422d42bf913222ba15bc5090a062d8a155c9570c1d04ee09d8550852b383c30b42439ae60e0412142458a120912149c987145a1e12148cdd90ecd09160b88244846f254c2778236850f0dcc1bc89e885070a0c30642758e72099e30681f4846f198411b42619bda27747038e091bfa37fc3b68df1089e2e5a12bc4870e6d08760ca821c8277101c09d41cb82da0a2a0e3c1cb0006071a122c16d053503365bd84070199090e1c58d030362345c161866102ee0a6c0b686171c0e254c4408755034a35d46b3885911e1038e32487550586038a11bc1771c0e088414d42259c0e0a2c110c61702d9087e6ef81d0838f35cc6ba873906fe0ddc0e3421d8516381c10cc6170309080e15d8d7f052507d66be854083e7184c70241e98e82198a0f3c7411bed074e422866283a321146fb41c59ada360a0d8cd6b0ca106966b58d828347154c31d41998aa618e2005c00b0c71065e31b8638832b38ec334418d9c7618a20c2ce3b069505de71e866882e338f4314416d9c7a0d2a0acc0910ae9055623b89dc8287121c2b4413589a2203a099c45f13a904a62da8a528243250409f411d86be1e0a08cc33313ad045e1af84990861044e34089d6821f00342bd410d85a219b205acb9513bd01a6009881480c3018403480b48217204c4ed4107939a2752082c32f0659040e006882881ef020c1fd40eb8d1a275a074c47513a1038615589dc81bf27fc4eb40d78d0a275a055c083056d026623484f2810715443b2402d837e099c13d81290489001e04c8007005a1e943d3891f022e2742016c02d030e276c6a58099010613bc089876b1c1e362463689d116da1a1407489c316f22fd471e8bfd1392205c3f98b1d13c602ac06b8cfb09123764247867b17c228f4266838b0eee354c5608deb0df60cf206bc099000e061c4ed834713a216cc04185a9078e1cbc453892f084a1e843cd891f035627fc2f9859d03ea204c1518a6f0982114c44a84468157001c170802d030e276c1a38c6d16da2de4089876b013227443428bf517fa272440b89c30fe6278c58e808301d238f42d98d89078e352c2778e0f076e062c06b89d919f600f419584891a1e2c142478935147619ec5f08a3d099a1ddc6a980aa81af061c4ed8347000e0b841e383b7031602644e880830b6616a439788a7125e1e843cd891f035617cc2ce81f5052a047453782a31025001e04c800713b21a3c06b89d10b661a3452940d7805a02640038083114e2764497868d01ae1a3c0838e3d022605f44c789471a1e109467c867b17c22044342821b102e2fd407382df030e276c1a38d4b0e5e13bc3b58e0f1b12037c63681c5034627445b687f3147a278c2668dd90e2605642448d03071637ac013848f1a2e2b0438a8d5304561d144e0896d136a0b644c2860481bf3624041802d000e2764346868f020e38f4089817d131e251c1388d0f0132109467c867b17c22044342821b102e2fd407382df030e276c1a383c71a961dac7078a2309e213dc63681a313a22db44e18a3d0fe613344f1848d1a060e2c2478d1701be044c041802d000e27644c7868d0d1e041c71e817d04e21a1416f818713b60d1c1e38d4b09de383c0f489c11aa637640ac878c81bf0edc0c583e11abe35ac32981951382354c55e8d6711020b040ac80270f621a0c4368a971af9035e2e985d5095616f2003c02d0106229c3428113030e276c1a383c701320b2400380c313a2035c1d6868d11320434070868f10d6177438a81050529035e01680830132001c0748d4b18da19ec5f088110d0a086c40b872f038a1fcc4f184b902261dac5fa8b6d147a1334246848f13b60f1c0c383471bb21a2c06b82c9007a0b7c7078d8901be352c0038c6d005a020c33d8be110221a1410d881701321cbc0e287f313c612e4089876b17ea2db451e84cd091a123c4ed8187068e37644e885a90d16039c16f84ef1c1e263c212868d1a1e1a3c08385831c7a05646f5802701d61af435d8933131e25142d485b3084a1c7c389871481d727fc54b864f058619841018e071bea21144408d811abe35aa06fccfb07161ddc6a981b109e213dc1cc80df08e60bf408185d6800f0b24089802d0106229c34282df030e276c1a383c7013203ac2df80f713a2226434689c3000e13c427b839b02fa1a3c43585dd021600f44ed8487061e0a1c0f3839e8217009c38a8295020b08ac2ce889302fa1a3c0d5896d0b3e1dfc30182a306060b34267806e82070c9409a40079a96) (ReplayFast.packedGroup 6 0x29041a384cf02ca16744018159065e05e40ff805313ce08fc08384c901c60a0457140759176275202dccf916ae18ac6178371042a0ac44ec800509c213d41a3860713ae2904041855f0c82273c02d8b8f0912310c4e885b30fd22db44e584cf094624bc33d809d0a5e2f844ea8bf509521a2c53d876b18da147c681832d14522e2c5d38d5502ea046449784e109ea29041a386070a5e27540ad868f0d1a0f8c34589d11396133c151876907d606ac0b287c70b3a0564197825b03fe01d456941198be204641ec80e30116021419780530992095c348833b05520c5a08cc9d9125e138427a8a41068e181c297868f0d1a027453d89d109d636247078dd9022216dc5168987141a220408c89d50b6629040b286d10f8e0cbc2ef83ba823304fc1ab8ded05a2183c6a540e383fe0dac53f836680eb014c03a83c5035d016e4ec84e109ea0d1c3038a4114b2102c4e885b31396133c49786c90e92168433f80e3099e29044ec834713a216cc33f8b3d0a021d242d086c913960b843cd81410f360b8452089d10b6619fc28087490b421b244e580d713aa056c0be80e9023206ac45083a90552016c12d414181ae27540be81190356279c1d485e30bbe0ff417885ee81c72c242808b3d013a14bc34689d50d1e29ec57e88a112ee046415480e30be20cec09383171676226c53b40e393a216843a48769035605941d4875d04b6016e1fe80b9157100164ed805b19f218ac6178371042a001459786410946310c4eb82b113b2273c6af80e30ed631b44f1848913a2020c62589171a062e2c5d381bb19f218ac6178371042a001459786410562038c63689e30912128c62180831896245c6818b8b174e1dac02d83471abe0fd426c84df13ba101426789d7139e0b740bd8483013237640a08bf50e0a0d2c4f9812b036206d467c84a3185e020c62589171a0628a44e789d10b6627742778deb13b221ec6a58d531ace071468782ad0cc2057c4a98e07048a07b46ef8161047a0ce411d895704e905860ff8091071e16545f08a2d02c106d614488a30992014c4438085036a07fa0ddce0f0d0a2fd41a589f3033a36246ec8236836b083c10481b682c30cb4133415f94ae0a0c526414193a216cc4ee88a71292195c471874d0b16145402c869b02c217ec3a7859681c7275c34289d480b7276c4eb80050562016c67c862b185e0dc410a8b2f0c8231b44f184890946310c0418c4b122e340c5c58ba7139e27443f4876b0d0a2fd41a583e913e6057c0958d4b13ba13bc6f58dd913b2273c4e884eb1b12357c0d882c30cc21fa45b68cf9185e2d5c6a98d67038a22044a98e070cf62f84196860d06c207246ef81b480b7275c34289d4800b276c67c89dd13ae276402d82dd1a1e30bc15880830c5608542af89cf000a2744121876b0cee25245fa834b06e624d41b88641091209c470782e107ea1d242d984ef1bd6038c6c481411abe016402683090e2a348c30d8a63145a376419940e38b6621ec346868f10d5016e6af8cf913ba275c02d8d0f185e0ac4041862b042a157c00282430ed61a145fa834b06e624d41b88641091206ec6c48e0f09de37ac6368911067e352c6ec80e28377275c4ec89cf13a216cc43d879d0d1a1a3c435405b856202644e789d7000a090c241817b07ea0d1c13f828900b6137c11184d9045206ea022cd0f13ba13bc6f5835102be1d54022405b899e0d1c4e8824304fe0fd43a485b300b2014c1138887092a085c02d427f93a227743a485b3114e248452242438d0a2752022c8811aa6254c6b38e0710e60bac122400593ba229c4eb82b119f227645ab862b185e0dc410a89cf02e612bc3648d4b000a383c3428d0f13aa2fd43b5813b186e1d843208d5f13a22db41a587e90e9219ec27585a90b4212a41b98be11b122c24681838b091224d45d38c6d10be093c229868d0d1e354c1f18d6708a207146ec89451102011421f8243105635d2127ccf91a06345c6178b57049e273a002c9d713ba276c1a386c9133a12bc45389d9125e0ac44e782dd13a21d2433f85a90b422c2413f848301ae1c1450a8779000a1a343478925124228741f188ab008a06ac21f85f9031615dc29d8659127a0b12121c9dd09de37ac4a98e070c9e21cc16181e9084903a607489d4836b07b415b40e399f227641c5824301c503a60e0804d0369020e4e789d10fd22db45ab8c37019a03a2036cbe1010630bc03684a8884b14e4175cddf03d90ac61c989d6846f0ac409581b1058608dc6a582ea83db27746f584ef03d90f9e1f383e30aed108e02c858a80af07fc02b823287f716cc3bc43ef8cf6275a1f4cb5716da0d2c20143d38da2200c2d343cf87860bb41db43cd8032006c5424095812a05121e0cb1702890eee35c845887731f9c33f817d0b750ed6315855102762a3c5f04391985e2f7c05583908753200c24943918946245a1bcc1dd0a550cde0268337062d0dde364822f8d1e1c820e4ccf913b2343c61786111ae635d41c0837b10b207244fc822f0085057e68789a10ee6057a1b9cc2f13fa0cc21b8c21503310c1e44089531abe0c1a127c8491382093c1b88340849f33e46818d17049d096e151809106d1093e51489c110ea13f207fcc2f16ae273c4ab825b01fe05ac3f0824e86e305ac07f853e84ff1a144ea425b985e255c08081dd11d2096c13f43519476))) (q (ReplayFast.packedGroup 6 0xdf453787690356247c490857d0d72246c179815d0e260af450440459abe362400289d913ae273c02d84fb13b6097c6368347061a27743f484ef1bb237ac6a58cf916ae1e3c516864900de0b0c5f086611a1e2db407b855b126a0112054c0051386273a02dc05b13ad020e3508b2480df27644e7853707a212ac2be824880b7016c34289d480b7001402d89cf13b2011e33d89d30d161a3c34683e30d0a1afc49788b112fa0d0c41a881b06be2774243815b13ce27442d983f3146606ac0238a1b0ed20aa408e8a6e80b70e4c05689cf18da2d5c002808318862db44e887e90ed619ec3428be117ea15544ec892f1a9633e42518b570c5600140418c4303462db44e789d10fd203345c986410cf62f8425b8489091e1a145fa876b05660e2c08c8d030d1e1a340948d890d1616cc3978e0f1452354c03a88810582016c2d484ef114e02a468786b912da01bc68789db00ea22046a58a4109c2056c3fa84f709e20a3450d823f06720aac088406f9bd619840bb828b02da185c70389f50202255c0ee873900dd016e6f68dd912a6199402d8d5f1acd02b634289d480df357c6b3806e815303f44e785b30e5e1b7c37186e5123e0bcc403876907b5020e4e789c313a101be43989f50cca05dc145816d0c2e3764130405b82ee376402d828a800b276c00288a713ba133c20688b109c212f2002c9d10c5630bc1b88cf9000a31b41f6821513b213ec4eb806f13ba1a144ea8bf502761d844f184891a1e24d42518c370106310c6258917067e340c4e7819d1b1216cc158876b09de37ac70784f109ee19ec5f0854b13e628a40958119015202bc4ab8d5500ea22041608661015a33e46368c2f0c5604ec61b8c431896245c68182b10ed6152c4f98a2912ae35540808d4a815b27d47038617093e0a2c4d981ed1bb2377a054ccf9000a13ec4eb89d900de27746878c6d0c5630bc10a892f0d0a27545fa813b0ec2278c49a84a3186e020c6218c4b122e340c158876b0cf62f842a589f3025628a4347868d139e06746c485b31bd613c427b8a4f099e249c53d8125095a0f8c3748b4107d606ac0b2859d02b21d740ff80e3020a141c1c3831d015202b41b441258c5630bc1b88c6d07da08544ea8bf502761d844f184891a1e24d42518c371896245c19f811909de13ec7078d4b1aa601d444082c10cc205dc145816d0c2e381c6ec89528203183c56c4083939e00144eb85b313b201bc4ee868513aa13dc52784cf0562168404186c90cfe05f4346868f07c62d040d5815903fe145c108820b1412070457180e2810718ac617837119f2001463683ed042a276427d89d700de277434289d517ea04ec3b089e30912343c49a8c3705621dac4e7867b17c2152c5cc833f13fa06746c484ef1bd6383c6a5835102322db41278d5300ea2204160866102ee0a2c0b686171c0e37644a94075942e0712037c9d7020227444eb868513b20ac400284f709e201bc4e789d70b6602bc03a879d1b121e843cd8cf90106352a080c68513a902be2678d231a4a04040ee87af020a1eac41e4083985e020c636876b17ea0d2c5cc8b570c56085409d876106e60e2c6878d031a2e0dc41f68489126a0cfc5b689cf13ae16cc3f484871bb213ec70784cf1382354c09287490cf61b140be852317c2279c2808b3d09fa278439c8957141a183c44080ae824b376408c82c302b61dac68784e109f6383c636828d13e6255c30781c5110204446f6895304c219944c841199abe06c2088c15b090e376419e84fb1c1e13bc20e8427015e35cc6ba8381163206b41bf8109028a0cdc59a410982922b7a057c64f10e60b0c112407593b201bc00289d70562273c03a89d709f613c427b8a4f099e27442d988bb0f421e6c1f589cb05c21a2c346891d0a52279c1f1859d02b207fc07181050a0e0e1c57340758d0a2752037cb570c5630bc1b88cf9000a31b41f684fb1c1e275c27884f7149e133c4ec892f042a0ac44e7852f0cf6249c34685c513aa2fd410d8be10d1e1dac1a589d116da020c3b0837317321fa409484891a0613f46c48b8b174e28a4095806f185e0ac44ec892f000a13ec297808318da27543b58bf506962e645ab862b042a275c33d821b0ec20dcc67c8d0317162f845b689cf13a21fa427e812b14520dc41f68489174e1a3434781291b1216cc0ad892714f61a2c2e284e11c1e13c45278173095a0f8c03a85f1024e04442f889d10b66276430d81090fb208b438a889b04561d243a2871f08a202ba088c1111aa6352a088cdd902b6138451689870222275c0b9895b12be037c5068881024e357c6b382d11bda16a44758451024a1282088c92b11ca142c0c8406f867a37640888a7b0d16275415187691a9606ac6a981650d42014c08384c904f6070c0e3864f141a0b0c4408119062a05dc145816d0c2e381c22589e1077a01ba088c9d9125e37641588a7b000a13ec70789d7149e133c6a58d53022228b44c3864f141a0b0c44081d302ee0a2c0b686170232381a088c9cf13a216cc4ec85330c36044408483d90e2a038c38d8884823307446ef8a1710e501d64e889d502b61574347868b099e0a8c3b4829703560fac0b287c7027a024412d805303fe08f40d74005800a276a02dc2610441001603a82b113b200144eb89cf00b61e843cd89d10b66272c45d8a4107d606ac2708a590812) (q (ReplayFast.packedGroup 6 0x512033c9d700ce19ec4e9406793aa277c4eb8dd9026e1b2400289dd0372076c04a806708ba09ec11589cf015e274433d817b11621c140bf85b302b61b441e1813f02c605ac583810904ae113c01a8059027a162c48c81ab038e22fa0b1c9dd02fe0264235800903b602bc16983c302c613440e38a4904a604f40a280350609058e4ef88b113ba1b240bf815b03b611f42d2870b035e212c15781451492040c269813d0fba058c01a83eb0ade1e6c32a413f9576277a04ac9d502f61c140bf809902b6002405783c312da282427281c3037e0d2404a828705421f7a033cdd9045600144ea8a67037230bc5ab862b17ea04ec61b82150ec2277c4eb81370d922e3c6218c4b0946277409f8a19069631b43b589f31a0a2e2c1b882b5091a2e9c19589cf13a21fa45b6867b17c209444e0817502321c140bd85b302b6076c6a58d5300ea0ab4033810904ae08ec20b82310ace0722033c1b9185e27545ab862b17ea04ec61b82150ec2277c4eb81370d922e3c6218c4b0946001409f8a19069631b43b589f31a0a2e2c1b882b5091a2e9c19589cf13a21fa45b6867b17c209444e081750232352c6a98075055a1c140e28a6708d6076c16983c3039203fc4e381451492019c26884a680cf277c4eb86c90e0a00141e182d308d6273c4ee80ff138e0514283822b02fe27540bd8099015e27442d9815b0012076c0c089d504f608ac4e789d70b6627740ad8005078603fc1ce83a5138e141c0a2823104662074031856700ce1f7420d87ee830308c40818567030107264e789d10fd22db40dc8c2f1bda2d5c6c488811abe254c6b3866503e618346878608838b2aec4ef4137839206e44ef800505a611ac4ea817b116225cc6a58c2f16ae18ac5fa813b186e08543b081c5171e310c6258c6d0946245c4ee80af027e25446828b8b12de0cac3b589cf13a21fa45b689d70b6605fc1e18705038e13943388be104a227046a980750456148c09e805308fa1cdc1b882b5091a123c08c800909a2026409b8801100606aa09bc0f7133204dc6c482c3139e06e44ea89d701be277c2d981e50e0a001423588b112e625e42688ded13ba08ac13d85230ae2147439c81371b120c1a0e4c1e513a5071e2688b55037504de38289df01fe271c09b88a0838b277c458811113ad06ee04281d701c506e60c389d6836b277c40088b9112106be2438480825730bc4ea8b570c562fd409d8c3716da0d2c09541a393aa121c39b82d70a8504966ec8124815f0a74057419d809a2382066c0cd0621063601a887682bf08ac46081b881fb357c0af40ad93aa277422c856a800b275c34289d70726273c00281db13ae02b43978173031a00140ed81d901f906364ea89dd020e014c0c382470d4d05ce46086b882c325f4346881a82b303ac094414196ae273c4e88b6d0fd2155a09fcbf513aa273c4e887e907d104ae488876b072102b605689d9139e00140ec80ff93be13ac4e840ad800a07644ef80ad13ae2b244008b5f035502b6056868513ad02b667c8c6d0946310c61789d516ae18ac5fa813b186e312c48b8d03042a2cbc4f18b8b16da273c4e887e90696100c4a8812b10920dc41f68489174e362400281e513b6274c5f08119140a355403a88810582277c0ed8d4b094630bc67c8c43140a2aec5fa89df04ca02b207bc9df01ee169a002c0ff000a061c4eb40ff800a27644e780ff13be13ac4e840ff93ae1a1407f412791020b046ec812481ff00144ef89d701fe22c43f58b5f035503fe67c862b185e0dc410a89d517ea04ec3b08641186e2e3c244800501fe352c2478c431896128c6c48c6d03ca245c4e98be11a060e2c3b5854b023227cc4248d5300ea2204160812702020cb2093ce0f1bb2049207fc9cf13a203fc00289df09d62762092cddf03ce087418a84ef032a37b410c411d829e0422088cb5f0fd606aa07fc0ff0d0a275a056cded1abe02b207fc9cf13ae03fc2d989d081ff276c5cd8be113a6275c07f800513be22c46c4811113be2aec56441119bb233e45ab8bf513aa1dac4e789d10fd2275c3978c2f16da0a14681862b0aa2205c2a589b90abe0dcc5c581990c8212245d3873b0e5609b46af800513be276462187050a0231b4251851f0e720cb4514812b0c9235543aa82c31ace22044398abb1bbe079c18a81111bda13bc2d4888905f2343c4bb8d4b136a1512088cd5f03e618346a540ff973600144eb89df1b12274407f86c90ef103fe5f089d316ae2db44ea876b18da2fd44e789d10fd2310c2aa8705000a277c45889d913ae03fc6f6899b0d1a01bc34783d3027d03fe6878b5716da273c4e887e9104a18ac2a888170a9626e42af89e319f2340c5c581990c8212245d3812b023237641618a2913ae0014088818701fd04466ec8d5f1aaa01d46b3888112a6199457581f281fb2a6439040f79522168a057c34505b502b6080860d13ea07240c640a987ce04fa037c8011681016e6a58100808f1ad438386590f11011607e8ad4800b275c34289cf13aa011400289d9008e275a022c9d113b2273c4eb8a99008a03ac09440459a9633e431589d517ea04ec40b819901522e4c3208c6d13c6122424789cf000a276402d89db13ae0e4c3b5870509f60d1c186825f18860b7402289d7139e27540138a990e5e1a1c4ee85a9072624bc453888f110624f40c5868308a6) (ReplayFast.packedGroup 6 0x123402089d702aa36246f680051a1e0cac0838a51009a27846ec8d5f0cf62f842aa89af0bea080c161866102ee0a2c0b6821d12a622040d28d6700af352c4d6405393ae19ec4e9404193ae273c020806702be275c02089cf13a216cc4ea8b8113a605f41f981ab0002026c519815500ce00144ee84e113aa056c50d8235090e0b240998a0912da050c16682a9158a02dc3eb81bf0386034c256840b09660f941df81588083276c033809b03b2133c0f08a4902aa04ac27b84f1000a27544ee82470592010402b800502aa0b2404d806713aa091c0ec84cf03c2292409584f709e20f0c4e889cf13ae16cc4ee815b09c212b40c88ac5119a0abc056839900a502b61278967099e0d1c1db818b04a1015e02b839913ba2a14029811c80af133c0ec84e1031a015c10381ce80a727742ae84e102b62b440ec8a850476112402b87dd0ad6014c1cf404183b227744ea815b09c208d42ae8ad1090e0b2408380ad00a6013447a83cf0a0e0f841898041087107864eb867b13a504ae6178b6d16ae026c2518c6d17ea310c4e789d10fd227544eb89dd00ce05540f1867b17c2274c3b58227000a01a41408dd909c218ac06688170fe6278c09581c512a2085c58e848d02b62b446c48ded065617446af83e108960784687860883c317d40e881e083c7019c4ee809b09c205540ec884d081600141e1834713ae19ec0ac89d283c301d44408953043a080c161866104160a6c1088e0300b61d9a0acc9dd13aa056c27080ad11ea1ca20aac257139e019c4eb815f02a901564ed84cf15a601540f74111931204420aac9d713ba026c4e789d10b6a096c03389d5048e121c00281e113b622640aa815b09c205f4347815905920eb418789d509c2133c04a8103031907864ed8067068e05544ee806709c20fdc4ed415f8e5e07840f1867b02be02b44e9425b93ae19ec4e9415584ae276c04d806713aa091c4ee848713a2273c2da80050786275c5c08a3313a60d1c0be810700a6055212bc9db13aa096c12b8067099e026c123800503b2277427082c9075a0e6c13089d314922a1411d8057031b0b2438b81790319098633d89d684b7095c4ee806713b60764520408383b213841fb834f0105095e12b81e513a6275c033849d095a1ff44e888990136273c2da89dd13aa091c56288cd055e0eb412889da84af276c04d84a316ae2db44e789d10fd227546218bf50696092461781c5143213ac67d8c6d12a216bc002832b03ca2f844e98a0503a2019c4ee876b03b213842678a4914b20b246ec8d4b0136128c5ab8b6d139e27443f489d518862fd41a58249185e071450c89510b5e18ac06688170fe624545c481ed00ea066415a848d04660ab44ee8487000a0cac6f68d0f054e04dc15d8767149a254c332822304160a6c1088e031bfa278420c8329150d09460ec89d509c22924127809512c205e45d88836824b22c409280df13d502564ea8691090e13244f380590129093e4ea817d13aa121c0ec814313ce08ac2918a148493033413942458416380c108828a82c70844105828a8137019c4ed834702c627444ee8005139e275c5b980d70e9216cc364867b07f60b244ea89d304da133c243817d0b42056c0748245096a2a9404d83c1059a1f5c189850f14ed09164ee815b090e0d1c56e84cf13a61294258884b154a2632110ce03044108ce6af820282c72774033816313b60764520416382c613ec03341f385862204119416393ae1a140b141c78d0a275a0b1cd4b00ce00141648d5f18da2d5c31589cf13a21fa45b680cd102e270c617876113c62d0c4eb85b3038e2f84152806d091a274c4ed84cf0e920cac6f689dd13aa08dc10b8a3b03e6343c4d789ad00ea359c0b1860d13e207645248dd9055a090c6c48881047e254c43986651ae635d40bb8859051617fc11442438d1e1a340944163949a0b0411f836103ea36241cd8163079a28b211bc9d517ea08da11fc9f50cca05dc145816d0522088a11bc76b068108ce4a981d3039705c410e81ca845308740b64227850a13f46828250844b275c1bb89de80d30f541358b22801b0034034413b8c5604ec18842239c120a52110ce090a1105c67038170843b381c14a42199bbe18ca10bcd051715084670789b282ef383c0bb41959c1e0652105ce0f07b906c653181b08407190c0d841f3891e06c20f6c3df0c8d079e1ef8d5483a327046aa415582aa27520ddc1bb13b5050e0a189d48107020c4ef41c9819a118208bc8b1022d011e4d28046838f19ec4eb41c587d20cd20dcc3d313bd060634289d682eb095c4ea4163857e27420a9c40309cd043e007810e827f1a344eb41038042040a093c0cd17ea153c2bf89d513fa101c055412592ee264c4ba411994920512088c87d125a16c2084c15b090e019207fce070525019e4ed89d70d0a2d5c31581b9185e08544ea8bf502761d8461b834b0212274c3b58373139e27443f48b6d09522f8463684fd1a0a2e2c1b882b5091a2e9c002832b13be019c45889d70222128c6218251138205d408c81b9094627543b589dd090e001419589cf13a21fa45b68bf51c1e30bc5ab817d13ce343c3048d5500ea03fc6c481270202352a07fc9d50ed6273c4e887e916da2fd40dc8c2f16ae03fc67d82a71a9613f407e82c1024a04de6af8202821319ec4eb406793ae1a14033409582a6)))) (q (q (ReplayFast.packedGroup 6 0x1d242d08041134a273c42783fd075206aa029c9cf16ae2f8449d804716da27443f4806d00a6274a02ac2ad02a9014e4d78685046d010e04a8047185e310c5ab8b6d139e27443f480cd0e4a128c021805313be04840a98a190c5608545978915000a13ac67d8d4b0716015433d8d0f18de0cac3b9895113e2024202ac9d700aa274c3b58be1008e30bc6218b5716da273c4e887e9019a1c94251804300a6277c0908153143213ac67d862b042a2cbc48a8d4b07160254002868517ea147c68789af13e20cac048409583ca011c2518b570c5630bc10a8b2f18862db44e789d10fd20334392891506e20ad4021805313be04840a98a19091a01544e98be10ed602544eb84eb0d0a33ec6a58bf517120e2c28f85af026608cc03a82c0812b01544e9876b17c2011c6178c4316ae2db44e789d10fd2033439284a30086014c4ef812102a6286400289d709d61a1467d8d4b17ea147c4f881331a1e183c19580ad18da04da048cd5f00b5014e4eb867b008e276c26781d913a6292402a876b17c2273c021804113a2275c1218cfb09462d5c3158c2f042a2cbc6218b6d0fd2033439289150242054c50c8b89000a0cac2da88991a9628ec1b882b5091231b43428951140a343c5fa85af0266183c15d8137046601d452682c11bb2034c10f80531bd613846af81f11ae635d40d6817d0129015e03a805680b7074403a8d6715d9010e021867b13ad010e4eb80430082229c02d89df133601bc0dc81aa80b702440208055008e274c4eb8d0f09462d5c3158c2f042a2cbc6218be10aa21c9448a8c6d122e2944002832b028225444d785f5139e27443f48b6d06e20ad4551876b1b1213bc3428bf50c1207446ec8d5f00b502460208055008e274c4eb80431a1e128c5ab862b185e08545978c4317c21544392891518da245c5288005065605044a889af0bea273c4e885b30fd22db44ed8347099e07641b882b515461dac1e18d890d0a2fd4347860903a201d4440806f07d6352c11982c10122011c4e989d700821a1400289db1b1213bc00e8dd9013637ac163824e8123038c04887c7035502b605680408087011c4e98005185e310c5ab8be10aa21c942518141143233ec3158215165e24546a5838b1712273c4e887e916da0dc415a848900aa1dac4eb8d890082343c1958c6d0ee6254411989ad13e201d408088810582357c3428bf50086034a090cb57139e24ec090834a8257154409d812197c219cc5fa408b83d205dc1458dd9025501564ea868513ad011e4eb816100aa273c1a680410d1a224c4e88771008e06ac29387fb0c7d01564eb868f139e275c0b08041114e27441218cfb1a1e058c4ea8bf506962db45ab87e9039224d44ed8005065604ec3158b93102e066415a864500aa1af435d8d4b1476224c33d89d30ed6310c5f082b30ee608cc6ec89ad00ea0ab40ed82e907860b2444c87d30b7e247c090800105460c0c19483230116274c3548178811731b40af89f10c1e03f40aa8deb09c202540458ad280ab275c34780eb139e275c0b08041114e2744121816313aa276c00283c305d20d1c0a1891d0cf6274c0be872f02e625b439a82c902420a8c02a83028287276c00283c305920cac6878b5702c62fd409d862b1726205c0cc89d506962db44e789d10fd2072415a864513ae058402088a7048633ec49a8c431bb21f4c174867b13a62f843b582b30ee617d40a186bb0d7a224c49b8d4b0d1e25546368233135a04840af8075054627c415682fb0c1e00d407e81551bd6133c35487168287275c0b08041114e19ec4e989db000a0f0c16489cf13a2090c44c85a902c6275417485bf0e5e05f439a81730286273c39a879e82871a3449389370d1e06ac4358121138e00043bf887111a2050c2fe8027132a1fc20b1c68513ad05864e7816116e627420b0c9d7139e05842d989d080770ca401d89fa82c30014195804113ae273c0b0816318da36245ab862b13a22db43f48ba5019a2fd45c98b1d02ae278c246867b02be085c68789af1abe01044eb85a9114e13bc6ec8005139e0634033892f03222bcc53789450f7e1f0442187130a41058634781608323010445389cf13ae1cbc002898f0f6e0fc42f38528831b17d467d89f103ce016a0b0c6bf02c1058e4eb868513a9057e62189d317c21dac2aa41579886055a05bc755016d05665cf8922816f0b0c44080b682ab376427781d312a605dc10e816d0515014e6ec84ef00a5034e18d8dd909de0c540aa406781a6352a02dc075110206c4161805b00cd02b66ec84ef03a6087c0564155843a086412241338b5e092a095c21f045102de4a981d3015b065410e82d880cf074c10f81ca808301045ae89d28083019c02084fb13ba1004002868715f5026e440810112a6014e3b38e0300a50106020868513ad014e332822302c5010603381d913b60014195809b16ae2db44e789d10fd227546218bf50696092463680530ed62bc431580cd102e1fcc4f18d0f14a2275c03380ad02aa02dc33d8be10aaa26bc4ee813309e20a0413d8b1d091a01046c484e11bda376409583c3089627841f0832506ea01c41ff412b9a96034e2fa89ad046601d40f940b793b62774020806709c20fd2056c9dd00ce026c27089d502b6286c5ab89cf13a21fa45b680cd0c5631b458e88170fe6278c6218bf506960924029876b15e2) (q (ReplayFast.packedGroup 6 0xb7c02d8841104609a40fe820111521ff44cd889909060b740bd813d02220b7427d82f50a2613142318209041e1a140c98a0882232c3408889db09da0f1c17688d706ce013402780a307f104b62688429025a277a0a7c019003e008444f405b800e09a44ef84fb029e221c289805a829f277c0408353017e01ec100821314a904564e780050082009c169846b0086277c454899b0ffa05640bd89d70b7e23cc58681111122276c0ed84d10786292424189d1113213b428689c70a0e0514348816b029e04744808685036e132411580590ace0454118877d084224842fe404389f6010a0acc18113a9055e33d89d6824b277c458812482ab276c17189bc8167230c0598b2c81ab276c269820101aa0daa0a9c0b30215050e4bb89de8283277c2d28ae909020aa44ee41338ffa277a096c7fd15d104ae1b5804b0d8e1fb2094c19d028904964ef899f1541040608089de8243277c03c8ae88223277c40486d10b4d03ee2518c43185e2de410a8b2f01f504064cf85aa800f001c01340ff84d2215a049c473125e24c41b7809281fb27545fa8007185e09f40058709056a31bc3b0867b0435012618e804910b503ee5bd8b8c80a727d4332819500a60a2a075c5db019b00dc58940ad93a627a4451846f0341024e4ec89d305fa0b340a4809302ce0812045c9db078e042a033c08d04de13541004007800e275a021c04313aa1a144eb405b8dd20bd2022cd0f139e1fa46368027185e2d5c02d86088087276c1a38005078600ec169804500ce27444e784eb13b6009c2678347000a0f0c01d82d303b207944e986b308d629240dd881900860512022c4f913b60d1c00283c300760b4c022867b13ad01164e9846b008a299a033c9db099e0d1c00283c300760b4c1fb84c309be115c03380450cf6275a033c9d70cf6274a022c02713b6133c0ec8a49000a01a401d86b30376144c021803504a60c140a2402793ae1a144ed804101fa001401d806713a216a427d85d10316273c12f89d50e5e229c066812d004e1a0c045892f0ede02b402089cf11fe23e402240ad94de1f043b487bf0bce06aa045c03b13aa0334002846b16ae2fd463682cb139e27444e187e916da0f0c67d89c70cf6057c6a5800513aa019c01d80fd025a37ac6ec8d891abe2d5c63689cf13a21fa45fa834b13862db40ab81c917120cac2d785f500ae22044a9804109de04ec3158b1d091a08cc1618661114e04cc6b3868f0d1a022c4cd8b6a811700ec0338d8913aa120c4e780fd09f6097c00289d113861c140968deb1bb2009c0bd8b5718da1fa45fa8b6d02ae357c195808b01f203ec056858b07020d62022c8fb0c460112066c67b13a5019e4ed868501fa00ec27d803b01fa2754066800514ce1044207840d139e0b2c2358753004e03ac4e8803b12422464492868f139e019c002846b0b7e03f41658041113216a44358129068e0f0c438868308a629bc48d82a302ba0bec01a86a7027a05940d585610efe2e7c0ac890f0459033613089d2815b01042778b570c56033458e88170fe6278c2468a95058619841c587551102254c056876710e6359c4d68d0f0ee503f64eb89df0d7e08bc02040d7935e035a073cd0f0b05035e2fa896b03d902b60b882210159034e4eb80070d0a275205bca95016d02b60b6828a812b26bc048c13312d626b2029c18500a6088a045c98701fd019e39f811080b722ec5fa40539bb21d9a023c9f51bb213bc1854043807600144e9817b14ce291c583400b84fa002a01dc03b0592001201dc03b00a6275c4e7804316b616fc34289d313aa274444c85a1008e37ac0be81a2808f2d5c3158047185e0854095876118da278c41080410086273c3428bf516b62f842a5805513a2090c67d8d4b07161fa45b68341026601d45d5801b145a2d0c246808913aa024468789f10c1e03f4160815480a700144eb8c6d008e0cac6c4803b104201042778b570c5630bc10a89cf13a22db43f480cd0ec22d0c4f1805b012204841f78055091a343c528805300ce2d5c4e78043000a275c4e883ef13a631b43f4804716da00ec2d9874900821a146af862b185e0854066876113c62084090805500b6343c528832b00a617d45a1848d040602446c4816b09de352c0458d731aea214c2c5805902fa05d2033cdeb1bb2019a048c9cf0b66008c00f8043000a19ec4e981490d220ee202dc09513ad01565dd8af0807700ec33d89d6807700ec02d89d68077274c4e880430b4201546f58047000a273c4ed89d70e9216cc04a8487015a062c2cc8a770c4200ec04883c0815b01546f5800513b6011c5428091899e0764524408b8b061d5444082c1135a359c439808a80db1a2c58a405593ae19ec02a89d700b7277c02180410d9208ba02acb57139e27443f48b6d008e30bc5f080ab1276274c3158215019a1d8402084ef06e20014687832b0122275c19882b5154631b4036805314a217d41198d5f00ae071c11b80ad1b12090c4f88dd900b60152056cdd900cd025634289d48123276c1a38047099e274c4e880430b4201044538005139e275c3a485b30b521b2458480d713aa025425884e9154a1a3c346873b143a0f8c0928945015a062c04840ad950a2ccc44b409593a2273c02187490b4216cc58486c9008216a400284e90d1e1a3439d83e3024a039c048818b10ca1742048c04313a2) (ReplayFast.packedGroup 6 0xc6201cc67b13a500664ed813300ca2a7434981db02aa2c2c01c8893153a076c0328189003204241e1867b0592274c004803b12e209a4049812882ab05540048175078e00ea0bac4d10266002401d868512e204844ea80e305be0bb20aac67b13a504a653d89268213276408a89d0819f274c1348147105902ee01e89db0a0a1bdc42a824d074a033a021c26903822792006c4fb0086003427d8043068e133c05d810880f701ec1b34017859604a2008c011002e0552096c10b0259007e00f8042816725c405940cd819a273a0b8c4e110fd022e26788b513bd014e04580428017014c005823e807300e458640c7818e107a021c0430075038617f80e1060105b64a189e082cf0d14292416397ea275400385c282c32fd44ea8007185e09f2069c0d3004d057e0138c2f0c5608520aec4ef0081008e01189de8107002c0414159835e277a037c06f13bd055e37889de826b04d44ef41539072277a08bc11713bd053e58789de8273002c51f407980f2277a096c6db13bd04ae56689de80bf017c4ef411f953e277a08ac4eb13bd027604e89de8223002c26141098016221a081c3e313bd039640089de818f23144ef40a99516277a04dc80313bd021e36889de80e722a44ef406d9162277a02dc97913bd014600584ba8073231c4ef401d8d9e277a00dc0a50865002e4e88073018e274c00589db00b600ec1348347003d002e01c8cf91a1e01b46368073185e016c4ec89d7010e27743428bf504fa031c10d876113c624d400583ed091227544e9876b007609a45f084af117a37ac0ec8d890006006c00e81dd0eb2276c6a583c7068e28c45138a3b021609046ec814b16da0a8c49784ef00a2236451e868f0d8601543b98233135a0b0c03a809b12ae0d044f98b590e9201bc32d80a8818f19ec4eb4087810e01cc02d803b13b6133c1e3808d068e02040ec89d704d228544e588bb018d021e04389d2818f1a2c4f340878cf6275a039c9d7000e1a144ea4071810e01c4077403980b600ec4eb803912c2259435f896703b6040c03988ef13b501ce02d803b00e600f407289d280e700e402d803b0592275c35f81db02060f2c03983290646141c51889da80e7052c028896512be0bf456d830080a3275c36786d112be24bc347866e8073016c01d80d300b600ec039806d13b60d1c1e5897115a60a8402884d102060b2401c868513ad00e64ea81d90e7a2cf44df8201012e27bc01c804d0472275c33d89d30792171c3458a79027213dc056407380e6016c45881d9020600ec1e589db0d620d1c046836b011604241ae89d308e624bc05340738592016c01d89db011a01b41aa83cb099e0dac081895d12c6022c08489d3007a0144530870101de01cc06382a1076212c40ff80d506ba025c0508b3508e624bc3ca41098cf6275a081c05b0076040c13489d2820719ec4eb40ed823e04f2072c67b13ad01b603689da81c30a8c4f64023811a008a053c9d9011a133c13480970b8e02042fb8aa5007a051438080a701dd01b60ec8065099e016c01d89d701c219ec4e98347011a01b41e380e280db275c33d89d301ca2d1c4ea89d70cf6274c4588a7b00d903964ec8a7b013901b6036892681c3275c070834700ca016c01d808d099e0b843ce8b4713b227541eb883b01fe035404086c703fa08040a282cd0072013417e80e50cf6275a072c9d3176a29e40c78471014202b424589e681c3275c032805b0076023426781d901fe025a040c15306d5016e040804300b6277445484fb01c2274c072804313b60d1c1e380e113a6016c4ee88a913ae13444ae897d12e202cc45b8023144a076444f86850e090396069804313b60d1c5308a27011609740a5829e81c319ec4eb40bb801e00441738b36810300244e9867b13ad01ee04b812a80cb034c013405b89c2100427d8a5913b501464698b1080930fac4ef40338012055c4e9400993ae002455789d4804709a40a48acd0d6222da010c0ef0c42039200fc9db078e26fa004c00903b2277c3fe81db022a23cc07b89dd06be056c16f80e10a49002608a800704d20b7c4e8803313ba05fc3e187fd0012006400f8021113e134403289dd02b605fc08a82df027a0384458870a801304544e8803313ba05fc16f87c30012056c16e817b00a204544e8803313ba05fc16f87c30ffa056c24182dd1082016c206888b004627741cb838901661c2c5d1402393ba0aa4011831f009202c421a84a709a22d5441940518d2201ec01b804d021209ec0288081027a19ec0708ab10342136c1f0851080a3045401b826900a20e741c4850d09d60392028c04d022a00dc00d848305ba09a418c8a85156201444ec870109d603b203dc007022a05145a5884080cb02fc03e82f511622234385810280b72774154848305ba10f405d831f072e0e2405e4033825a04540038269029e045416f805b0ffa120c003826902f60194241811505be001c134807b022a00f4235800702f600cc08a803d08d609a408884eb0ac904460bd8691035206840a484d70e0a0512019c111022a0f2c01e86a508d60b7413483231082281c411829900650446348867b034101ee4ef842b15ee144c52a8081017e2a6c03d406593b222a442085190402208c08880bf02b20bd403d820d040e01944ed83c711ad056605f816511322c344ed84ed16aa2da2088c115000e))) (q (q (ReplayFast.packedGroup 6 0x275c4ed803b078e1a3c00a8c6d19f2000c02f816307da05844eb806d0cf6086c4ea8007185e1d844f18489013a276c0048d8900760f1c497801304d200446a580010ed2008c62184a30a4a235c3928dd90a02134448b880d023623741c58d5f1286189457989e1016d00560d580490006017c4ea8007013a09c44eb806d002600ec0088015003701b401d822f12e606e44ee8b2d06be056c00d402393ae1a343478ba8802b09a429288d709a225ca009c01305be00ea009c8bb13a900464ed88050022004c0ed80031bb200ec1348c2f1a96128c28089d7024a1a3c00e808718860124004814f126614a433d80011b1227540b0868b04e2086c1a48b2f0e4a31b46af89e3122e2d0c455848d13ba37b4687815b05be03a42c186f505da1ce405b807702d9004e4ed8015100a004401d82df0025005645d89d480270d14402803b05da14940458b668023164c4eb40038076276c00189d713b200f4069808d07ae09a401c80ef01820054009802300da013c09a801107c20f9401782390fee051c09e800100a1004601d80030046275c4ed806d002600244ec803d011a0f5c134803901de030400a804f026a04041d780610076276c00189d9007a034c04683d704d200e407780c10d1600440118013002a2c1403683a301b2036c06e8135005227644ed814b028e038409e82cd053a01fc1b640299286253c16680650ce600a418c4061802600ec01189db0006275c4ec803d011a0f5c134803901de030400a804f026a1a2c0368061028e04f4000805080c300ec4ec83d7007a2c140698269011a067c4308205129e135411c825505aa00bc1ae83fe80a325cc04381aa809f27641eb803d160a034c134805105d900e64ed803b13b200f406980110006275c00489d107ae0054582801300461a2c3ab8a830c1600e403389db00060044011801513ae00e401d89d907ae00f4582801301a601b4134808d01820e641d180d1026a013c4ec89db0296051c070824d00c5013e430806109aa013a033c5050b6600bc1f28061076e051c1a2813d021e0b7c02c8b4913a900be4ec83d7007a2c1406982690e7a00bc4aa82ff0a0e019c3ee4063829a0db2030c0db007609a44a1894f059a00ac18c4039801200ec4ec83d7007a2c14069826900d200e406080d1009e0f94405805105d900e64ec80d300d200ec1eb803d160a182c541800904d20ecc01c82ff0e7a00ba028cb67028e0d6c16a894e809f27641eb803d160a182c54180d304d200e417f8303005e09342698b6680731f742698252802b0b244ec40138076000c0118011002600244eb4013802a004c069826913b602344ec83d7007a0b241a480bf160a2cc406a827901de018c06283e5059a051417f812f005f11bc4d5402383ae076c001803b005e051c011813d05be22ec4ea402f83b6000c4ed803b00da034c01788050d6222da017c0030022275c4ed803b13b20f5c01e82c9160a01b434580d304d2023401784d103f62ab40a286850cf6010c4ea402f83b625ca011c9d90076276c04683d7053a0d142fb812d0152022a008c0030076034c13489db011a05244eb806d116e04ac2688972800700ec069826913b200e44ea800300460b7c01d400393b60d1c06980030076276409181df007227544ed8a610022133c3458269011a0f5c01e836b01021c0416780ef005e1d8a001c0d313b6133c01d8861029600e44ea8a6113b200443458269011a0f5c01e804f02160dac04080d500c20a8c0a28003162a01c40288139081a104c4ee88d9082a23fc1c284dd051e04c41c140718076276c069808d04d227640088a61007a0f5c267804f010201840a2803913aa03544308a310d160f2438084f701de04c405080ad0336029a032c9d5091603740d9404f868e276a01cc68513ad008e4ed808d099e048c04b401993b602342678347078e0202005cc6d122d002603c89db02660064020804f0012002c069803913b200f41e582c900da2774046802305aa2554194829d08e611bc23881290f4e1e9444e804909a2019445b81470e0203bc0158a8907ca0e7a011c01900820024027800b13b20b241e580d3007201b40998023159600f4283814500ca076c03d890d129e05441af8147053a1c04038818113a901ee0698507011a276401e81db003a021c08f873d121a253c033889309a2052c29780e113aa0c9c19286ab02ad01e633d89d280cb02341e586b103f607fc0a3806505be2d1c4ea4065964e1492005c0410d1e01b455a89d50cf61a341d38125000e2f845b680fb01fa2a8c6f68d0f1bb201b455a89d5000e1e7433d8be10d1a1a3c1d3812513a62db407d8c2f0436310c39284a30ed62fd451e89b7143227442b68a7b022a2d644ed8d4b0046039c3ac87390a3e022404a8d5f00ea359c1568a57001607d43068c6d0c11013e036801913ba17140048041009e2ad4420868d0d1e27541d3815b00ca0e341d080b302e22e8a032c01913ba0024036804f156a27540ad868d0d1e0e9c02088410b8a019405c80b1086a045c4ed83c706c9019603689dd0552010418f8389072e02cc0b88ba2809f19ec4e989d905920c8c23689da8073006407f80408013002433d89d2803300644e781890266019454e869303b6134401c82690d0a275416f897100f2276c17683c701c602ec03d804f009a27641ce83ab0c6a) (ReplayFast.packedGroup 6 0x141e382df0026149414e81d505da2cb40ed802300a1004e0028007011a2d2c0098003000a002c00382690e7a02641e382dd05be0b3419283270022250c4f4814705da13e2009c005007a0b7c13480130cf6275a009c00302f604344fb80cf0d660ae417680ec802300b4002400f800a276c04683c7103a059c28b400d800a05fc03589dc801700cc001400593a2275c002867b13a500160208071000a076c02a806513ae00d40d5400593ae00142688a99001500264ed8349037500160028041005201c44eb806300ce06aa002c0050012276c0138a49001a0f0c01d88bb0e0a0b4c23589d50606271c17f829d0a0e051400c81ff023a023c042845d0de900364ed803b013201044ed80271492273c4eb85b3007622ec4ea817b000a00a4038848306460c9419382cd0d2205ac538811d099208ac355890100b2162c224877d124217f2005c041005201c4034804300a100266878027185e057c0cb801b165e004c2518915056a273c3f488bb17ea310c02089db000a00ec4eb8009038a28642468d5f13aa36242d984830656002c6f58d4b14a200440078881058231b44a880951ace0034382801510e6011a006cc6d000a01044ed802713ae00241958c2f02be065c00d8b2f0026128c48a82b5139e1fa445d8bf51886071450c848d14a200440078d8911020b045b6800b1bd6274c5ef80171ae635d4429837b0a9a0034023401793ae273c013801b1176001402080091abe352c00984a30fd22fd46178c43038a28646368951012a359c195815f032e2cbc48a82b5091a2944008800f1b122204160800b1bd621cc0234015807622ec4ea817b139e35cc6ba8381145a1ce4429837b0d2203e453884c90456108a007c02702be006c5978013094624544e787e911762fd46178c43038a28646a5858300ea02546368950801b352c013801b0946004c48b8c2f16ae22ec5fa854b13e6025462189cf0fd218243078827026e36240278cfa8017275c33d800d000a009c4eb8009065630bc0af819700362cbc00984a3122a0ad45ab88bb17ea04ec4e787e9001612346368c43007607144a882170022352c0738d5f16da36244ea815d13a62f84359846b0ed614741138dd90e72024400a82c31ace2204439821f00c2086430880450c190036002804113b622ec4ea89d7078600a40388063139e00ec165802704da04fc006867b02e6274c35981db0d1e06ac28d846b00be01245a0841d09a2271c08e8118801b00144ed803b1176275c05780090596003400289db007622ec4ea80af0596056c23f800f0076006c45d89d5000a01044ed83c302b6075c042834911ea0174217836305de08f40f583670542005a007c18309ca00940db800f02fe1f1404f80c908ce09dc065400d84c613940bf8b20801300340044071801a0c82037c00d02a501b6006814080d700340904047801a011a034c00d0369019e006806e80cb003407b4063801a06e2030c00d05f1017e00680b480b700345744057801a22c44ef4055801a031a029c00d025501460068972809f003408a404d801a2012024c00d0205010e0068048807300340724035801a026a018c00d072900be0068086805700340a14029801a01ca011c00d00d9007e006805a803b003400e401b801a089402040138036009c617862b00262f8400f800d16de273c4c18c42803f00a439240138046009c61785510e4a007c4ea8bf50ed6004a014c3b51689008e006801b16de009c61789cf13a62f7c2a887251306310a00dc01b13a1007e006804100e60c8462189d703721fac554401b804e30bc5ab89cf0fd2049c05584d717c100660188035000900566af8014801730bc62184a30015005602b83790ea9003600189db05ba0764019800c8027152c5dd40119abe06c434e400b8e4a002a001c00313a619ec4eb4003802200ec4ed8347002627540038269003e000c01d89db00220d1c00a84f709e2004c02982a3003224bc45380230035007e00f89d513ba00ec16f8007099e0234530804d03b2091c2b5810703fe1c0410381f68047275402681c1006e001c267808d144e07640a581ff11b20414480806b151211e40e6818f0991006e00989d50076276c0088347000e09a400f40158022276c1a3801313aa001c02984cf007629844eb800305be00544ee801b0356059409e80a50221006e0008b7f04b9005600989d500760b7c008808313b5004e34289d68023276c00189d70012362401d83c700da24bc636801304d200446a58015007a376400d80f501e600043cd8769029e19ec34589d517ea058410d8be1000e1dac6178b430ec2278c5b68a3d00aa123401181c1037a357c3f580e511561ce44f98d0f1bda149410b80d7016e235c4f084d1101a1f42011c06d0076069c0d082f71659006e00d867b13ad006e4ed803b0026000c4eb806d0d1e005401e8011078e01244b98b2d0ff2275417b867d003606aa00ac03b13b6000c008801513ae01b4347879b00920f1c009818712e6134459688b7028e06ac00dc9d7009203c40b281b90ff21f8c09e89d513ba02940518158802b276c00189d700760f1c134808d013a017c345867b04e2275400a8037008607040a3801b00021c04077802b0991006e4eb867b0006017c4ea868b007600540218147013a09c44ed83c70d1e004c00881ab0092059400d813c802b)) (q (ReplayFast.packedGroup 4 0xf1c000805105be134445b814705da2cb4151808d118602cc16e84f90292007c015809902f6004c4ec826900e20154031811310621c140a28169001e00441ba89e90a22228c497816f0bae01bc2d480df007e1b0c31181f90b81002600487050e9a161c34b80eb0e2900360068005011a0f1c4eb89d104d21c14066804b0e9a030c34b8714801b0024038805500c606aa004c00b000a27741e3800705be134445b814705da2cb4151808d118602cc16e84f90292026400989d904d2038c00481450a4a222c007801106ea028c497843d13d211140374001801a275c000802f035500360058005000e09a44eb82df03b61cf400e809902f6120c16e83c713a2005c0058005000e275c16f801504d2076c39e808d00a600c404c848305ba0f1c01c800d05da04f4380825909f209e403e83e1028a228c059805b00d201b44ee835f08aa056c220828d13d1005e452801700320014005800713ae0b7c00a826903b61cf404c848305ba02341e38147001a253c3fb804d09f21b0405e810500360f8418e401b8472176200cc2ed027a1c0427c82790d12062c1f084911146132438f8a76802f275c0178680802b002c00281db05ba02341e389d104d21c1401b8015000200e400682ed027a1c0417282790d1200842d9818b0859005601786808027) (ReplayFast.packedGroup 1 0x275c000868513a9000600089d30cf6275a000c9db0006015c4eb800100a20034002800100a202341e389d713a209a42d980090016001400389d713a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000820009040000000080000000000000000100840800004a0000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000820009040000000080000000000000000100840800004a0000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000820009040000000080000000000000000100840800004a0000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 55, 58, 79, 86, 91, 100, 171, 206, 212, 215, 229, 235, 250] 0x4000820009040000000080000000000000000100840800004a0000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)

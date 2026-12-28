import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x10ae0e41a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd55a3246)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13e675282)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb5563234)) (leaf 0xea1cc32835)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x125643274)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf15db256)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x15aeae292)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023e440879)) (leaf 0x1021c434831)) (.fork (.fork (leaf 0xce12423843) (leaf 0x13683c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe35bf37c)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x149e8c288)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x11f88e)) (leaf 0x1021fc3d877)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x133e604be)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xff5f73ec)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x16bed029c)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 25 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 10 5 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 40 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 1 4 (by decide))⟩,(up h 58 [57, 50, 26] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 33 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 18 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 48 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 56 [52, 64, 24] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 14 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 43 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 63 [64, 61, 59] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 37 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc1c837)) (.fork (leaf 0xfa1b42682d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110e1a268)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdcdb224a)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x144e82286)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x11d80a)) (leaf 0x106a0b)) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12ce52278)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12e82c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1626bd578)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c668cb)) (leaf 0x1e61cc31853)) (.fork (.fork (leaf 0xd216424809) (leaf 0x1388c0)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe9dcc252)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x14785e)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xcd593242)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x140850)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1318b2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x176ee65ca)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 27 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 42 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 4 0 (by decide))⟩,(conC h 2 (by decide))⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 35 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 57 [49, 41, 121] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 16 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 8 3 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 56 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xee19c1b827)) (.fork (leaf 0xfa1b43582d) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10de14426)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd95ab248)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x141e7c284)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xb956b236)) (leaf 0x1ea1d432855)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x128e4a276)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf55e3258)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x15eeb6294)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec4f89b)) (leaf 0x1e61ec3b873)) (.fork (.fork (leaf 0xa212423809) (leaf 0x13783e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xe65c5388)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x14d69328a)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x120890)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x136e6627e)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1025fd3f8)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x150870)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 26 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 11 6 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 41 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 2 5 (by decide))⟩,(up h 58 [50, 42, 122] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 34 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 19 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 57 [59, 61, 121] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 15 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 38 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 23 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c2884f)) (leaf 0xde1ac2782f)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x113e2026a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xe05b924c)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x144858)) (leaf 0x1de3b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x11e88c)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x130e5a27a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xfcdf225c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14d86a)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb155b2b4)) (leaf 0x3c83d0760e81cc31052)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12163b272)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xeddd4254)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1566a5290)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xd159b244)) (leaf 0x3183304e09011a2284200c)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13b66f4dc)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x108e0a264)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1538f6)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 55 [53, 39, 23] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 28 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 13 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 0 3 (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 121] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 32 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 17 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 47 4 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 9 4 (by decide))⟩,(low h 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 39 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 25 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xda19416825)) (.fork (leaf 0xe21b43582d) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10ce12422)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x124898)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1428d4)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x11b806)) (leaf 0xfa1d432855)) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x126e46274)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12c8a8)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x15deb4294)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be33c4f88f)) (leaf 0xf61d439833)) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11762744c)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x128820)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14c69128a)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xc758730c)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x134e624c2)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x130830)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14f8ee)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 26 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 58 [62, 50, 42] (by decide))⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 49 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 57 [58, 61, 25] (by decide))⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 29 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 6 5 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xde19c27847)) (.fork (leaf 0xe21bc2782f) (leaf 0x63e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x111e1c268)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdedb624c)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x145e84286)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xc05792f0)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x13d8ca)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xfb5ef3dc)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1656c3298)) (leaf 0x2023e47a8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc6b8d3)) (leaf 0x3c83d0740e618829032)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11f637270)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12a824)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x153ea028e)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xcf597242)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a66d4d8)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x106605262)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1528f4)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 27 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 42 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 4 5 (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 51 6 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 57 [58, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 31 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 8 7 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 24 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1622bc1882f)) (.fork (leaf 0xfa1b43284d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1348b8)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xdbdb024a)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x142e7e284)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xbc5712e0)) (leaf 0xfe1dc39867)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13c848)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf7de825a)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1616bb574)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a2ec5a8b3)) (leaf 0xf61cc31833)) (.fork (.fork (leaf 0xb212422809) (leaf 0x11b62f26e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xe7dc838e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x14f69728c)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xcb58f240)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x137e6827e)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1035ff3fc)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x173ee02a0)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 41 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(prev h 3 4 (by decide))⟩,(up h 59 [57, 63, 51] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 50 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 57 [61, 49, 25] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 30 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 15 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 7 6 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 38 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 23 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 55 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x20238440861)) (leaf 0x1de1bc3384f)) (.fork (.fork (leaf 0xca13424845) (leaf 0x114e2226a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xe25bd24e)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x148e8a288)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc3d802fe)) (leaf 0x2f43e83f07c0f61c83503a)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x132e5e27c)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xfe5f525e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1696cb29a)) (leaf 0x2023fc60881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xb355f2bc)) (leaf 0xf21d439835)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12363f272)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x12b826)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xce19431823) (leaf 0x149862)) (leaf 0x1ee3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x123816)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb215429845) (leaf 0x1418d2)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x109e0c416)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1548f8)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 55 [51, 39, 119] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 28 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 43 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 5 5 (by decide))⟩,(low h 61 [62, 63, 57, 53, 29, 125] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 37 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 52 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 58 [57, 60, 26] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 32 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 25 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14227c1081f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10c611266)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd65a5348)) (leaf 0x11518f)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13f677282)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb6565234)) (leaf 0xf21d432855)) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x125e44274)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xf25dd256)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14a8e4)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023fc4087f)) (leaf 0x3c03886e0d81a028030)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x116e2626c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe45c124e)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1458da)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xc6d8623e)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xc214427849) (leaf 0x1346614c0)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xffdf83ee)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x16ced229c)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 26 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 6 1 4 (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 58 [60, 50, 42] (by decide))⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 33 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 18 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 29 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 14 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 6 4 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 22 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 53 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xda19426845)) (.fork (leaf 0xe21bc3584f) (leaf 0x2bd))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11161b268)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xdd5b324a)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x145683286)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xbf57723a)) (leaf 0x1021e43b859)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x12de54278)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xfadee25c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x14c8e8)) (leaf 0x1ee35c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3ac678cb)) (leaf 0x1e61cc29833)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e635270)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xeadce252)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x152e9e28e)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xce595242)) (leaf 0x19626c45883)) (.fork (.fork (leaf 0x107151) (leaf 0x139e6c280)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x105e04262)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1776e75cc)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 27 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 42 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 4 3 (by decide))⟩,(up h 60 [59, 64, 44] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 35 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 57 [41, 25, 121] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 31 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 16 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 8 5 (by decide))⟩,(up h 69 [65, 77, 101] (by decide))⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 39 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 24 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xde1ac1782b)) (.fork (leaf 0xe21b43284d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10e615428)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12581a)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x14267d284)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0xba56d236)) (leaf 0xf21dc39867)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x129e4c276)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12d8aa)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda19431845) (leaf 0x14b8e6)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17e2dc578a7)) (leaf 0x1e61dc39853)) (.fork (.fork (leaf 0xd212423809) (leaf 0x11a62d26e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xe75c7250)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x14685c)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xca58d240)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13766727e)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x102dfe3fa)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x172ede2a0)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 26 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 41 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(inc h 2 7 (by decide))⟩,(up h 59 [60, 57, 51] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 34 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 57 [59, 41, 121] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 30 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 15 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 38 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 23 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xea1cc2a853)) (leaf 0xfe1bc3382f)) (.fork (.fork (leaf 0xca15422843) (leaf 0x11462126a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe0dba24c)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x148689288)) (leaf 0x1de3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc357f23c)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e84c)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12f82e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x168eca29a)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xb255d2b8)) (leaf 0xf21d439865)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12263d272)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xee5d53a8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1576a7290)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd259d338)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13be704de)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x10960b414)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x17e6f52a6)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 55 [51, 63, 23] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 28 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 13 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 5 4 (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 52 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 58 [57, 60, 50] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 32 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(prev h 17 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 47 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 9 6 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 39 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 25 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xea1941a825)) (.fork (leaf 0xda1ac3284d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10d613424)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd85a9248)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x14167b284)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb8569236)) (leaf 0xfa1d42a835)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13b8c6)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf45e1258)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x15e6b5294)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c4f897)) (leaf 0x1e61d439853)) (.fork (.fork (leaf 0x105147) (leaf 0x11862926c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xe5dc4250)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14ce9228a)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc8589310)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13f8ce)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x101dfc260)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x16fed829e)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 26 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 11 4 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 41 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 2 3 (by decide))⟩,(up h 58 [62, 42, 26] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 19 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 57 [58, 41, 121] (by decide))⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 29 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 15 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 6 7 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 23 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xbe16c2784b)) (leaf 0xde1ac3384f)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13583a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xdf5b736c)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x146685286)) (leaf 0x1ca38c52865)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xc157b2f4)) (leaf 0xfa1ec3986b)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12fe5827a)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xfbdf03de)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x165ec4298)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3cc728e3)) (leaf 0x3c83d0760e81cc29032)) (.fork (.fork (leaf 0xd613425843) (leaf 0x139842)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xecdd2254)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x148860)) (leaf 0x1101ef)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x122894)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13ae6e4da)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x107607262)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x17aeee2a4)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 55 [53, 51, 39] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 13 4 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 42 7 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 4 7 (by decide))⟩,(up h 61 [62, 57, 53] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 36 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 21 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 51 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 57 [58, 59, 61, 41, 25, 121] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 17 3 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 47 0 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 24 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xea1cc1a833)) (.fork (leaf 0xda1942682d) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x110619268)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xdc5b124a)) (leaf 0x16a25449815)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x143856)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbd5732e4)) (leaf 0x1ee1dc39867)) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x12be50278)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xf8dea25a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x161ebc576)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5b8b3)) (leaf 0x1e61ec39853)) (.fork (.fork (leaf 0xb214424809) (leaf 0x11c63126e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1298a2)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x15069928c)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x121812)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13866927e)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x103e003fe)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1518f2)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 27 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 74 [73, 90, 10] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 59 [57, 51, 123] (by decide))⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 35 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 57 [61, 41, 121] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 30 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 38 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 23 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 56 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xee1cc33863)) (leaf 0x108a0f)) (.fork (.fork (leaf 0xca15426845) (leaf 0x11562326a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe2dbe37a)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14968b288)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xc4d82302)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13365f4bc)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xfedf63ea)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14e86c)) (leaf 0x2023e478881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb4561234)) (leaf 0xfa1d439855)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13a8c4)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xf05d9256)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x159eac292)) (leaf 0x1e638c59873)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xd45a1246)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xea15429815) (leaf 0x13de74282)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10a60d418)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x181efc2a8)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(conC h 3 (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 28 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 43 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(prev h 5 7 (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 37 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 58 [57, 62, 42] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 18 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 48 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 10 3 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 40 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 25 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d61ac2582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x133836)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd5da4246)) (leaf 0x11018f)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13ee76282)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb5d64234)) (leaf 0xea1cc2a835)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x125643484)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf1ddc256)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x15b6af292)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023f44087d)) (leaf 0x1021c428831)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1368bc)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xe3dc037e)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x149e8c516)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xc658523e)) (leaf 0x1021fc3b85f)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13466127c)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xffdf825e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x16c6d129c)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 40 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 58 [57, 42, 26] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 33 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 18 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 48 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 56 [64, 40, 24] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 43 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 6 3 (by decide))⟩,(up h 63 [64, 59, 47] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 22 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x20230440841)) (.fork (leaf 0xe21bc35867) (leaf 0x2bb))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x110e1a432)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdcdb2362)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x144e82502)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x11d88a)) (leaf 0x1021e43b869)) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x12d653278)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12e8ac)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x14c868)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3ac668cb)) (leaf 0x1e61cc31833)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11de34270)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xea5cd252)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1478de)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xcdd94242)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x106151) (leaf 0x1408d0)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x105603262)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1776e72a2)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 27 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 42 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 60 [59, 64, 52] (by decide))⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 35 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 57 [49, 25, 121] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 8 4 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 39 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 24 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x620bc1682b)) (.fork (leaf 0xda1ac2682d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10e615266)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd9dac248)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x141e7c4f6)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xb9d6c236)) (leaf 0x1ea1d432835)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12964b276)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf5de4258)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x15eeb656a)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da394568a5)) (leaf 0xee1cc29833)) (.fork (.fork (leaf 0xb212423809) (leaf 0x1378be)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xe6dc6250)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14d693524)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xc9d8c240)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x136e664ca)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x102dfe260)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1508f0)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 26 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 11 7 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 41 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(inc h 2 6 (by decide))⟩,(up h 58 [50, 26, 122] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 34 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 19 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 57 [59, 41, 25] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 15 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 7 3 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 38 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 23 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xba16c2a853)) (leaf 0xfe1bc3384f)) (.fork (.fork (leaf 0xca13422843) (leaf 0x113e2043e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xe05b9370)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1448d8)) (leaf 0x1da3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xc2d7e23c)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13165b27a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xfcdf23e2)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1686c929a)) (leaf 0x2023fc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xb1d5c2b6)) (leaf 0x1e83b0740e618829032)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x121e3c272)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xee5d5254)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x156ea6290)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xd1d9c244)) (leaf 0x10f18d)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13be70280)) (leaf 0x1ba36c6985b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x10960b264)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x17def42a6)) (leaf 0x7a0b40e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 55 [51, 63, 39] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 28 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 13 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 5 3 (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 36 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 52 5 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 0 4 (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 25] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 32 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 17 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 47 5 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 39 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 25 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15a29416825)) (.fork (leaf 0xfa1b435865) (leaf 0x1568fc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x10d613266)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xd7da8248)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x140e7a284)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xb7d68236)) (leaf 0xfa1d432835)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13b846)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf3de0258)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15deb4566)) (leaf 0x1f23d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c5788f)) (leaf 0x1e61ec3a873)) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x117e2826c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1288a0)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14c691520)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xc7d8830e)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13f84e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1308b0)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x16f6d729e)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 26 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 11 3 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 41 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 58 [62, 50, 26] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 19 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 57 [58, 61, 121] (by decide))⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 29 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 6 6 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xa213c2684b)) (leaf 0xfe1bc35867)) (.fork (.fork (leaf 0xc612c21803) (leaf 0x111e1c436)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xdf5b724c)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x145e84506)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xc0d7a2f2)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12f65727a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xfbdf025c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1656c3584)) (leaf 0x2023e46c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac728e3)) (leaf 0x3c83b0740e618829032)) (.fork (.fork (leaf 0xb613425843) (leaf 0x11fe38270)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x12a8a4)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1546a128e)) (leaf 0x3dc3f8780ef1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x122814)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13ae6e280)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x106e06262)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17a6ed2a4)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 55 [53, 51, 63] (by decide))⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 27 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 42 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 4 6 (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 36 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 51 6 (by decide))⟩,(up h 124 [128, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 57 [58, 59, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 31 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 46 7 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x720dc1a833)) (.fork (leaf 0xfa1b43282d) (leaf 0x2b3))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10fe18268)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xdbdb035e)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x142e7e4fa)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xbcd722e2)) (leaf 0xee1cc33837)) (.fork (.fork (leaf 0xa213c25847) (leaf 0x13c8c8)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xf85e925a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x161ebc296)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e61ec39863)) (.fork (.fork (leaf 0xd212422809) (leaf 0x11be3026e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x129822)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x14fe9828c)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xcbd9031e)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x137e684ce)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x103e00260)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x151872)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 27 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(prev h 12 4 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 41 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 59 [57, 51, 27] (by decide))⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 57 [61, 49, 121] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 30 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 38 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 23 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd219c32863)) (leaf 0x1de1bc3382f)) (.fork (.fork (leaf 0xca15424845) (leaf 0x114e22442)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe2dbe24e)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x148e8a512)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc4581300)) (leaf 0x10317b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13365f27c)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xfedf625e)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1696cb594)) (leaf 0x2023f478881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x11a804)) (leaf 0xfa1d439865)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a844)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12b8a6)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1498e2)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x123896)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x13d673282)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x10a60d264)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1816fb2a8)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 55 [51, 23, 119] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 28 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 43 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 60 0 1 (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 52 7 (by decide))⟩,(up h 128 [126, 120, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 58 [57, 62, 50] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 40 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 25 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7a0d416825)) (.fork (leaf 0xe21b435865) (leaf 0x185703604))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10ce12266)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x124818)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x142854)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xb6d66234)) (leaf 0xf21d42a835)) (.fork (.fork (leaf 0x10614b) (leaf 0x126645274)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12c828)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x15d6b3294)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3345688d)) (leaf 0x1e61dc3a873)) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x11762726c)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xe45c1380)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x14be9028a)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xc758723e)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xe214427849) (leaf 0x134e6227c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1005f93f0)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14f86e)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 26 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 1 7 (by decide))⟩,(up h 58 [60, 42, 26] (by decide))⟩,⟨⟨(bitC h 36 0 2 (by decide)),(inc h 33 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 49 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 57 [58, 59, 121] (by decide))⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 29 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(prev h 14 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 6 5 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 22 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xea1942a845)) (.fork (leaf 0xe21bc3384f) (leaf 0x2bf))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11161b434)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x12689c)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x145683504)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xbfd782ee)) (leaf 0x1021e43b839)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13d84a)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xfb5ef25c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x164ec2298)) (leaf 0x2023e47a8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be36c6b8d3)) (leaf 0x3c83d0760e618829032)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11ee36270)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xeb5cf252)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x15369f28e)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xced96242)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xb615429843) (leaf 0x13a66d280)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x105e04406)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x152874)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 27 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 42 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 4 4 (by decide))⟩,(up h 60 [59, 64, 28] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 21 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 51 5 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 57 [59, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 31 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 16 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 8 6 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 24 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1622b41882d)) (.fork (leaf 0xe21b43282d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x134838)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xdb5af24a)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14267d4f8)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0xbbd702de)) (leaf 0xf21dc33837)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12a64d276)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xf75e725a)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1616bb296)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722dc5a8b3)) (leaf 0x1e61dc39833)) (.fork (.fork (leaf 0xa212422809) (leaf 0x11ae2e26e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xe75c738c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1468dc)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xcad8e240)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xc214426811) (leaf 0x1376674cc)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1035ff260)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1736df2a0)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 12 3 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 41 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(prev h 3 3 (by decide))⟩,(up h 59 [60, 51, 27] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 34 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 57 [59, 25, 121] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 30 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 15 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 38 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 23 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 55 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xf61cc2d853)) (leaf 0xde19c2782f)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x114621440)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x12789e)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x148689510)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xc357f2fc)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13e8cc)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x12f8ae)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x168eca592)) (leaf 0x2023fc78881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb2d5e2ba)) (leaf 0xf21d439855)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x122e3e272)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xeedd63aa)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xce19431843) (leaf 0x157ea8290)) (leaf 0x1ea3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd2d9e33a)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x141852)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x109e0c264)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x154878)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 55 [51, 39, 23] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 28 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 43 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 5 4 (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 52 6 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 0 6 (by decide))⟩,(up h 58 [57, 60, 42] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 32 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 17 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 9 7 (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 25 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xde19c17827)) (.fork (leaf 0xda1ac3282d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x10de14266)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xd8daa248)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14167b4f4)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb8d6a236)) (leaf 0xea1942a835)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x128649276)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf4de2258)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x15e6b5568)) (leaf 0x1fa3d4798e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee35c5b897)) (leaf 0xf61dc39833)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x118e2a26c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xe65c5250)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14ce92522)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x120810)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xe214427811) (leaf 0x13666527e)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1025fd260)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1706d929e)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 26 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 11 5 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 41 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 2 4 (by decide))⟩,(up h 58 [50, 42, 26] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 34 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 19 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 57 [59, 61, 25] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 29 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 15 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 23 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xf61ac2d84b)) (leaf 0xde1ac3382f)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11361f26a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xdfdb824c)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x146685508)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11e80c)) (leaf 0xfa1ec3985b)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13065927a)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xfc5f13e0)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x165ec4586)) (leaf 0x2023f47a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xb0d5a2b2)) (leaf 0x3c83d0760e81cc31032)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1398c2)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xed5d3254)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1488e0)) (leaf 0x1161ef)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xd0d9a244)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x13b66f280)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1328b4)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x153876)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 55 [53, 51, 23] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 28 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 42 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 61 [62, 57, 45] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 36 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 51 7 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 0 2 (by decide))⟩,(low h 57 [58, 59, 61, 49, 25, 121] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 17 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 39 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da1b43284d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x110619430)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xdc5b1360)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x144681286)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbdd742e6)) (leaf 0xfe1dc33837)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12c651278)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf95eb25a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1626bd296)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c678c7)) (leaf 0x1e61ec39833)) (.fork (.fork (leaf 0xd214424809) (leaf 0x138840)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe95cb252)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x150e9a28c)) (leaf 0x1e23bc678af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x121892)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1386694d0)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x131832)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x176ee62a2)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 27 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 12 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 42 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 3 7 (by decide))⟩,(up h 59 [63, 51, 27] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 35 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 20 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 57 [61, 25, 121] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 16 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 38 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 56 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023c440871)) (leaf 0x1021c436851)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x115623444)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe35bf24e)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x14968b514)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x11f80e)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x133e6027c)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xff5f725e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x14e8ec)) (leaf 0x2023c460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xb4d62234)) (leaf 0xea1cc32855)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x124e42274)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf0dda256)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xd619431823) (leaf 0x15a6ad292)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xd4da2246)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0xb215422815) (leaf 0x13de744e6)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x10ae0e264)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x15587a)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 56 [54, 64, 40] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 28 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 43 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 37 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 58 [57, 50, 42] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 33 3 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 18 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 10 4 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 40 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 25 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37e441482b09bf30ad43e84df78b6e1f526facd5b095537ce2db8de69be311ac3ea4d8f8a52363a6f7c26904c634f26f6c7d11a863774321869c9bd70ecc1dd8c8707a635026f4c7cb023a10bc6b04dd584ea375268fc6d71a3e1b726f3c7a10bb137966a485b10a9a151a6f1c11d078137860be87ca9bbf1e443ac87b09bbb1a9c3508d429bb71f3c27686a70cf137661a483331baf0bcc17a8d3c9bab09b469e4dd3893612742ef4dd181aa035c6a04dcf8d361f426e6c2eb05ce34f26e5c34f1b9301f40584dc784de36326e2c2f105de34f26e1c2bb058235026e0cc19185136166c28a789b7f361453b4dbd9b0a29d26ddcd8514e536e66c28a709b0336044c94db79b0226426dacd81131d36ce6c0898c9b6336044c54d659aca26126d7cd65130536b66b289809b5735944bf4da99aca25f26b4cd6912cd369e6b489649b4b35a44b14da39ad225826d0cd6912bd35be6b789109b3f35bc4874d9d9ade24326cdcd6f121535ee6bd88f29aeb35d44714d999aea23826bbcd7711a935ae6bb88d29acf23146b38d6b116d365e6b388b29b2b1f1c2804d938f8613c26c8c7c50495363e3e280929b1b0d0c1994d8b8f961644425858e9b1300fc0584d878b26154c2b94d8594da352c5374d838bca179c2f485eb1a861ae435e87e09ac305e43e54d6380fa01ca6b8c7230e4a34fa6b6c7cf0522314c14b4d6992b635244ae4d6592f225ec6b9c55f023e1f2a6bcc969101625aa6c0c9871aa226226bfc9151afe35f46b789451b02240c48889211afe251c49389309b0324dc47c880311f535fe6bf8d811ade244c6be89051af223dc6ba88e91ae635946b48d6d1ae2358c6b08c27184a21e26b0cd61110d358e6b188949ae335c444f4d6d9ada22b26b4cd69117935966b288cc9ae735cc46d4d81922a24926bfc9271269359e6b388a11a8a228a6b3cd67114935be4838d4f121135f66bd8d7911e935ee6bd8d7d1ade35ac6b388c71192230445a88b71162229467388a29afb35dc46b4d7b9aea23926bccd791aee35cc46c4d799aea239a6bbc8cf1a9a23426bac8dd1a8e237a6b9cd651ade232a6b2cd691aca22ea6b4cd6d1ad222aa6b6cd711ada22726b8cd711ae6309461188769ae735844424d719ac6224a6b7cd651ad622e26b2cd691aca22a26b4cd6d1ad2226a6b6cd6d1ade308c61088749adf35844414d6d9ac622426b5cd651ace229a6b2cd691aca22626b4cd691ad6308460f88729ad735844404d699ac6223a6b3cd65112e359c6b48c1d183621ba6b4cd6110f9359e6b1888a9acb35946b38c1f183a21c26b3cd6110fd35964468d638f8a22226b0c7c110f5357e00488450015357600488430015356e004884100153566004883f0015355e00488390015355600488230015354e00287f1000d354600287ef000d353e00287ed000d353600287eb000d352e00087e90005352600087e70005351e00087e50005351600087e30005350e3e387c30fb935063e287c10fb534fe3e187c70fb134f63e087c50fad34ee00587bf001134e600587bd001134de00587bb001134d600587b9001134ce00587b7001134c63d9800a9a5f1ebc0054d2d8f56002a695c7a9001534a63d3800a9a4f1dcc0054d258ee2002a691c7170015348632780069a3f19340034d1d8c96001a68dc63b0005346631c80029a2f18dc0014d158c6a002a689c56b000d34462b480069a1f159c0034d0d8aca001a685c563000d34262b080069a0f15140014d058a86000a681c52d000d3406295800699ff14640014cfd8a2e000a67dc515000533e6288800699ef143c0034cf58a1a001a679c50b000d33c6284800699df141c0034ced89ca000a675c4e3000533a6270800299cf137c0014ce5800e13740024ce3800e136c0024ce1800e13640024cdf800e135c0024cdd800e13540024cdb800e134c0024cd9800613440004cd78006133c0004cd5800613340004cd38006132c0004cd1800613240004ccf8006131c0004ccd89860022665c4c10011332625e8008998f12a40044cc5894e0022661c4a5001133062518008997f110c0044cbd8882002265dc43f001132e61b78008996f0db40044cb586d60022659c369001132c61308004995f097c0024cad84ba0012655c25b000932a612c8004994f095c0024ca584aa0012651c253000932861288004993f093c0024c9d8456000264dc229000132661138000992f08940004c9584460002649c2210011324610f8008991f08740044c8d82660012645c131000932260978004990f04b40024c8582560012641c12900093206093800498ff04940024c7d8246001263dc121000931e6079800098ef03c40004c7581de0002639c0ad000931c6055800498df02a40024c6d814e0012635c0a5000931a6051800498cf02840024c65813e0012631c09d0009318604d800498bf01c40004c5d80de000262dc06d00013166034800498af019c0024c5580ca0012629c063000931460308004989f017c0024c4d80ba0012625c05b0009312602c8004988f015c0024c4580520002621c027000131060028025000d30fe0028023000d30f60028021000d30ee002801f000d30e6002801d000d30de002801b000d30d60008017000530ce0008015000530c60008013000530be0008011000530b6000800f000530ae000800d0005) (q (ReplayFast.packedGroup 6 0x3e4633e87ce9f1f19ec3e74f8d8d3e1f427c5c69d0fa13e2634c87d09f0f352407a4f8586061f4a7c1c3070fa53e0618487d29eff0c343e94d579aae0dc27bec30b0fa53dee6a380729ef30a443e74f779a8a00aa7bac17f0f953dce14787ce9ee3354409a4f6f9ab211127b6c17b0f953dae0b487c89ed3058c3e44f679a9a01aa7b2c15f0f913d8e0b287c89ec3059c3e44f5f9a92151a7aec2af0fa13d6e14b87ce9eb30a543e74f5785261f3a7aac5730f913d4e2b787c89ea319d43e74f4f9aba1ec27a6c6790f9d3d2e15b87d09e930ab43e84f478f0a1f527a2cd5f0f693d0e3bf87d49e83182c3e64f3f8f0e1f5279ec7830fa93cee3c087d49e7311a43ea4f379a8e146a79ac6070f993cce30187cc9e63357c2624ee587b20f7c3ef4d75807e00f43e784ef0f9136966d28d7512a6252c06e89489aeb35d4493892b122a3b92797cb311cd22cca796c6050f993cae0b087c89e531f2c0a081171ac13c9e3e58111030e383a792c9c90b2e272a791c37f1a79381e62c8c4d1c0d3c8662b8d409e3f1d0443187389dc33b844614e259c4a2fb278ece2517d535d66ba89409daf3b5c4774ecd9d9a23f278dc6770f9d3c665e3843917913c5e21984270fbd3c5657082c315c53b266a382eb1d913c4e50b85ed14313c463e78291194e0a4a787cdcd068e0ce2786c59b034e350c6a98d409e17294c6cf8a509e13289450b882114313c1e57086a915c53c1631586029e0714cc3014f01823a0f2277fc23d0fa53bf63a68ebc9df71f4434e8649078d3be60c087ca9def367c31287cb086e01446b04ef5823218943e54ef38f221e343f04ef18a3a1f4c1a380b09ddf1e543e9823d07653aae3e8826506be3aaa776c7651d2a1ce2775c23d091e0eca774c0b90fea02d2773c23d08fe0eca6b3c5271bcd35fe218813b0809367e3e6821b0c5e1f2a682cd050fa935be0858e7c9ad30c5c3e94d6585661f426c0cd4509cd35e657082d315c53b8e7718d791b0235946d389771ad235bc48a8d9f123a249c4974d6f924e35bc49889431afe25626bcc995133d3b8e4d989b11dc626846bc89a29dc7369c4b98daf1b6e35de4ca899c9b4f369c6bb8d7512863b8c6b789329aef255c6ba893f126e25544a58805129135d67718927125d3b966ce89189dc736746cf891e9b3b36747718ee51aea35dc7708d669dcb3b5c4784ee39d9a23fa770c8bf1ce223026aaca5f1aaa298276fca991aa62a6a76ecaa71dba2a9c1398aa89dbb1f3c76e8aa704fa2aa276ec7d10cb22aa276dcb6106c62d8a6bdcbbd1cf62efa76ccc091aba302a6becc111abe304a6b7cd9f124635bc7668d7d1205367e6cf8ed91dae35ea76ccecd12013b5e475808911d93b5676a8a8d04922a2a76ac7d1151619245464ed386e637aa768c7cb031601146f04ecf942e07fc50c4ecd91f214a447d4ecb95b62bbc5788ae115c62b544188aca9d9301fc0394c7d8f9605e463e817c9d8f350c6a78d409d8b1f543c985a90f093b0e2f485e71bb93afe6a5826b1d7d3aee3558eba9d831d6c3a4873e9d7f08cc1164ebd8e82219439d4ebb8d5e350a75cc2db1d6f1aa43e74eb597460f745d24d098f96162c6848cf91a8534263e58e771a12162a759c2dd05aa3502758c7cb0c62157473b4eaf98e631b40e44ead88da1f52755c7d11b863504754c0471bf13a9e38d871d1a7d3a962b887c89d4706a40d58d3c9d3f1f3c14b8d6d07760ecc6578e9e9d43374401b80b29d3f321c6a04e9d8c3a082c3e44e9b8c2a18643e4803b01653a660d580729d2f07b40d480f9039d3a56332866b1a7d39c673880530f953a4e207837d07653a461bb8e8f876a3a361e983d51a813a2e1c983911a793a2635b86c11a853a1e63f8c8d078d3a160f78d409d071d3c3a9823d05213a0604380b09cff1d2c32e873a9cfb07243fe81cc9cf7107c3a887ce9cf3040c7044e778b121f2a73ac3d502060ee2739c3cb101e0f12738c05509fe1f42737c7d30636121411f83029cdb167c2d187e09cd71f2c3e88e3b086238ac1568179194231f46a04e259c4a1f4a734c6ef0dd2350a733c65d0e461cea732c48f0609398e2fb87e09cc30ac43e84e5f939e279272eca1703e6286272dc70d0dfd3966370884d0db5395e30687cc9c6b0dd471a4e558dc2213c36f4e538f96383c4078de09ca32f446ac8bd29c9f0dec2384e4d842a0342725c8010195392619a88330661391e5828b189c8b1d9432a873c9c872db46ab8b6e9c831d943a24e3997e638e2719ce330f9d38fe41a846e9c7b0dec2344e3b8fa210c41584d5b9ab62ff271ccd5b17f538be71787d29c6f197c33a4e3588fe11c2682c471103a119a68dcd1b1a0938ce34486830ced343e3e485711a1e15ba718c48308d938be1848827061538b63b2873c9c571f2c2188de09c4f35647134e2997460f5c5d24e27880e0f3c21184449c4b2f9c2488be89c471a7c425869c9c431f3c33a88610ce5387e37587e09ab72fdc6ad8bf89c3b1d3c32a873c9c3717042df8d3e9c231b347084e198b7a16ec69f4e179ae607846f94e1580320252709ccff1a7d38463658d3e9c1f060c3e54e0d8d461a943f04d059a0a34fa705c6450d2938261db88270771381e08e842f030938163e8869710c21a52701c60b0f99380631586069bff1d3c6fec7651bf7195439e4df98fa2) (ReplayFast.packedGroup 6 0x14842ef509989da3c6c67c8ea49a1b156c2f385e09a27344c68685e099ef3d4467b8f90a12f120c79c5095881e35fa849c5231e6d42462128404a11f06d40d99040a11b1d847a2508b8eb61d1c3a1506988fe41a27b5c7c91ed220247b550399bba17cc81c5089836206bc8205087827a34f2842cf9d1f123474684508389d23602840c37906ee34f283fc02f1d0141f6393838f0fa941ee07d81191f0d41e607d81371f0d41de3b28738a0eb3d5c4128f58a0e718fc7d050718c2a183a837c49108fe3cf2836cc5118aa02da835c7c9031600e47d9506989223cea833c74d0e89419613790449e470df47914e81840e3a02831c107083a08f4775883b0761418601781391eed38d671a87d4a0bf06d40d98d3ca0bb1f5424081af1e71416e11a8f94a0b3045c7c35057871a0e2c69e50558f92107408390539eca204c7955051830e062c6a0504f810e3e8a826c7cf047a10747bc504b8e9e3af2824c47f08e5411e3e4803903163d8a822c03102863dda821c3550fa5410614082831a7940fe6ba9037016240f604387d2a0771c7c3908d3ea07338342f78ddca06f40dc1a887d2a06f1c143e750358f9a18547a04ddf8f9a14dc7994d5d8e06357430f8ddea06702e43ff80b2a063020c05a502f970e2e6276bcb7d16b23b5a816cb35168d40ae5868b26a0532c34590502795ce2bf2812cedd15a1408e55d8ad09dbf2aec56b4d559aaa3b7a810ca1d14613f4650e8a369fb33f3c5034dbb93e6281a6dcc9f3141936866d089e49f9b3f344e04db5934e27027ebcfcd13753f764d389ba9fc33f7c7f08b369fbf3f6c7ef8b229fb73f6c7ee8b0e9fb73c2c7ed8afe9e173b547858ae89dab3b7476a8ad29dbb3b747eb8db51b722a0a76ecedd15793f5e7eb8dbb1fb229227ebcfd51fae28ca7eacfd31faa287a7e9cfcf1fa628227e7cfcf1fa227d27e7cda11f9e279a6d0cda91b4227426d4cfcd1b5226f26b1cd47186237146b14fcd9b623f344d44ea1987630e47504def985a30ac6a2804d1bde00aa763c2dd0d5a1ac416a8ec69e1b16640cf8f0ca03f1f3431585310c05385e2948d9f1c2d407638a8504a0371eb43b64e258f5a140a76cc43d05c935ee250824c9d9b128404b4da79b4e24ec7668d7b12a136c66d38db11db224f2728ce511c493f8e7f18e249fcf39447f350199fc63f9a80bcba1175d40565cf8baea0272e845d65011973e2eb2807cb83172540365c18b90a0172d446b55009965e2d0a803cb2d168540165978b40a0072cb45a05001960a2c6a7ffcadd15e53ff656f8af29ff72b7457a4ff995be2bd27fbcda3158d361651e8d849feb28fc6c24ff3942a28a27f8ca1314513fbe50a8a2a9fdb27b44ff4ee39dc627726cecee313b5369e6d38d9d1235369e48b892c9b8330046e04da597fe37026d7cc01180936de5ff8c049fd73fac4e24d779fd6270a771cfeb1dc6271a6d9cdb313553fae7f58d771b6e36bc6d28da712e93fae6d989ae9fd336cc4d64dc1980637026adcbf51ab538965f28e249fcf2f8c7124f1d97c23c727f2cbdf1e3939465dd8e509fc72ee47284ee1976e3b8276dcbb51dc1365e5d98d969ad72d7c6b54d9996ba3662721cb5b1c863b6c5b34e439c862dca7f0cb1f1fbf2c2c7eecafb1fb72b94785cacf1dab3b7455c4da39512368a6d5ca871b5536b65428dac9dbf2a046da4edd9b723b7476f8a7f1daa2a3a76fcedf15393b7676e8aaa9b0b293c6c24dbf949a36fa6deca4b1b7935565238dba9b733f646dc8d55148a3c2c52a4d559aaa298a7ecca2f1faf286c7eaca051fa727c47e8c9e31f9f27346d0c9b91b533f344d24db1929e3b327e6cd7b1f9a36c46d4896d129a36827e6c995132d35ee49c8ed9922e24a26cdc8b11b3535f64578d9a9b8337046be8ed9181d35f66be8c169b8337046bd8ed9181935ee6be8c149ca339445e78d7b178939467288bd89dc33b845e68d7b17853b867288bd69b2f365c5e58d7b1781365e7288bd49ad735ac76d8b6a9ad7390c5bb4d999b323b6c5b44d999c862dd276bced71db62d9276bce4316e1368e6d18ed71daa2a5a76bcedf1549368e76e8ab29b5736ac6d18ed51529368e76f8aa29b573b745584dad9b5a36ac76a8a929b573b7c5504dad9dba2aba6dacdb51b5a3b545484dad9dbe2a7a6dacedd155936166c28db51e1629726dacd5514d536fe6df8db51e16296a6dacd5514d136f66de8db51e1629626dacd5514cd36ee6dd8db51e16295a6dacd5514c936ce6d98db51b4a25c46d64db3932a266a766cecd1b6636ac6d1896e9d9b26544cc4d9b9b363b3476b8d991ad6365c7704fcb8e4215442d88f5e9f930d9c38987d09f8f123c3e94e999a8e024474c4fc59a92050408b80f49f87351c03d80729f831d3c6fd4fbf8f9a18ac7814eff8f261e5477f83ba9f7b35241bc80fd01e93eee6a3809100e53bbe3c98eee9c9f1f5423f8e4e9cf30f5473c4fb98e0e1c4c19c4d5f9abe1ed26c3cd870f913ede62a8c4b01a13ed66a883d50226061c08181349f671f240b1880702c93ec63ea846f106e11aa725ce4b019d388e71187d09f5f353c0574fad88de1f527d5c4670fa93ea623887d49f4f16343e54fa58aea1f227d1c3050fa53e866a5863c9f3f35643ba4f9d8d2a1f427cdcd5d097d3e6630487cc9f2f18143e64f959a9608b27c9cd4d0a25))) (q (q (ReplayFast.packedGroup 6 0x185430c87c9006a02ca8eec7c902123d8a7b4c6150c323da28edc10307aa0ef28ecc2311a79384e0428f8098c7032c63180c89a3312dc6e34ced99da346470951d795961f445758aed1e0e2adc81151d5868e0bb485251d3816231a40595091880e42428e8c9c91396067c0d38d40a39f1f3c11e840d1ef147367958c831ed132160e38c850395472e6b983c4a393036406d87dea38f1f242aa874d1ea538f63ea847f1c7947162068eeaa2b72e5480890191ab62e6c5d48edb1fca38e48ad51c398de31a40e251c18c9209243e84db1a28a36c28dfc481224946f66e690bea10714c427c90829daf120c7d14e018a663802805c7cb0226061c7ba50dd9aa2350a6d0d1af22be3e827ebd0ff136a35f44938fd70f96397c8a98da09b6743fc4db87cb0f92268c8828db3137e274a78ccf1921b942c678c90b09fc73c647f15043a086402a859d0b320863b5a6cbcf191b2d390e8218e429fd343fc7f44d55a1b6355276ed0ff21b635f476e8ad69b5b436c6d64fd5a1fe35f47ea8a369b57436c6d54ff7a1b63fda6bbd0ff1aed46ee87f8db29f9b35f487f8fcc9fd743fc7f54fdb9afa436c87f8fdb16413b5687f90db1afa3b52812cd7d21fe436c8124fd9a1fe35f47ec4fd3a1fe35f47e94fdf9afa436c87f8fde9e1735f487f90db1e162bf28dccd7d21fe3f5a8dbcd7d21fe3f5451851b5a1fe35f46d04da9a1fe35f46d44db1a1fe35f46d84da7a1fe35f46d34fcfa1fe35f47e78a0c9fdb36747f650199e324062728cf191ca13f9e78c8fe69dc33c647704edb9e323b6a807d0b3201d4036859900c9b33410c6cc4d6ba0862d4c6b551b3a1662dfa8d8d0b3170146be11f87d2a35b127c2158361042e12d479851ab81ae00d405c51a982363e1a8d3c7cd203e18ac69f852f1e6546966a08e8d04760ed28d1cf2b18a23d82782cf050f9946866a08e8d04720ed28cfc5fd0bf6350a8cec4031761466e05b87f30169466621781191ac1465e6548d40a32b1f247d288531d49464e7b688151c1d41563e4803b040e4152763cae11d8e2b8a8c8c349006202c28c7c7cf006241d28c6ca1703fa28628c5c5b71c0546263e782c1006e3d628c3c26b04e234f28c2c7d3010e123c7c251838faa16dc3d08f42a3031e8429086daa2ff1f4c1a38e2ea2fb1f342db87cd0c4e180a8bdcd7d21fe36a472f8da11e4a26da8bcc207016145de38386fe9e97370c1218f4aa2eb021c3e9517381661ff405b5171810207bc0e7516f80760d3c740516d823a3be288cc48f223145ae3e68f351e8214c470d5169959a1f445778af122cf3c5456a8ab5157d45965758aed1e2a2ad481151639ab63f9471c915aa2c3176c42b85d8a2bf194432b8d3e9dc71d3c39d51598e961d0a8aecfc90e0e39226ced0ff1b3a45744da913322b23b8a8aecd771dc544ce88289a0a1672de483e8b7a9e333c643e88bc9216644ca86dd0db0fa5456e6038dc0a2b336cc7f5515798c6318405a5155885a10128a9cf251345454621683c0a29f1f24017840f229b041c795514b887610bc39e5149869a0d4c3ef5147887610bc3a15145929603744a45143868e0cf28a0c04d227544fe38c87889a3b1e843d28fa89a43348468e86e0a27b3e5489682470fa21d947ce513b805e3dda89cc7d50f423cf284ec51f213944de01680431eed44d62178404a1eb1d2c87a4d5f8f3e357a899c7650f9544c611a912ca25f1f443b284fd1f3944b61228f94a17b1f3c6ee90bd1a8544ae6458d409b171f2c2c9855b1b1544a63e78ddd1a8619047c84f8f9f1e3e42893c2c91a81449624d8472a2471f242c985531b0e211c7d250c7811a431a890c4070fbd447e3ce8d5ea23b164c6a14d018dae430c3708d011a85446e3d085270dad446604390eca22f2e5c5d35115939206644e551139ae61782888ca170bea2862887cf25136e3f72886c4891f35369e4938da6a2170e941e44d9b9aea02c26becd7d1aea366a884cabf15a9441e4e4859d1395313e05a8c4f016144164e4818f1395440e3e48d4120a200d47b551018fa21a9c85050ff92d6042c4b450fd878a20a41e450fb8f92154c2ce8f54a1f32e245cb50f781023a3287ac74f1cf643a43e450f39392166c4e550f193de27da877c02f1ed543b608381c6a1d7285c2fc8a18a1d3041c1dc4d0b8bbe342c2ec4d5f8ec2357a873c74f0e75439621d87caa1c709ec13b8d3ca1c3023c7d74dcf8fa23e2442f8dcea1bf13d47c44e458e9e391286ecb951c5240445cd8ba92161436e53d823f14f9436674683c6a0872d548218b56a1af148436e8d030bbd42be1e890aea1ab1b8468086d6a1a715247af50d18f42149c6b38d0b0bbd432e2f290ca9f1f211c7c750cf9296252407380ed1a8143367af8d3ea19717ac3f050c996522cf2863c0751ef5342659e8b4c99bf337c66d8cf31a1143160b683c6a0c3013c83050c38fa2190c3708d211f1943063e88ddd1a86190c7c650bf868e0cca85ec6411e9933d67a98cf51ea942ee3ab8ddaa14342843e850b997362ea285bc35f066142d66b48d40a1672f1c21d8bc8a163406476d8d5b1fca36dc71c8da4a15f0f3c3ef50ad8c8a18fc38d8fa0a15717a46a150a99ae60f02853ce0d1e99429619b882d0665428e4fb8a0aa143427c42f87d109ee1d946e7509f8fa213dc3b28f88a13b17a42ef509b8bd2) (ReplayFast.packedGroup 6 0x436c6be8fe1169536f67f58dbc9aab3fac6aa4dbf9fd636fa7facfeb1fe936167f58d849dab3fac76a50259fd64092785cfeb1e154cae2478107076220ec1d9532988fe0dd41dd4f3f90b63cfa993cd3d01fa42047468e08a64b012c7bb532388ee11f493e532188fa3e6a819c03520653f2e2ae8fcaa42f1b1490b4ecb95b63b2a8eec54d23b94c7e3ea931d8d8a3d0a948c71d25214c6e08283d5077143c65128f091e2643c298cc71d1df94c5e24781c6a62b39ec394907d07654c4e31292711a7e15742f15311939216844e5530f95c21ac457151278b4a47826bccae115c635e48934fa59f4a211c7aa530d82160eca985c6130c361f82984cd531a854c1e04080baa60b321c1dd50e181024382981ccd119aa153c2ae90cca60307c40f587dea5ff30d46178dd6a5fb023c93f5207822a481a97dcd731ebd4be630886231e814bde5c49116a5eb1844311860ea5e72b847448ae2a1431f4421b80511e91337e66f90a0a5e3035477452ef9cf61074943873aa5db43941f78740a5d710dc6f152e98faa1b3c7a152e7892611fc7a352e58bd617727f5ca43041e2902807d00f1fd64b8c4df4feb9fd6275a971c9c9139626dc40c89b4a19b40ec86652e1896e4b7e17490bea5bb124c7c04c8f838e323c0e451a983520e248d452db810e081c96cc1c725af206c0e252d59e9a40fc7c852d3993e328c7be52d1996232ac7be521ba06e486c967cca91f4537266e48d3c9f2b09047ca52cd8f9218548e352cba38209147ce4de38936378a964c13f22814b1e1a7803b01614b1629785311a7d3ebe3e8805106be3d2293ec18d03121f7a634cc6918de49f47d752c38f9e0d0c11e8d6ca583268c6da87c913a6275488289b51fb94afe3b287449c3f1b9470f52bd810e071a95dc78f0f161f8295ccba71dc14ade50b81f914313fbe3138f329fe73fcc7f78a171432283c4108a02a56b14bc2988d709b5b13e46e751b195c22b8c78a86bf0f9d35ae6b591b0a01b35ac8064dbd9b7a36b26bbcd7713ad403e7f589d8a36346c480752b3a3622e3a6d1ce43166a2d2a6d5cdab21b6368c56452b19b562b128d9cdab1585390e72191b29b332d3c6cc50e588721f443b490e4a55f035c05b513184ee0b9c898504f8fa6123c827518ba3161f32956c4e909d645e43e4519982824662955c377226142b632e90aca46b103473d8ebca0f704dc83d504584ea4112780c49b1e01358e6158d62a50b012c942523b871648ea86ec6ad1d661ac486e4eb597462e9475a9234a327464c3e5511f8e1e447a83ad0750f9d36d67f48db4a553023c06652a78cde19b469f52a58f423cf2951c387071234f2950c5af1e753a2e3ea8e8b1e714a7e5a68d98a53b13f473b529b809e3dda94cc031016d4a5e6b88f42a52b105c1e783baa5271f2c3129084a27316a489c52918aa23d7a918c3b5077648c473d8f52a51f0e041c18d3ca51b0d7c19e528b819a1fe40675043a0864032944c7cd0c4a19bc93b52878cbe1f3a942c13922754a0e93292690fbd4a066d491b51cbe44144da526fa4de1f4a93fc0cd0ff6034293ecc6118ca072a774c0811dd149ee59c9279a3662d247215277a4e23cca736c9c91cda272a93ac9c90336272a637cc6d18e6072a634cc6918de072a88ec595223949ce313860ea4e316d42d98d3ea1c330fc61e8c371d0a4382937cb31063a2cca936cc3f187a433a74ec7cd1d3a49ae79a885d1f2d34265948d091b3149a65708eb915c5499e6878ddca4cb2b8c57082cd05b2498e3e88f070f9d4986570883115c53ae675c82d10fa140b681690b2a4bf1f3492ec6251e81496e3ef8429031a378292cc4fd1f11495e1a187d2a4ab14842fc92538bbe21542ee525187aa045487e524f84fa09cc3e886590f9d493685780e501d63a32925ccad1a8149260e38c6b0399491e5018f13141628828b4c48f010e07426d8c9271b613b2e7659168a48b318c8285243806a062c0b550e19ba24382742c1ed1d094906174848308e532961e08ca5079141fe1a3907ea47f1f5424d81ad1f6148f629285bd1bcd3bde36186c71a7d3cde36385251e6d3bd677a8ef6a4770bbc1188263225948e60188f789da7123c11d8ed2a46f036406d8ee51ba1448620591209e13289c7848a031415444688890eb1a8548d61f187de9c03083c70087cca33f285c8cf8a18a46706840d287dea46304242ab87c8a45f46c45c6522d8c2e1d547a7522b810e1f4a914c11b21f9489e21783c0a44b10bc1e452238a6e14d469f52218fa608ec90a521f9a42388a90ec5290dad486e81b8f80a41f1f3429b920ea43316dc90bc7a10f1148563e98f7f0ffe3e0a907d20f0f99484e31385d898b3014471d4e6b8f9639ac3e887cb009210c47308c591c5548460238e4a9e571f242098f2a9bbf377c3e6520f8c2a3e5a8f2d1e50f953cae01d8f2aa41b03e40f68e7ca417011c0675209806e45ca903cc87078948163e7823d1d3d480e3c98788a4031f2c7ba87f91df147fe07d91fd840e071a735c0511cd541ce32d9072a3f700dc1a780b6a3f3191c1e051f78f9a16bc30a8f2ca3eb1d3c3a251f3841e071a8f8d1e10f9547be1a78fa2997732dc65d87dea3db1f346cf85b71e6547ae01b8d40a3d340dc7d151e1a3c21f328f3c0d70171479602291e3842a35826efc6251bbd47863129034a3bf)) (q (ReplayFast.packedGroup 6 0x4dc69e51b7a36e35529b3c26506924d9c41b934ea74704e49d153e3a7c62e8aa27c5a50c1d513631285a51e65512e5108fd0a8930ba4a1d4dbd963a2c926c6c2e91b193f567ea8dbca1db120487654479cbe36e26c0c4370fa219546c0867122953d8e7b087f31ec536ce6d993b0a5834b049d854459e8221447cb53b595da4ed274dce9b1e81510e6cf8f40a76f48bc9db5439a15e50e2a20c0db28814a9e29a92a6a8830dd49408deaa87f3c4c510543d8f9626dc8828ed4a8770d0c19c5157a2ae3a32a07d0031652503aa1cd281286950de4a580e11291456638c9158a86b0eec40483b4a86748cc6a05431883611ec1a582111f3550be2d28fefa58a3fbaa16c4f71f2550ae69f8ceb1ced50a66a88d78a0b304dc82c5427842a0322a12cc5b0161508e33394089e07189c7815421a5662e6aa0fc0fd1a7936567388d949d7f4a3c75f4e4395c22b8c9878e42a3af268c3e487cb136e4414a015261a76a49848eb541595aa50129d0d4090e7a39ec9d053ad8f92081c0838f61275a505493e541da73a3974510541b88be112c0e3541981d24932a0bc1f91ee15056926834121ed504e6b88f1ea8230f5491b90f6a81f2cf4821929f245e456aa06ca391b7d4d660839358a51319b437e9288a817274c9d854098e7a21ac39c5407a1e644429d0c37527413c3678689caa797493c9e5540595d64ed2a01cfdd1cbd50060d781b11a794ffe6ba803b1ea14ff65888b24a7c74f8c5d250b9a0122cf4821929f21714fee72f89f8a62b4c5439e53f99cbe36ea8d8cae115c646c435d87e0a7ef4e745108e5f231a474271ccd971e3b3c7471c53f595822b529f9caeb276a2c428b2d16527694fc687f8d5322214e764fc939ca7df36f44fc8a35273b280c9238a0b27394fb651a8dbca7d730f462092b723a228849f4ce5f13f2282a9f3c0771ef54f9674281d09eb33b6c8b14f5b8f9e3d6c3fb8f58a173404491790b921614f8e1f583ed1a814f863e586251b1543de8b9803521ee466a822c04b208936069628d3f09f236029efc213019541660d990589c4b389427953dd98ea0eca6f7c0311bdd4f6e9b78f32a7b3375c19853d7a58a4f563158f0510b23cd2812d0251daa409c9e9cf1515694f461a58f9aa79f4a0c9e6d023204d3d3e30f8f4ea7971f3c1a48f78a6871f541749342a7931f342db925ea78f1f342d78f96a78b03fc7c351f58caa47d29e1c5bb278315747af53bfa6de3e5a7f0c9b50f9646e47f052b9a02248bc95c53bd9dc2458a9ddcc711a814ee63a586550e893f8672f915326e5459656687d115822b548b252b997362e245d48b972572458a8d4c0fb235143fe50b93751431425e3ea82e9212d35f66a78d42a1b704547b853a7805a4e9a859d025204d390e3568d429f531f5423a84951f513f967f28e38a50311d423d87de9e331914711537ba6f64acc78c5373a6e624549405379a6f24dcc48a8e429fd74de448a93731fd642cc86d8d7d21fe3f845a3515ba6f6456a7ebc91526e63f5a8bdd373122a45ea9dbd37b1e3142c69bd90b0a04f4de48134edda6e624547f58edc9fab24549b98fd4a0034de48004e47a6f2391a7e6c9151f993f6e9bc891526e63fac7ed5025922a4dcc8124fd9922a4dcc7ec4fd3922a4dcc7e94fdfa6f24dcc48a8feb1fbd46e648a91b8a36f24549b991b6a36b24549b991b49b5324546d44da7922a369a72fd3731cbd3f3e9b989151f9d3fb69b98fec9b3b4dcc6ce89ed1401356e9bd8d5a9c734dec71c53b5a6f22c029d9d37313d54ec69b989e8a75f4de458153ad840206247b04e418e961c6432a8e40a75737746e753a99ce2373a9d3c0411eed4e963ea8fa9103e3ce2855c5e721554e8e0199324a743041c24083b29e171c448974ed5a6e64de448a8ed5204e4df47855163a6f63f9c8b1539f9cba280a9ceca2313de36ea9cdc74d0e754e6604387d2a72f43942178738a72b4dcc48a91b91cbe44cc8da539383ea1f7a7e8cfd11b794e462df872525d14e3e73d873aa5431f543c992a0a62f03fc98b538d8e961c6439d538b996232346a053898c4e1694838538798e2315c9255385874e0eac7d15383821e03dc7c353818f9e10747b9537f820e4c5a9becacb24c22b329bdcbef0f4a2fc29bccaf70fa60bb457c4f0994223c229bbcd730f4a43f262ccc590fa14dd60fe81f91a81416607e9058a6e7277c9b789e0a6e31f5423f82e91e714dbe2dc87cca6db1f5425b82e91c794dae1dd880d076d4da662a8d40a6cf0d249a65365a45e2e6a9b1c6630cd234fa91cc34f24714d761a7935ca10f04fc8435021a04235529b0c23d08fe0eea9afc23d1eb54d7601b8298a6b708f41d85359890207329abc083069e466a8b8c10722e14d561bd848121d145c61039170a6a70ce44178336a6a304040b5534f86be0cd29a6c35f06714d2e48a8937228a36a29a4c6db10ce1b629a3cd3f1dee3e8292bc6cf0d8a495c19c4fc581fe3f126d8c9151b614d168d98ad8a68711fc1bd8e3d103e3ea2874c40f21d14d061a38336a67f19743308d3ea67b16ac2d68d3ea67704140e453398282050c6eb53379a8208ec6f5533581ae40ca999cc5720653ace5708eb315c54cc66de8a211469437657090dd15c54cbe74691ca9e7f3cfc7a14ee786ea3b9a996c0fd076531b67d18c6d1efd390e7f58e4321fe) (ReplayFast.packedGroup 6 0x5442aacc5f12071555e55a949caaab0b3c7b755098b4a3cca88acc2b1b8a01fc7bd51d19392272c8e887c91e4a1f2c88a9508aaa707540e980c8aaa314a429f80c8a6d331ec6419200a39f1f3c1a191cea39b16dc7a14f6b9ed647349b4554f8b6e510a8a6d14d0f914bd697a87e0a29f1f24103914ea21b106c886554d85d24ba2aa5ce8d215e011410980df019555260438207258d3f463319222a73f249c49b9145236d458e5ca8b8b172e2eac8b14f59972a3d627ead36f24bd36066d88fe9137e502c7ee8e5f1b0227bc7e98fd5273e3f42755cc37187230ec7555547a6de3ccaaa2d1171dc1432e86586b51b05550e1218f5caa83126c6f8553f9d1a54f612183caaa7704141ea83b4aa7335c48fa54dd8d765372a9bd4bf18d14f4620584b1041a4f428fec10723f954d608281c4aa6712dc85b553181fe39f2a97c0ff1a7954b61f283e923914c1698283b2a7cf4f9c69e4c81991632040c2552b862a0c3a87dc20f28854f9ea0093e69b0f361c87d8de0a8870144a2180caaa5339846508f48aa4f090c1e654f59b3e53d2a27c627289d4e262999388aa4b081c6d65523835a280aa90ce472005547e9b78f96aa3b0864798551b84860aec15c55199d0a0b2c9805517a20e4c446a155158c2a15547aa5099a1321f3a794c2151e51443e6d8910eaa0b083ca825455a8025152a89cd4f1d1931a67428c691a813f160d48fc4aa2334f47518fc4a54b1f542db92a4aa1f0474912550d83be075c73e550ba98234f40278de8aa13064c6a0550780923982a82d2d723e5540e3ef93010406072aa80cc87038953fe0898dd0a9fb510c06454fba3820f1aa7cc2151bd1458e8b18ee1222f2e547149116a983050ca6054f79902322c9004f8f9f1e1f3aa7acd730afe3582a79c61523e553c630a8f40a9df0a2c1469172a9db07ec0fb8d40a9d70f9c7b754e9998233147b8507b835e41eaa73d10f29cb44cca0554e380a23ae416693dea9c318847a04d5781b6355aa6fc113078d537635f87e0a9b7044c9125487a4d2521aa6cc1130309535e2ed885d0bb953560d88fc2a16f09e485b54d386ba0cd2634c08118d1534610780b0a99f185499e8f96a99b104c6bf510f9b6a502c88793b0a99731f4a2954c9828206bc08c93c4a5fb035497e54c7993e329c7ae54c582260f5487e54bf83da52faa61cc951a7953060a08d3ca97f041473e5065809e4192a5ec5af0c2a52ea954c0d5255152ee7cb88511e813fee56587d11ffe3fec5708ae3261e2b6435691b3222252e65108dbea96f41f439c54b58e4a51729ebd1b327ad38967128d94a9671d2c32a8742a96300ec1a480b2a95f47243ef821301a552b629385dea95731bc6a054a9924e4d2aa53caef275d456632a9158a94b408478991b6a94346dc7ec94a0a9473c1c55b54a19e26408298ad3150e71527e37d8f32a93b1f445658f0727993c36875918d1e19526e312820f1e8152661a48332a92f0d041ac8336a92b35e46a792f2a927051405c541d93de280c9d890a3283952463e88acd1e2a5052a47c7090f4618cc7a2512d84ee44b28a6c207229952368888d4d21fd370630b8f40a7a3122c9e84d5b9ab637027d3c65f0e79427e3e887cb213e13dc7d3548b8dba217c36d54898a524a2aa3cc6250b4a51e2a43cecf204149060d69240a90b3c4c7e84e5b8a66396aa41cb391b3152069588ad8a8ff2cec6cc5429a8524bca7ddc1b51f754c861089320a8f3156c2f39478a8fb1f446ee90c109ee373aa3dc84f0bc5369629a8ea6a35304f48d44fa799f23e9a6dbcdb71b4951e62f1884f1a19491e92393ec9c63425c41e8e30a8ef20f479c547584ca4a32a39c1471ca5337e66f87caa8e3369c7ee53d795b2501e57793b29aa72c7481453f785d20d0c1994e3185d238c2a0ed41d27ee288472f8d53280d36b601d834901613d7e38e85b30a9615647af519fa80a4ed49879023233e40826c0c9ef13ee36e4a0e4f0b8fa219548728f1f0e461c946b88f0b1b0236b2785c7d10f9618ac78584fd0c8a39dc68393d6a8df27240d189caa8db3b7ca0293b51e0e2b34811523f86ea120491f4eb19fde14ec758546b9aa237428dbc9ef1fa640849cf91b6a11b1e8c8465001890648faa20c0d501b2035ca205393840a42ba7d8c49508f23ec2767ca1714323b3c9c94f0d9e1a272289fc7a1227d36ae91d8dcb1a793d669598b9b1c522ea480b8f58a25b0bcc896530399b216ec9814ff59fea36aa6c2cd851b553fde7fa8ff69b5f36147fb4d5b9ab636ba6dbcd5b1b6d4ebe9d79000a8d34ebc58b53b3a75e2c526bbcd772765403e80793b29b7f28ec6df53b193aa4ec29d6c3d1275948c6a1a92309fdf3fbc3e6542fa85e1f329ebd3d70f99519e9b78f969e073c0c3e653cb8caa4f2a9ead3d50f994e469c887d4a47348e43e74f0b9e161f42769cc3f18763b4a6d0ccd719b23682a32c3730276103c89a5463a49e0a1282cc38320b150c62579430a5db39ec9765127a24e1f32898c3772261420e32b9082a33346643e54d91a38236429c5cc732715518601a80d7031601147b3545f85d24d029efd1c927be1f7aa2ed33f0e79484606b9210a8b701ec7dd5459a1c60cc2a2bc2e9068e4292909c527242551562408f38a8a737440655451841e3e5a9d1c27127453a6603f8e98a7cf022c9f34d558272)))) (q (q (q (ReplayFast.packedGroup 6 0x42c0e255ed8fa209e4af65513aa260f1a663cbb12bee103c67686d523821b143e986cd10d21b3c1a3919d26a6331c5d883fd07fe0d843e9910d068e2ec4207810728223822663c333096a12c41fd83f720b6331c9738bb1081e331c8e087d320b60d1c9c587cd0b6e47c407e83a1073e579c9d38d3ca3e3468c92191f0a7174e2c3e98e8d18e2020c3e9834723354e2e71780831d194b9e704810b01fa4b9c627807d1a7a351489b8e111ae255dc3e552e78fa62ec42078e09020603f43e685b7068e4b9c9c587cd0fa60d1c5d8840f19520eec18095e9079635cc0f291610c4a57d29c5cd41010631c48cd52e78fa638bc03e80831a7a35046a292211ae24b9a663c7d3020e021c2478e0922fe07146638cb3271600d4919816aa49b4934a0c80e31d194afe81990311d1957de67686c50d9a21a436786cb0fa60d1c3e48bb10f9a16dc6e3919d26a657dc95f93030f9610bc1af87d10caa53bc6ba8087259e37848b952bf8f9a1f242db8cd10e9e0d7c3e886552a724afc87287d3068e021c96795f11bc24652afbc7d3068e2ec43e687c90b6e4d4c8ce8dc71a7e4cfc274835f0fa253bc1b995f724be083c04380b5259e123c98d8dd0abef1f4c1a38bb10f9a16dc9a9835f0fa2371c8ce933f0f9213a4a77874f2be146566ba9172abe32ec43e5842f06c20d643e98347010e4b3c9e88de1016a083c10195f11ea553be3e4874f0fa61c648338e4121ca19fc04395bf259e3e8c6f091af29de3d32af6c4311f5d57c608595f298c70d7c0288c6299db33b436686cb0d8a1f4c43486cf010e1f342db8bb10fa60d1c9a98fc92be249ac1af95ed1e8257d43e487d30b6e46745d8834726a61f2c217919502164b9c7d1823b047a37843e780b70e9e57da8cac7c90fa616dc6e3919d17620d1c9a9835906c20d7c3e886210c523f243e5842f259e56fc6f08f81016a02dc10682031aea57ccaeb91951ea6343c2a78d3f1d2a33ac3e88bb11f3a3e2c3ad8cf91cd21b6429090bd1d76346495d8f46abdb2ec439a87372bda35c2afbcd751ea557d63e685b717621f4c1a39353233a371c3e5842f23364b3c6f055f386e642bc7044f9b89623e6aaf8c20f0fa61f342db919d1b8e2ec41a393530f9610bc04380b5259e378606a80bf0186030405e8de0a59f1f4c5d88ed30e3256fc9678f80a33b2ec4200919d217d57be3e9834700fa579c8cd8f8118e2465a6e3cbb107ea0fcc85f53c18f9204ec1b9840f1c123d8c1e9958499db1f342db86cd0d961b143e988690d9e2ec43128f331e820d1c9a98fc919da1b3c3628bb10fa609e4aec4ced8fa21d9467687d10eca083c2db87d3068e2ec439293c10216371c39287d30b6e2ec4927865525c21f3c7a3849323dd371e3a28e7b0ada1f2499a8dc70f9e39041b992e71cf257ac8d24ced9a7e33b4af6cceb1f3957ae06a90309b8f2ec46e384011e554eae3e88765275557a696892d3078d579e3e9834700fa3e8a869c55921a5579604281c89f2b08bc7ca4e138fa6121c18c8e12abc708d41da55e18fa6120c1748fa2abbf31cc63381e898973be46258d609e6b3cd442c8f32a29b1f241038107229a204c7b255dda9ea576e4098f6cabb30d1c9a655cdab9a1f52aebc74d0e961f2401d87cea3df1f4c11e808723dd575606e8540aba7464469e55d18e324e6aa73d4e72581573e3ea86c52b9b4a944369182ab9740ec3ea4fbb80fa3eeaae4d1c10d0e3d229afc7cf081a4d7aae3c24325d5571659590092086404480c8d5b1fca3b6cae1cba9173648bc94f95c19b7a2cfaadfc49309063d1aadec74b0e7556eea058f252581500e4da87cb0f9226847929402ab7302d49698dd09f6f034406585291f921e8436286d6ab27564c0e28c8918fe464a6f0cc7d1bc23edc6a055b78dce1bb43f05229893648a2adacb9525662e6c8b155b386261f7aa9ecdd1246e54f2ad8cb091fd554fea9f8d40ab5f350411c8deaab5b1f342d79034ab5700dc06b80b2ab533f3c9f652bf9ae21d3c95f4e558e0e3952ad3d39f204256968c691d0ab2b080c0fa81ca9a2335a46b78d112b2a4dd2a6dcd411d1a536aad1c20f0169568690e80d09c171c1c705559f967649e2acecd75016d566e9c39298ab3308dc6a08dd123f5480e2d79202ab2f085497e55959a9a39a28f3c02d23cd564e63d8c83232556461a780310161563e10781caab1b1f2c6a0905118fe4802980c2c526014af610392bcab171f2c8288d4102264802ac4ce711f39561e86a8ddcab0b061c8288dd12b07020c8cd5581881e4cb2abfc07d23353a7e6368e9eaafb081c01a80b0aaf708040e65579840e3a1463481011cf93a4e0838e92aa8355043ea4f298f9610c40288f289b07083c30a92c70f9138de3e7874b1c6d44361a9910ca197432c3598d82aaef169c9e054e79fd21f2c4db89bf29cd3e0e4fb8a1121e131ae6398c6b1f0555d62cb81930f9555ce107936f1f2d55c611e830ea1b7350474290daaadf37448cd556da49e09949c687cea87f044c9008c8b078d3f3e6d88fe9137e502c4fc8fcf287e3602ab5c347251955a63e58ef9194a4142ab3c74d0e753ce63ea848106ea3ce2868c62721a155968d49040a90b3f4ca4254278122509a7b1cf630f91558e03d91fcaac334f48209324aabf08ec828555d926e45148dc555b86e63a3487455119e46) (ReplayFast.packedGroup 6 0xf228cfd405233e2b8aa7cc7cb0286012ca7c5429962250a4a02531d8faa0f243d2931c9ed71f2461b8c3b006a3dac81956239cf25804b10cc3f2b054436258910cac3f03fc61a94010902492293bc62524ed58761ba90af0771586e1749048ac330d1c6cd51d5a3aa1f4a735ce6b0fa1585e3e6862729e158560d68e7ca9e31694a784d7da20e35f48e852738b6e49ca98ac6670eca4c52b09c3612391382e70587d0a68f34fc3229346a0cf3a9c83356118aba1894855947aac1f03f41bc83b6ac0f1c64b03535781aa4d5ab06cf2f1a9a42d2b05ce11243138fe3d287a11c7d58263b293b8ac0f1e4c79d53b99d4e4ee2b02c3472b05580e03c808b1ef5580673c91eeabff124c23f92a4abfb1e944348e4eabf735c43ea55f98f4a41ba7b3c2832509381e0c5804501ae00d47038f66a5770d6419f93529a33124c2258f46a1bf1f4435390de9e4f1f2c09c821500963c9a75dc23b1ad23e1285ec7d508fe0dd4aa04cf9811202c2858c49b06ea49427a5cf4b1a81570e5888b2b2012410c80895c3216153be9b794eea33f50148cf86ad15c1343e2908e1f0dc557c693c8d539aa62ceaa77c4631e85506625b8279233948ce6cf8f34a74f08d4a884eada6de16bc88c54778faa51dc75651f186ea47be6a08e8d23dd4e2e6b9811d0bb1395e3128e56a9bf35c4873519d85d255aa648c21500a20612660c40f1cf1560e6e895831a8145b63e5842f22d9473e3e7826f239d44661039118aab31f2408181871ec544de89b8d3c9f9f04ec89a4fe19b623f82af2c48f2bc945ee8bd93730f91360698d88252a753c2e78587cc9aef35dc4e4900f2376268c4d08817139556ce3e887cf0d520b826c9cd751b254afe1ea92be9cdf46bc7c28e6f2b6554263139508a90b52146c0550baa161f2aa4dd49b0f9946fe0d691bea2570e1489551b5a36a3f3aab0d4c12ac150fea1f87caab5346d4ad4526ba4d61f3284cd0990f915156a2a87d4a27f1b1489f50858e0e421269acd352ab153e6a7c87caa22b06c488a556d84f255b2a5ed4bd0f9953261c694c8a6430d4c9904e319c621f526e0cdc10f995136a2687cc9f633ec43ea5001a0021f527d5d0e50ed538fe3ea8e3f1f553cee3ea8f4710d23cea79acf350f993eee1788fbaab93493cae4510d84224432a3dd47b0bc155466cf95509f8b0dfc7e24cbda4d61f32830c27b20c152eea5d87cca8b706aca2d52c984fe4b2291fd23f0fa944b61c5912ca16b42d459855bbab76539a92cd2590fa14fde25b826f27ed56d661d8c3723a14d6e6208c3d23a13bbe2498eef0fa620ec9ad4d7b9af60a1a64ecc99193a0f0275ac74b1d794ede5c293b69c2735d40584eb99d723dba7b0c20f189d468e1dc91a31ec14be697c87cca3f71d3c39e4c818e3256f2950c7192541414e82987c89adb10346b652879b322cec5849028abef57dc3e951cda39a1f52a67d4cf0f99500e6a88f2ea2c7458c3e94fe19fc2500aa66c7d3047a3992767cecf249e53349434ecf8cce1f42813c7d52802425a8b1c483035a405e3e980871f463e046428ca918d13b1e3b291f49d27123c11a8e92a59f46bca1a53bd974e2f6c9de5393879620441e352bf87a6374495f821127253b2e82092e0a73b18b488f530fa49a4afa913c2792bb142561bd9094aa2708d46e44de99ce237a2842cfc926a547be11d9434a6ff4eec05a52d7820e123c96b937ea25712dc24d9240a16b2ccc93790b4a347468c89555f58fa608f48274dc7817e02ea663c0831d1a4daa676c6c50fa61b3443486cf0d962ec467691c10da6331c3e7834304de371c3e595f5096e0fec1fb87cd0b6e18947a08f33041e3a84aec87d10eca47bc39b8d710e4a33aca1590851ae6544a8f7c5b70f9e1b3c7a3849323dd57d63628bb1198e1f3c13787d306861b3c1994dc7998e2adc51687cd1b8e189c49b8da71fd2403c6ce862529ce27f47f98daf19da47045d886c50f9e09bc36787d306860ccc200842f07f650fc25b8bdb2bda190c1f984b1096a26dc5ca85b72bea1b445998b1d0daa2d14584886924ae0d641af8acb244e35cc08e85dd1406283c878940d23662b647fc8e472006249c8a29395261e4e749f68abf1d962b549d98b29167a4a7c6b592cf0bce42ac7639311280a2c445928b3924f24acc5cd901722c640b4814902720463b3ca5052cf924e24dc8a29395176210bc5ca8b090fa627bcaa48087259e36ec4d08c812b4e47ec05a90231a82080c9da8e131d6a2c4494195b4a44f1f341ac86251762100421783fb096212d43e983431df2358491383c7197a02fc66087df19224672767d549134156d68088b25204e2ce48149279205a56d2987c7c9220a268c6d38fe9201e27f45018a0f21e250348d98d9d1fe636bc56c8ff91c8e400c5ca9395273a4fb455f8ecb15aa4ecc5948b3d253e35aca509023276a2c445928b3924f24acc5cd901722c640b4814902724d24c3c76790ab13de3b528cec0870169371e5d8842f0f9a16dcafa86c5198e1f3c13787d3068633b48e088690d9e3d041078dc7233a42fc92b83fb010e02d49678c819ba202fc64094deabeb2ec43e98cc70f9e367cafa826f06863d0410792570182021c05a55f58b6e1f32afbc2311f45331e66382072bed331e36295f7198e21a43678bb10fa60d1c9a9835f0fa2390404395f4a5cf)) (q (ReplayFast.packedGroup 6 0xd147cd4cd984de12dc202529d8276310461e8c39085e562a731c7a11c323d0a9aec7c90eae13a47a94dc3847a10341b993051bd6370c9ae5677a1ca10bca044d61abb63582b37cacd0fa23fe47ff93d3236556f692782652b7a1f3ab0ac1012c2957de1a795f69faf0b1c98050f3810e524e06b8035017550768d78f50a95b1e84a564e619f5e3284730546f869209949a74e5f8e323af2850c7d106be4282983c0d5260d38ee3e895ed04f20d7c0288ca11c753c463e7803b08260d241378f109cef1f2c4da8f252cd14e867c1940cacd7185401787c8a88b1e942288f429d63021c05d4fe19fc236ea9b9d24f1cf60fd439d5403a80642d2b1cd6391661475e12183d3272541ee1c6907aa82f061c08094169ffb0d1c1994ff99ff23ff49be8ad8a7df438c8ce5523944a548c5074dad86be4f627dfc1d903ba03227a4c05108623d22942d2850f923efc09f8dac9f7f45147df87d1250a268c3e489271b624b049f787cd23ae4dcc3b28625126e36b409c8eb09fbb36c47ee4dad924e36c496087cd27de475c3128dad0f924dbc8a289a326e624dca008d4b288a3ccc80f852f0a7206b42e293129b5b1f246d892c127de475c51693ed1f7e1f444f781ad040e27dc5018a0b1442285c0dc91ab1b5a59ac3e7865522013ac6758866527414fae17496609f7f4a147df8a2d27da0dd46d892c127de4fac17487d2a7d71f244d18927228a45ec49b87cd1b62475c0d68625036231e4871835f26de4d34198834b0682113c2598f330a764fac8728437105239dc4da91cb1fba397ca3790aea7d736c48eb8c790f924fac09c81731a7a09141e053eb9b62475c4d18db525821f241038a03136a3f7472f93eb283a2724a9e81bf29253efe4d191451b624b049f78fbf23ad4a166d892c127de4a148798937228a3f5a879d2c10f9a4fbc8eb89a3250a26d47ee8e5f0f9243ccada966b2cde0dd49b7967726de3c0ab3bd677249e398c927936f04f609c494e87ce9cc7500413b826b253a1f3ab3bc7cd2cee18949b78e6328023ccc758853b0a5e14f466c91410fa23bb43329038a53b1f44ada87110c4a1f4494e84fd24b244bc9498ec32382353c28f8dd3265d4e869b78f331d621ce429e8d17225d40e668b8f9c9cc718946a58eb1a6de3ac47995677acee12dc96f87d29a6b1a943518d351cc640e2942d2c127de475c3e69285249e1f24312966f26de3d04107908927421cf464b81071cf650046229052a50b268c96093ef0f92441472f892726964dbc781966f25821f349f791d7035a268c3e491051cbe249c9a59285280259e4b3a87cf26de38141ba966f25821f349f791d7035a268c3e491051cbe249c9a59285280259e4b3a87cf0fa2195417984fd0c4a4dbc1a592cb05e6352c3e6936f063e149c31291a70aba484c6f3967aa5970cc422784b709663ccc39e853d1cf64b2c9d68e729c0b381410794449c0b1f4432a928528020bcc27e8d4b0f9a4dbc19c8fc90186381486f80b3234e190c01a96112cd559ee3d28d04aceb18943e4967526de3c0ab3ac2f3069259d419c820f018652c2b3cd2c10f92268c9f791051cbe249c9a5936f2cf23c0c9b3567986ea59bc3e49285280259e43e7967b25824fbc3e691d70f92268c8828e5f124e4d2c312936f0a663ccab3dc2f306be19541989533089212bc259873d1cf64eb487a5679848a10dc7d7567785020a0ca0053d9a1c641849ec5673ace61f42b3ad36f1e8159ce32a947cacdb1f4432a90c0ace301441af80c8acdf1f34b378db327de36c48eb566facde59c4a008765192e44b43e856718eca59bc9b796711b624b04b3693eeace31f441af90e52802091485089b52ce2268c8dd89bf28020bcc6a5862506ea1f249b78331089e3ccc7a085271b6228b480f83c10a5e3f749f681db26261714a0e5671926e369c96093ef228a3f5ab36c9a30f92249c8a293731e0624dab37d66f009601343e587650fa159be3e4802f1eee59bc3b2966cacdf09ec3e8566d9b664fbc6d891d69c6b0ba471a51e38f9604748f1566b93de06b44fb8a2d1406282c9f693f1144149160b79244acd326fca054fbfa6de3efc49b892722f5599e8c3966586920ccab31ca2d28194fbe0d68a2d27dd3f4629a85371fa24d1ab30d0e32bb14e9e3e993a7209d597e03e8f7a994f4e1c6e88ca71f09597661f8c41187611fc8f8565ba46e4a2aaead5d5016935766ae8e0c9adb35b43e74f998f9a189c7cc56598eca199c39e5657a47634f286ecb110dde4372b2ac7070c8a1b5ab29c765284559465078a24aacf3a9cab3564f8cbe56f2b26c7d115963c1ca0a529d8eca4a72b25c6210c1d35f69888d7ca1bb4374a0256498b6e3d1ab23c49327323e8ab22c74d0e81590e3d286d6a1431f4412290a09e973d2c3e54f8da1aa350a679ccf31f19590631385271a1558fe3e581191e9710dc6b05079822e41e2a83c7d11b8610dca838f4a9ef339ecaeb8f78abef1f4c04384832bed58f699f8c80ac7739c487285871ac1581eb0387d4ac7356dc59956378f1a1e6479e529da53a1f2ab1ac615010e4c5ab19c40d2269424e3928d711c22424ab18c49308fe3ceab17c7cf069e00ec826562d8b6e484a7d6c7a50f423eb2b15d29f24f23d666b58f58a46f48dc1ed83e1239158a635482d50f9d589e32f938cac4b15547a95033822a) (ReplayFast.packedGroup 6 0x3a7a76fcac11dbd33ce67987d0ade70f0c41e83c6ade304646e295cea4c7125423c9022aa033234a804f4f8eae1e5c3818f4ea9d70674a75551b886e01441af951a9d67177c92995dd0bb9526613794989e2b28b4a06506b8f9204ec209906a9c87104c66c52f3a5e6390c3e78f150fa135e66bc8eb324c5444e3e58ed10316367c8899200addf112c2268330addb36c473b89a2a0eb0d2483a5239847a09c491c4eeb9a7a420407f8eeaa67707b499d546d9dbe51b49d98b112dd55a864da96a0add72e54ae256e99afa4fe2b73d40727665b969be8ad49acb35944168f5ca4230d7c9084c4798a2311c7b656e3840e439c3e456e1a1ca1d943e58215023a01146b054f58bbe53d4a6b56df9ae241dab6ec3471d0142863e88c351866438c85056db86e64daab6cc68b0d0a3e42b46d24f04ca5a326abd36f1b3e3cca658ccb11aad36c66d8940b27624b8c7ee56d79cea56ba6b0cd610f955b561388dd7237d45068a09050ada716948f04cf38e0e33cab68c7d3047a11fcaf35075806e41d2b0cc0872c3139ae1af87d10f96318c73556cfa88e4cc49f696cd9cba5ae2b65c347209d5b26a0591331b4d5b1e9fc91331b755b168288d4103263e92b61c48f25b545461c3824522a15b062169392ad771f243ab96baaa333714b5f5515aa2a1f22980d301059e3a12b37d40d2cdd4c0698095189aaf3b946578d56ad7f126c0d6932ead7b3f749fc56bb89d25892a3ec7d10e0e51f2b5cca0327f15ade31285d8a72b0d049ef52c1877220941da4d85941652e298ec11d1e024c726d3cda728164ec49719470ad435aac4df93b11cee268ca384e059b6a4fec4d18f251c0a26829d0cfed27415ace6dc8d331fe65a8cb594fcdad563f329d9caf1276551a65789468a75f2bc49d74ff995de51a2958d2b11ff152169588adaa36746cc7fc5347a3662b6a6dfca231b7d4fb651193ec9aef35dc4fd4d3b9aee27f26cecd771b39403e80789fa9a67403c4fe4db9a01e36728bdd17b1b7136ee8bd8dba9b6b45ec4fc4db19b6236d27f4cdb11fd1369e6d38db4a11f20bc8474dc384ce370a69bcd371a6634ec3e78e0d0ca63e3a731ce630fa949160b89244ac670dccb194ebb9d761f4aa78d4f10f994d8e9b19346a36b46d4a4256838cbe5a0a977c40f25dd3e1e0a08f869937326c64a83bf077556f613c95bc9d87099476156558d8659527bcc74b1ef158d61079634ac8b1c64b22522d8f2e48b28eac6c523a946fe1ba91bea5434a843ea4fbd826e3ef2b4bd24f2d2d4f1e9e387cc9e7f3cfc3ea529da53a1f2a83cc1a920f153be83e94eeac3f30b4b0f50f1924e56ec2d290f10c2a52ea878d05521e156ee5168db11fd2403c49b969f228a56ecb508d850b4a5034960939522f647844d150f18f9616948f087c92a921f4aa73d0e5216254fa8bbc65322ed58963e486152c494e564db87cb126e45149ca569b945a26dc6bb8a032d3636c46c294e721e149ce95a9272a7433fcc9d056b58caa41dab59d40d1b094e869d08d84ad631d3cb5750f1a1e25032b57c65f0e755ab6828816aad57369c7f456a98fa63734afa52c193fa27e478456a78e323bf2b52ca2d1b5e5a946ce96a11fe627ec4f796a70f9a189c6d894f125815a9e49b8da72582449ca7356a5a01e36c47f456a394063c4cb2856a19b3a27f47f950f193fa283c878569f926e45147e6569d9aee27bc6ce89fb1fe55a6e5018d9d1fe23fcc78989ef13f55a663e982e92be94ede1b991d6a94b083ca5d5537835a54da7dec1191f793f4e7e994a4aaaf555c3e7519f95962b543e8919f24c22ad2684cb85200a410c68493b6ad2f43941fc873cad2b14a43d2948aa78f18549e354738f96560cac28215266a0114a394e9985d63a627d2cfa50f915a4e13c934ea84f0d7ca13511598624452847d08f224957763e58d9f1ae65772a24c26528915a4665583b89a0306b4a5f4f499e921f42679ccf31a015a3e043848323fd3a7e3e787d3047a0ba474f55a181963f24ad051ff835e47fab46d0e70f9d5a2e3e7823d24715a2619c845d06695a1e22d8461066537661378dd8a84f0144a135685a56e5832ab1cc3318565004ab15683a49e1954aec87d0aaab10a4aaa555f8f9203f409b932d2abe3d8ab40c5c30bc159fe2578345066d59f607e8f62ac23323473e50df838a07e42f051e99e9a3c6c8d791e8a3474eb48d14e4d808a39329d6ccab0765576e6a08dd10082392a8f1c7cb086e04748f1821500a2576a7c3c0f9021a0e4c7c354d384f212d4a69567b9aea00ec7a952999ba2020c94c52138a4e1c2c36b52cb868232a46ab4f9d820a3a148b44d53961240ac6a9564b8b4a1844b254cf399e63e72a3ec7d10ca651f2702d1050f954986a489261280931366268c571c9559d63e5927d02764802b3cc6cf0fa9414e3ea848106ea06b4aa04c458e463af2997c483204712dc1c28472a76b50149da937d20453b0e1a4928c9e630d942198f30abef57dc3e95293a04244beada931127e157d63e9834f2be949663e995f72801478e3e58051086e478a81cc02d1a7949de93b845f08ca493c1af83309ddb18c42ae8d66a4ef117c2329276a5d7091497552778cbe1f3c1a4947499ab1f5436695cc99af335c6678cd50f9a488c93b4f7ba43a3dea732c7d300fe39928a0c315062249f27cdc48d0412))) (q (q (ReplayFast.packedGroup 6 0x397c9b7939b2e821cf483e85250d1a3e5c67f86d70f4a34126c4c1bf037a36229dcc1bd2c31519ea33852f2e813bc671f87c9259a35d467396d526de4e243338e251de24ee4ba0868d0eb61d843e492cd19ce1d3430a85551eaa33d47a74ef1a6de14d479b95731de13d3e3e9913f070a3d3c333874d0c2a3d047cb8d9f0c425cbc17686f11dee57f47278fa925223d7c24c97570ba2066c0ca93492292387cadb8f7f22515cbe38390ad2e5e4a44911522d8e0648b263acd332a46598a71fce3f0fa24184b6a90a1280138fe71f96d518ea1f4c1a382e921120cca63acc750f9e1f4c71f834705d20cccba487d3068e0ba476b907f192e5bf263ac7d31c7e517c1b0834705d2525c19996d50fa60d1c1748375083a5b4495f847f047a461c63a83bcae4b10849904e3fadaa38fc9b78f029c7f38fcb6a87d10fa64dbc89f90a120c25bf271fce3f0f9e197c3a587d32daa4dbc73896772e4a33ac29a8ea72e8258249dc813b070a1a3417483470df61bd48398e33244635d46a492912bba3dd47a09585041e4b42b92d44d2daa55cc6ab8e3f0f9e197cb3b87d31ce23584089811905d20d1c99a95832e4a04ec1c28e5325a20554adc96f71f9d5c96b6a936f0fa655cc99a8d571c7e1f3c32f96771ce23584089913f17ba42d408e8a03124e3fa4b4f89372d9244144db955d27f62c246dc8d331fe62ad478995231fee598c8d98e47228a1d2c5d894231d7a1a4cb92871b200a28b4a67924713462afca509415293a2c448158b2b1b322c7481452d1868e5094ab090411f2956e68cd80db01b21f4c0c6818702aa5614adc93212e164b447394e3faa921f4a6f7c1391bdd38963e486150aaa1d3467a8e2499df5b4c4db51e1a7f636d48dc89a323c226da712d74f1c4a3d4a7bcc2311ef14e063e7803b069e08f4b17882b27013b0e1748ec2adab5b5467792cd1c7e1f3caa487d2adab38fcb6a909d0fa638fc3e7847f047a58bc7de82e91f5942763e486150e9a15548e3974f1c4b339c7128d929f5b579c8c356d58fa638fc1ba96d50f9252f49b856d58fa61f3c11e847f06ea0d3c01d962f1f7a4e0441587d110925b542d286270a4e3eb484e96411a86190c68f86d905da39a47bf53238fa6021ca92561b885e390e1c28e42a0e314a475954f58b4a14842f494f49a631f242aa861526ba1d5c32f95152e8234c429a9070ac4b5524aab5203a7f636d48dc89a3136e18549e44e3f86ea16943a58e710fa60ba423f9371068e38fc89f871924061b3436592df214a493cb4b87d10e76390420183f52c4a1f4c1ba961b09324dc41749322ac4b1f24b5d96250c2a15540438d75219a45fc05b8fa31eea31c411d8c552d89533e90794cea4fb09e4ab55323a92e0e14990932308e6125493e9674a64711dc9919675acea394c08c8e171ac63b2a721c13b1c854ce61ba933919b310bc2068cd89eeb39c46b985811ee9511ea239712aebf4ed4588575d9f765982badc9bf2d915d669b785af26e15d5e7388d730b02464abaac5af0fa95d4e6da913327f541d63e78265058241d2a0ac6830d265052ba8cd871a855d3e2bd8f54a12b09e425b9094ae9b509c69e51418fa60d0c8a04d7f84f235faba5d7292b855d2632a938cae8f2c24a035745a80a51a2ba1c74f0e7939ae3e882791cd55d063a58ea70e7534c639e8d311a495cfe17682eb1b9a57fc840932cae7b31b4b004faba98a54fa7adc1530292394ab92c6830d265c92925d0532e0551261af9448a5871f3c1a1823d2e763dfc961924b1eb550565719414a27f1e4c89f551d89320d84a8e4d259a4a3eaab9dc23d08fe31b2b9cc7d3069e01f4b905737a9025c32b14cabf2e515b9ea0691b3268a391c68496e7280e2afc5708ae3248e58a43568d7d27f533c66788cef1d4935b61bd87cf081a09bc74f51418fa608f423f8f7f18da45029afc7d30f9e08f47bf935f1ada31b49255735a7f6511ab99d29f2b6a500c59e5731862e4742b97c5d10ba61b5ab96d4072e52520455f8acb28922ad2a0acacb28295cae13c968cae535214b7355c39612570ab93c75b0e921cf26ead1991ba95c965718acb27ad5c8e1c1932c9eff1f4c11e847f1efd5c863e9823d08fe3e8aaefd5df21c1393661d8c391ba23932b8fd19f16215c766a9962aae371c3c7a2514fa0fa0fc473d8ebc9bf7107473d8dfb0f9d421e3e48d3d210e453ab8cd0e5085a1ce2b6dce8d2db540d63159035134636c29a1c4b726855c5e0e091a4a8532cf4ae0926f28515c36a03916727655c5679293fb2e293d667ac837b02861f2c621970d0fa612dc9b88347010e53447ea57159e4a28b48939710ae273974998571193de5b3ab87c7c91e4a28b44d09127273d5c360a187cb18864f243e98087068e5342b85c499092a1f7a7acc1430f961f547ac93c8ae1340a46cc53b7885a4eda7accc430fa6021c1a394d09b332cfc59c8da31b323d62b83d31b266d5c163e6853327a93b5e0438ed699431854a8255d7a9661d0c3e78e7b2bae08dc1a78f73195e32841e25703ad4627bc7c15347957e4d1ab80c47f27495bfe0f181e701915bf63ea94011c615bee1038107081e5be609d9242adef316c8205219a08251926d0c7230fa25a646d086cb24321f326d0c6cb0c8a1f4c17487cf0eee3684b65d6cb0fa55bd6388911a9d3f1f3c3e9847f0686) (ReplayFast.packedGroup 6 0x1f4c17487d12e92268c8dd8db31a665a8c5a29475217e2c743e9847f134646ec6dc8db31a663fcc174834716122ec45ee94772e764a14b318ab51fea4ac46988abf1c8e2ca4b26900916225704592929f1ad64dec93c8b3916622ccc93783171d6233746a6960d1d1a562c7da8c7f2de604e464c8d911af6518a758d403006a035c1038eb0a1732ad456589bf281634cc63a95231fea4f5c9a291b31652529c85c52cd9c7e3bf43e8571d826e046490054758fa638fcb039475096612bc174971d0f921d34a8a92cd0c2a1694b0b94f12da632f46cf8ce906be0144a2180db01b248dc67f84af086e09dc13d968d20fa3a9c6a38d3d02323db487e819b2e1533feaec8cff238d51d671f960705d20d1cb8e87c90b4a515ca3a8cff0f9d5c7671f971d0fa21f24b53923eae3b1f2430a8e3f0fa24c6477e871b2e3a4b14a27571d9c7e581c3e982e9068e2c243e486150b4a3c4c50192cd1aea26848dd8937228a369c69996a3145a497cb4d8927281a26dc6da9247256234c4723971d2d32581ab8ec7cf156a2afcb268b1116565704804971d1fb24d6c76b917304763742b8ec7d12d4e2f745d88a2d1b4a40845a295572e3933e63e78ab519f1599e3e982e92e72599a721c7d305d20d2404397209c0f04ec10a8e069c7f38fc25b960699eb51e49d54e3f8fa638fc13c83472d264674ae75047a49e194c1994e3fac0e1f4c71f945f208e33d27a2c7671e8933d667a85a50f9218547a04cf5ac0e33d431285ff1b3e390c3e98e3f28be0d1c6c1826f0f9e1f243ab85551ea635d41748347010e02dc05f80bd233253547654d8386664b7c17695cc99eb33d4721c7d31c7e581c823945ea15b32a4ac54cf58f92185465e4e3f9c7e33d4856946499eb16943e486151e821f2430a874d0aaa33d472187cf26ba1f44329922d0e0e169431486211b0614d437d8ef720ce3d7c948875b1b9637b26c1c7c90c2a16947cb50ad8fa60a0c14085a5227e5bf2af4cd732bd1372e2e985d11c3e522a721c7d32b9e10bc72187c9070a1d3430a85551ea6169489f93b8a08f0d1c174907b1d9655fc05e94d4a7734ee484b562bac9a2c428b2cb09159a45945888b2b2b824024b158d53279a36548238b1d164933fe30a920f19fd3cc624c82191e61512e4938fe9137e502c69996a31fba4fec6c28b091406282c78989371fb2512c6988acb1b3a3fc47fa8fff1c8e1f4cb6a8dcb2c4b249ca5096249def3bdc8568d3ea5cb1e6c9724f7780a2050c13f8f76ab13451449b8a2d2941383e9008e0f21ca56228eccfbb23b13de61a78fbb1a7a32747bc4dcb9622354c59595c1201258aa6f7c43700a204dc09c87cf00761f4c1a78def00fa372c6c192af02963d049ab8d9f022635828e3c7c90c2a1d342aa8cf52a2a471c2d28da5241e3e5c7a08d930a6a18a42798ea7203634943a053578f9e00ec3e9834f26ae371403e95832b323dcc6568f7cabd301f4af450479aa62ce49e68c5b99ca500a77dce8d1df5447e314911ea8770994a1d51db8faa1f248ed973b84d61f4c3e4841d047a0d0c3ea82e90f9211fc1ba93712e425cec62d91871aaa03f482383bc9b0b280c7898d84a3b70ba420e847f047a0dd48ed92c2ae3f5714560971ea3c71f54898905f2179571e21b835f2b8e4bac08e942723c649146aa8c909ff31f447838acb268a529c5ca8e29170a2f7455f964d1ff2570ab80c7d505d25c02b78c11302325bc46a096031a7957e699b95f92a7d393e8d783b4a7af2ad43e787d115963c1c9eb55fd924e5572b97d145126e5574b634f4fae725302b74d6e9204133e655f964ca643104499056e5924e36d281ad0351b65339e588964d19ce2afa735cd9f0c5238347355309a20e4c449844e7f8e3639fa7fccff92dca51a2669ccd119a650bab02cc3f187a30dcb024f3785825182a8dd51b2b154e0e1c69382a8cf1d94a0457099a622ca4b844ef1883a4d5cb004da58c2a3e5c9078da51df9394e0228e529a632b2c3e894811a61442e1cd910aacaf12ec25c5137a1c644da6f7cdef2cad5b564938db11fba4fec9238a03126e451471294a11fb2467aa07ce29170a2b2c3e88bb1256252046988e47281d49865608ad524c142cea5190b2a9c31844a70530fa61e3c02a0fc7d30f9210749d1823d04d63d8caf3941ea08f411c7464d89943217d450b501d988230fc6bc4ce599b633749794ce399c633949794d95986e30e46bc574f9b3e462a673d055156934c6a0394a32c5138fe71f96078faa16bcb034e25957e552455a54e5a9ca36c2984d30923a1397e9fd8a2d248d49663e981af1b8a496271fce3f0f92397c3e98e252712515a712ce5f1c4a1f4c6988e3f0f921d3430a855519ea4b34673974f1b2a40743b78d890fa635d47aa96d50cbe3bc4a33936f0a6a3cdc1a3957319f1519e83387c90c2a4dbc69286291e81362671f92cd2daa36243e74d31868e5a4a712ce251cbe38fc3e4938928ae1f4a712ce5f1c4a0d7ca2f87d299ff197c67f4e259c7e1f243a686150aaa33d49668ce72e9e365480e876f1c4a5b549b78ef11a6133fe7cb85352e81397e72f87d11de25b543e9908925bd36261a48d889cbf38fc3e486150fa25b549668ce71cbe33fc32a946699ff4b343e783491b11397e3e88ef12daa38fc71287c90e9a18549668ce70fa6517c7e482e90caa)) (q (ReplayFast.packedGroup 6 0x585ca7895bb1b3e3ffc72397311e02378c2ea85d7249a4704800877b0dae56847e4906cae6328b44d091bb1b6234cc3e49617126e45146da8f09281a1f4425b8dff136e2ec47148b9516122d145c292471a62394cb268b1116565704804900d20225a6455a8b1d2e6141b602292a91d19394e55f96991569599e3e987c90c2a0dd4bac94bb06ea1f4c23f82e91a3a599c1a387c90c2a5d6419b8fc925be1d3c3e886552296394c8478de31e82439c8e085d50ef61b5a729cb090fa23c1c56589a1237636e44938db11a663fcc8f187c906ea1f4cbac86152cce5b4455a9145126e52a4ba98f091fee3ffc7238347163a5d3c174833708fe34747e492df1c522e545a28b851b0a4f5c59490092086404472982830502100c1fa912320d9394e4d089271b62451449b94a92ea61f243e891e3176237fc4db8a2d2e6132761ba847f05d23c04847849b023a378c89294bb1e820f4c1ea90e7193a47046cf8dd10ef61de482f804b2b4141b61ba847f29924f9c043970720da394a891c7c90c2a1f4432a91230c4a44043b2909b2cd95cc65018e29172a2c243e98b85248e2afcb268b112b822c9494f922f17362ea476d8e511ab63c746cb9117171249e46a98b39293a2cc4599926f2e625282b68c7d325be0ba4b688289230e03fc77356678fa60dd43e486152eb252ec4d09666ae475c8c8c352cf9e5e58346ed83d5259d4f761ba87d305d24f74b325667924e24dcb3396990f9d599e3e991e306ea4514174847f28ee515c96f93dd156a28b43e982e9237636c4699924b06ea5c047898a031b723fc423f947718ea3fd456587d11e0e3ffc6da8b45248e3fe48448bb0a7bb1f4c23f823d05124f74b33551b9f9a502a975d2eb20c2546cba6553da46e10dca9e811321f943ee87d80b2a00b391c80252cda20a4fec5169246a3c7478c96685332a11478e96691e30e361c74911944d2c0e4b3489f91e320fa571ca9490a100a210dca3a90610fa6402ca3a913f2c0e478cae392cd21421c7438d922320c21694028835f086e1f4c6aa945124664cd4b388d6118ba3ad4b78500ba01637baa94c05106be10dc3e982e9048654a4a638f5d065e32bc16282c7195a3cc47399215092a11f49ef55c7a59a478c38e871b244651d489f960720fa571c43587d32bba38fcb0394750b4a594c79b87cf245a199c0289061068e592ca11945124661d6c34287612ce258fc7a585291ae636aaaeece3f2c0e51d42d296531e6e1f3c916866700a20d7c21b9061068e04dc79a94e12846514431495512bba1d6c3428daba5ca1f8438096d91e3646bc6ba912d1b913cdeb02906100763cdc09b94511b55478e8f192cd1c7e541c3e7874b0cbe1ceaa8dc38d2b8d37beb02834720a23744b8e957f1a793ad63e982e9068e531c76b5507a8ea581c89f87d32c0a01441af82651d86541c6fc84af0966044c15f82bd27be12541f0837521f9478e71f9475227e16943e99605259a594c8f18e3f2ca651d4b038eb51bdd478e79b91e30f9d3cde21b82651e6e546a89fce3f0fa21f4c89f8e430f9e1d2c75e907d0e324002721ce3f2c0e51d489f92cd0fa2594c3e996050cce1c1c1a393a31c861f4c7dd9057042a047424d87d11dfa3de48729677228e575c73d95851ec6383ca3991c1240d3de67dd9057042a047424d8f792ad144fe966913f0b4a3c0a89fc9372d5651d488292cd1c7e1f44b2989b7137e502c69996a31b3a280c7898ff1124e55749fd8d851fea169489f8b090fa6581c5d88a2d1b4a491c4d18d3125625b547238b1116564024a2489b70fa2199c435872b2e421f4c58489a3228a24dc5ee87d1068e4414b12902b2646081c043957d25aa1a9ca018b1d2e115126a3a92cd1c7e1f442d28da5227e581ca2494310fa6478c8a05449a3c61f3a8a0d1410966476a8f1c74b1d7950be55f932315694b3696687192c0e1f4c1749475285e41848f192cd0e3a1c6ca2492c52a11512671f96070fa650bc516914528ea441449b89270b4a3fa4b4f940b23c2491c69996a31b0a512455a8b091e26280c6dc8ff11b5e46cc723962905d2576413b924f20c24b3438c8bdd10d641f45a28bb108fe42b48b2902123b2581c3e9847f00a20d7c2d2843705d20d1ca3a861529e25b4c043917f2886367c7d18ca929fe35828ecc9a31fb226dc83d94010e7a59846f88d630b061e9429496b6a15b1f4c23f960505d2576421b82a3053a518474696f302260464af796609c8741f438c90010fa550bea178e42ae431f3c3e982e9068e021cb904e439c861f3aa17d2cd0e3241f43e99001285d39367269582a85f4b3438e871b285e451471f9607145a51d488287d10caa519c4db8f07259a1c645ee886b168a1f4c174834717625814a2589a322963b5c24180872dba55f47c0814f2159390e7219606a5d70e2c97552cda59a38fcb0387d305d25764a24924f0f9e1d2c39d4f79823a126c7bc5677807604dcb3b92ed23b24f2a7bcc1371ef23af2966ce3f2c0e51d496684af09661f4477e94b322831f3c3e982e92c5e1074b9c914104d6461c6aa967ca96738fc3e8874b0caa1cea966d607259a52cc3e787d3068e0ba419b90bf28ea5c941b0941f84d61f4c174847f2e7245046aa941eae93268c6d854b3a9661f4471f96072e92126c71a87d2a9674b3471f87d129661d948728e3f2c0e) (ReplayFast.packedGroup 6 0x5acc7ff8e47165240248218e29172a1f4c3d085af17b6512c1b9842f198204ec8898b3d253e4ae493c8b392daa4ff2a25ca2d220a1f447838bdb1762512ab8fca2d0fa219548f18e29228a24dcb3387d3068e2c243ea8bdb168a2e143e486150e9e5b4cba7914b136e5a6cb8f84b5096210041f996eb06e61f2430a87d30faa1e842d78d4f0a4217a4a7a85dd008a35cc74692011c12042c76996c4add75bac4e489cb220e4c4493a9309032a37746a1808301aa190c9d486cf26a645fc1ac83190fbd4ea63ea87a127515bae51689372d5626846d38d332d4650345848acb0fa23c1c3ea87c92da65a6c7ff8e470b5e538430a918b0e9e19545ca8bdb168a374c9238d311652402482196eb0f925b4c4db89a1145a280c49394a0add72b04b268b112dd62c94ae08ced253e460c95292b90e6a1e443c692791cd62ce46e78b31166639c467886e92ea15c7eb5589a11b4e34ccb51940d15961f447838fff1c8e1f247148b9514062e145d896e5124e2cc4599926f1b6a1bbc984924729423f64698971eac57599c3ea89372d564414a058a2d0fa219543e9834716122f6c5a291e30c2a1d3cb69974f229626dcb15813b1ece20bc76896050fa60dcc6608d412ae2596ab15cacb0fa23c1c49b96ab2d663ffc7238d332d4650348f18e29172a45145c28bb1124e5574ba992471a623894b15557185ce3e529d4d1832b421cd49d44cef9342249c7ec540ba8165d2467789bea227583485a94790bce444ab2dc40f02761f4c1b9842f0faa1854b69974f1da23a349938e09186205640ad8dc8a0ab593455f905515693dce6e69084a6c32f6c5d88d0927ae08f420e932aa1b3470462590d8adcb2684b558d332d465034a0796e5248d5c8e06b80452b414136259883706ea1f3c20e803b28620d2423f823d209a5c8c9b08f73064a01f4b2d9571011632dcaa55533840642ba9f2c1ad09024f926e9c9271b693eae21b8faaac2f17746b98f6caccf599cb4c87ceae471f3c11e847f2c5e1074b915667a3c61f4cb3396170f92169431385271ba559fe7438fb49ba70ba41a396832c0a374ab33d6670fa60ba41af805128ae59fc25995332eba392c1c19237245154ce2d291e30fa60ba4b33835f28ae12cc9b38ab52cfe54cc5a28b85193a59748828e2906ea4d9c55a87d328ae28b478989372d5636e45018ff11b5e12cc174953317620d7cb3f9145068e2c245a289272c0a42b4ac2969f159a539469991e12d46361492391b32c522afc7238ad5285e2b845718d7929c65314081811329d150bea028b112dd62f7422f84511f7a54f4a1750598fa60354041928b18ce45faa17d57f27d532768f18e2906ea28b478989372d5636e45018ff11b5e16945d8914516122e143e489a10c2a5b4c6d39443136e34cca9e80d901b651c4b5184512e1650345ee91b31c8e49d49fd9247157e5214a3689272941599e8f187d32cce327425b84b3285e416431385a528620dd41a38f33294a14bc8008f0b261d416608e849b28620dd43e8865508fe0d1c82c87651bf6588ca3086a9189a32d47e492bf1c4647041e250599f764164b2e837508fe3c9cac194732dc2518499a8dfb189a32d4102961c9e4f040c79383d52bc634f2a17c7d10b4a50bc29386270fa6478cb338655068e58146e9562bac5657126e9d65d06ea11fca5293352b06588c74681131f6a39ec2f6914b1ba60f22a17c5a51406249c7f48c9d145a12dc5d89667220a478c7148375172a1f447838acb0fa611fc1a38b09168a2e1449b969f2b764514a058fff1a66478472396a31b0a491c698942f2cce327425991e328620dd43e9847f068e46faa17c9a3285e59345888b2b2b82402494f900d245e40445cd8ba91db639446ad8f1d1b2e445c5c492791aa658944db86250eca3d046fd820f1e2b4cd4b1151bf9d02041ca08815d077132768f183750fa6599cb2e847f193a46fca328cc12abd46fe3e982e9237e3c52aafc40f068e58146e8955f2afe4102726c3471c993c5664e8bb123c60dd43e9847f05d23474bac96671e2a189c29385df0b8a52ea78ac7d3068e0ba419b92df124e3fa44d18db11a665a8c5018db91fe650c47148375172a1f447838acb08fe2c245a28b85126e52a48a2949706c25d4c78a92cd257e2c74a0f8a0b1fea4f5ca409435156a3fec59494a7157e4024b26904316224044ae08b25253e48bc5cd8ba91db639446ad8f1d1b2e445c5c4927916722cc459982ff0636466c06b9613082e588a64ed1e306ea1f4cbac96672cba1f4432a86150e9e452c96f8c9d27ba0a0c1408cc12da637ba9eec9271fd236e4b3391050fa237fc4db89bf281634cc7f9865521ce2ec43e9834705d2478c1ba8615066e1d3c7148b951e0e2b2c23f8b09168a2e14b5193dd2da249cc55a955d1fee525c1b08f15259a3ffc95f8b1d27ae2afc7239435165259348d790091622376c82195c1164a404494f922f17362ea476d8e511ab63c746cb9117171249e459c8b3128060bfc01a92aea7bb3fa43e88dff136e26fca058d332d4636e47f98bb10e9e0dd43e9847f05d2347478997591c522e54783865516122d145c28bdd28ee2c749ee8c75156a42e47fa91b31ff24b3c72f96412ab932761ba847f05d232749d25667924e1f443e49667096e195487384b3095e1d3c8a591e306ea3c1c56587d31612))))) (q (q (q (ReplayFast.packedGroup 6 0x46b409d840f26a645b41ac818902a64434af94fbd8caa1d3c8a5811d209641f4b028e8d27260f240ef81d703ce3ef47da965f1c9a090469e50098fa21954b3387d5223e2c243e987a12e3e08542d78bdb168a1f244d0861523165b4ca7085d5136e402417682e705d65534952948b163a1e443c689271c1a387c39a94c11bd2373a70fca2d126e5aac6d38d33228a36d4784940d2b761f448f197271c3e56dcb1c90e12d46503a804c7c92da65c7c3e98347201253e49d35009945a24dcb5589a11b4e34cc8a296670f92249c6da8f09281a2c243e88f07159656ec7ff8e472da626dc3a786550fa60d1c8f18e29172a2f6c5a28b8517622c74043904f299a46bc55a93d71bb657145948b11201259348218abf22b656a4b99922ead474c24ad453a7a8b64e9ab8fd6672e3e1f543d085af0a4e189c2ef87d50b5e171c2e28f3b256a3e62b8fd6670fa60d1c3ea87a10b5e478cb8f87cf2d460d7c028943b04ca41d49c0946f24ae0bacaa687c92bfe41f430a974f29fa318c6c78dc3240a3eac70a84191996595ab51cb1d2cce1f4c8f1971f0f9e08f4b51841d26555a8e51687d30f9e43c455b89372d561f543d085af17b62d143e489a10c2a369c69996a3281a5a6c92390dd239e10347ad82ed2a9a4a94399973f1ddd3d6eafa87ceae7f042cb3d569b926e26846d39145124e36d286ecbb1161246cc7238acb0fa238a45ca8b851a62503c55f95c516622ccc9378ad521b95c7eb8f835f163a24dcb5591450fa60d1c58491e3145a5a6c8829061281634ccb51940d2e7e5c7cb4d90612cce1f4c8f1913100a20d7c21b83470faa16bc30a918b2da65d3ca7e954f29c218a4aa88f5b18c6358406b80d901b63a34b2d81130232398487395831a7a373483e823b2bce4d047d58e0909121214665815124b55cfe4d18dd3248e5cfc55a9629165251b491393c101fa3732a36d1e3170a2d1451689372d56599c3ea9105281634ccb51940d228a374c9238b090fa60d7c830973f156a58a4b5992b11c8e40248218abf290a38a41a38a030b5e2f6c5d8946d22b648bc94f8207010e2cf45988b330dde50a456a8acd0caa447c49396dd266a466ca508d75280603744db84f70d4e1d9431292f91f261cf46e08d272c715cfe11e841d2e7e50eab4dca2d2e3e01441af843723c638a48a289372cce1f4c1a38b090faa16bc5ed8b850f92268430a918b2da65d3ca7e954f29c218a4aa889b72d36318c06b80db1fba3a34730975306e6489cb49840107e60bb463e95f8aea72ec4b558da71a665a8ca0684370f42280cba190e7124e41f4ba992472562391cb9494a113924c248e894f504864312b94cb95168a2b04a42972928da571455a8b1104ca495ca48868f0d221b5a730d1e31d1a01441af84370fa61f543d085af249e1954b4195c91bf2398417682eb2a9a1b6c36b8d41254a57fc6c7907d1a52348c0898791013253747798f6d1db2356464192c105bd5c7e58e971f0fa23c1c5658b1d1e26280c49b96ab1b723fc4b3387d3068e2c243ea87a10b5e2f6c5a291e3145a3f6451687d11e0e2b2c58e89372d56599c3e9834716121f543d085af168a478c6708cdb1a9e14842f4909b1e5e17749298d9f1ae626dcb4d89bf1ffe5b247238d332d465034b72936106e610bc09d9465081e3d9c14092011da241447469327078e0bac03e92d2adcb24dcb5585212cce1f543d085af0bd2494c4db89bf2d9234ccb51969b0bba35cc84d8d9f19c2336c7978d4f145a1f4432a8b1d228a2c243e98bdb168a478c3e489a10e9e3f748a596e506e645741b98acb0fa22d1413783f508062ad462596e71d1a33b4aff933726d20ee28aed0bf22ba0bb417382eb0dae530486c4fd99fb2441482a8373085e330409d9465081e3d9c1378281156a36bc7ff8e472226502c69996a3281a4f5c6848ced2bfe5814b11965b1876557a82aca2d0fa23c1c56591e31c522e5449b96ab228a2c247898a03170a2ec482a8bb1220a28b43e88f071596478c7148b95126e5aac8a28b090fa63c4c5018b852da626dcb4d8927137e3ffca7292031c8e34cc9238a0b2d463894a5c964d2e9541564d197491ba65acc699924714163ffcb5194b91c8e34c482a95c29fb328b43e8865523c624dc8a296670faa16bc5ed8b450f9218543a7918b2da65d3ca70914b136e5a6c7ec919f0faa16bc3e494e12da618548c5874f0fa219548a289370fa60d1c5a2826f0506100cb158ced23064a9439a87910f1a39ac6e78e7119e2361c8cc8f732cd958ae51696ab1342369c69996a3281a2b2c55a8b0927ae1f4478387c92da65a6c7ff8e471c522e545ed8b852b86593455f8dd3248d467e3e496670faa1854ba7874f0fa219543e987a10b5e42fc8ae82ed05ce0bacaa692a529821cd43c8878d1cd6373c7388cf11b0e59b27ecd6ab1342369c69996a3281a2c2456587d11e0e3ffc7238e29172a1f4c5018b8517625b945988b3324de249c18b8db523a2491ca508fd91a622b048cf95c2ae3f1f4432a89372d564514b3387d3068e2c243ea87a10b5e2f6c5a291e3145a5c7c882940b1a665accb51940d2c56268c6e99247289626dca3c87650c4a5134880909b1e5e59b467a940f210a33ac2c0954d247a35c2a25cb85168a28b449b96ab0faa4414a058d332d4650345848dd3248e34c456587d11e0e) (q (ReplayFast.packedGroup 6 0x35cc625963b1df53d3ea678f4f20253bce29a85370b5e35c4a9c92170eb63bca7a7c1430fa605046e2971f27121f446d086f524463d3c11a96ca9e9f5c7c9c485af0c2a3d0431481430fa605046e294e10d8a57fc3d086531e9e5304af391af1f1e34e46ae86a31de61e2468381b11d9214a497254cfa78e4e22809d3892e3e1d3cb588e670e4a488c9e35267a26659a2aced3011ab5353e3e780d50106353c05b919b2b3a35d4933551b9b4e44cca8d5389ae3e4e24b8f85a520261bec36194cea027404c3e987d505d2478c23f84b7163a2c2493e93431e2624dcb558f8b28ca26846d38d3326da548c5018db92cc63fd49bc8e472d324f5c8038ab520b60d1c3e890851ada0dd468e85a5224626dcb8f86152952197c3a78e29172a2e1437090d524424c24b918e5f157e59345888b251fe2403480889a10faa12dcb8f91e31c522e5430a8b851f2e1bd449390992b12500caab948320524d946d18ba9171234dc88b8db71dc24c0282dc7d30faa0ba425b837526861694a3291c120b63d3c3e991e305d2470482d84b724fa1f443228643068e421423f8d1d2e3e35b432f874f0c2a3e5c37a92232a3e42646a4854d0e8a42ac7a98d071aea535cab0852100fa579c86080b7047651aa7a7c3750fa60ba47a78cd89f17404c3e983470faa0ba425b927d0fa242148f1847f06ea3474b8f8d6d0cbe16942178615064e100c1fa90591f2e3d0489386fb1b3e3e2c8e0943f266e30ec02294caa0275c7c3ea87d30c2a404c21b9759065e12bc74f8faf2e3e1c1c25784372a3a01441af83750c2a3f0434785a529e232f4a2195510df6590ca9e4faf9f5e47049dc4e9fa3c61f4c174835f20b210dca8e8375068e11fc30a87cf20ea3a7c11e8f7f1d1a3eac20a9231198635d48e485a521f55d66028835f22621f541ba975926e24674a7e827b18ba34f47a08c791de9404e3ea90130faa4ec451687d305d25c7c19484af09661f443338acb176224dcb5591450c2a2c243a78f071f8237fc4db89272aba56ec7e68fff1a66391c925940d29e232f437d8e552d321f5272acab527ae547c78985a5124e557449b91451f9a38148f187d30faa0ba482c971f0fa21c1c33383751c522e541a3847f0c2a2c245c28b1d200e3e2c72a85d71406491c729964d16222c947f8900d2022599c6ad93011db62ea49b2948328fe2cc481486ef293a4c2481091bf19dd404eb4c87cea77312bc21b951d00a20d7cb8f83750c2a1694a788cbd2886554437b86fb2c8654f2a8fd71f0dea1f4c17483470cfe3e448d78ed6a7631f549d887d12e3e1d3c3e987d505d20dd49b883470c2a5a6476b951f277246bc37a8e20a7635a643e75723ae46367c7a052218fa6020c18e8e2eab3b020c06a959d23d13e2e3e887d31caa1b5c86a8529251653f406b8e711f1637746a88d41062e4882996c2fd05f64cb29bccacb0fa23ffca5191b29fbf3f7c59d93789b472ce46d14fcd9f9a4ec2959d2b3173948be91790129e772cac59f50079652401a7f8cb29167d36e66dc8ff09fdb3fb47f84ff39b723fca6cecd9d1fe5334e7f68ff2a0332f6c80c4fe797b63f9a7f2cbdb1fc9599e5ee90189a6f2f747f3530197ba3f92b9ed73d0fa53e7661c8f9ca37b30c48de508f870a423ab8ed71d0f9553862d294e09caf395c3e65035a06a1f32a8ec4b32a3937ee2078dfa9daf3b5c3e94fd79fae4c02addd5bb0f9934e669c8d36a64312b49905343a6861f52a75c41729d55b4eb6987cc9f0f06bc7c3517b9b6a45ea7cdc4111f355cdeb9b8d309b6b36c46da571fae3e599c3ea8cd32e3e599c79d4cd3a56a16bc6698f990b96424a79dc7d50b5e3cec2e694ba9d6f0b7475b53a38fa610749d1823d26d61f4c83e90812c620bacaf3568bad163baab8fd71f2cce1f542d787a10fa6509c8044c6d8fa608f4b18923518da37aaa13d211284e565c1af80512dfe3eac83e837925d25982804c7d323c640243e7823d21e2107499550f1acce1f4c8f190090f9e08f487887d50fa2447c51683470f425c7c2d78bdb168a1f244d0969b0c2a462cb6985d5136e3ef4176954d254a57fca458b1d20fa1e443c6892721ba473c2068733261a59ea86ecab7126e5aac6d38d331e1250343e987cf047a451486e95a9230a1b9c7364fbda01257d43e750098fa2599c3e983470faa1e84b8f85af17b62d148f190091f7a422c17682e705d65534aff8d5520fa502c703840f2c45502e83e8b090fa23c1c56589372d564414a058d33228a268c6e98f091b723fcc516940d1fea3ffc72387d30b5e478c5c28bb1124e339c4db86250eca3d046fd820f1ed6588a845d0090fa60d1cb8f908b1ece4e9a845d66716121f447838acb126e5aac3ea9009220a502c69991451f7a268c6e98f091b723fcc516940d1fea3ffc72387d30b5e2f6c5a291e3170a2ec4845907d124e581467389b70c4a1d947a08dfb041e39e499a848f23dd422eb5587d5220a502c69989a31ba63c246dc8ff3145a50347fa87d10caa447c58485af17b6478c79d907721161e444db94e12c722c74a0789272b51339e4d18b091c522e548a289372b5234c467395c49f7b19543e983472e3e047410a91e30e9e5b4c8a58d61009601147de82ed05d63734aff90812e3a055cb114fbdae3e085432a874f229604746b0804500961f4c1a391e31f7a) (ReplayFast.packedGroup 6 0x2e2caa24e639ae2398a9decba9277955165ca9015172e2eac7f38d5b2a8a3f92959cb8b25654cbeb85932ea88f1d343a2554f9e1a553ca23915322f542ce56587d121663b52aa7d7131e1936361378d8c9ccb1f4c1758e64ad0b3624b424f0d9406282c9988f0d2d9d5bb67f496eca197432c2f053bda45e4ef279fc7d50f42384479f5239a4721f3a999d71f0f9933e649b914522f549869308cf89d1f3cbc6a68b3124de0be4747533f8e9e4cfc39d5139a2721f52826cfe51ab547aea0694809dd345cc77491eaa4cf499c6d84edb97623b6a8f1d71f0f99557e5d48ee0aa1335d4992508d8c524232b6bc41d2dad4e266cf8f40ae3f5c7c9c485332a114e26b8f938920fa0dd43ea86c523054e269c487c90fa6557c8f19461209a4ccc107835f01ae553a8f1c7d3068e557c82685af2e3e1b149c487c90fa6478cb1093890f921f4c8f1847f2cba588cac18417083630f4aaf843727121f248f187d32e3e413436285af1f561e9483791ef1f6a3a1c8e08cc500a2126c24c907123923edc1ad82132e155886b108fab0f4a41bcaf194d8ac4330f4b1054d980a210dc2d78fab23de1e94620931f29b21c8c39292232465578eb11880902960534af580b11d1a01f4af18d54aabf4134b8f93890f92557c679813b081e57fc01a818b1ed249aa679d55f2e3e1f4c826834719e6035c8ef926a99e733cc82655ffae3e1b149c487c923c61f4c1a3840f2bfe588a935c6c50f4247343918725244649aa679d1e30fa64e243e4971f068e123c3e88cf321ca37ecb114cf38d8a581467986c5026e04e4aff96051d1a588ca1a814b029a544a679d5ff2c4647bc73d8c412cb2562aaafd55f2e3e1f443e9904d068e33cc33380d723be16bc75b90e51e5a14dc29a91469d6f1f4cb8f904d0d8a1f44333834727121f24679803501ae02dc03e94611d6e062c8f1847f0b5e0ba4a8e93a3242a50948d782350a6e14d437a8d551ae25b7c7c89363240239ec8ee92faa28f35c439c4cf3a3c65c7c9c4904d19e6439436287d10cce1f4c23f83470b5e1f24b118ef11cf61f3c8a394b50a6a5092679c6c50fa21c1c3e487d32cba0d1cac187d10cce597423f8d51187a044c7da810307aa3a1caf183c923821e9422b86d719e614a43b28d631aaa5632826c5a52099536682894d91a814ddea3d909b07aa4dda826d04d086e4e243e491e30fa61f541a382e928620d7ca8e92eb20b241c406b91df288541c602884372cba11fc7d596011a821e9424a84171f6a47242f69071251541362d2904caabf4e248f187d30f923304207813b2cba11fc25b955f226941363ea93890f921f4c8f1904d0fa60d1c3e8971f0cce4e243e491e30faa597423f95852c0a561c37d86f3289a3e5c1079233266a3504b118e8d0226040c73d94352bc6452c8d78ef92e3a4ffc09c8dc8ab0f1f54a1293890f921f4c8f187d5068e1f44ac390e5257e035c01a9172ab0f5c7c37a93890f92478c3e987d52cba0d1cac282e90cce1c1c23f951d2b0e035ca3080352afe1aa49d19215235e08d47c88d551cf63eca826c7cf209a476a95fc7d108fe37ecb1152158fa650d490a8cb7257d4e8ea3087d3068e0b5c95f93a2ab0f1f4cb0283472cba11fc6a096231de23a346a881131cf650d4b7983c9235e47043d295871f2150969c487c90fa658148f1965d068e1f44b8f86670e0e11fca268f97041e4cd46a096231d1a3ed40818e7b2bc6452cb0293351a82044c17483472b1a5bcc1e48d55029a47043d2807d284a3dea9c4d389297a404a834d07d06ea460a809d3890c2a5d3c8f187d320261f3c11e971f271241a41b9840d0d8a57fc1dd83d3260a37441a7920f1b86020c7c28c6724fd483e83487d123c61f4c80987cf047a5c7c9c485af06e6103436295ff07760f4c9828dd10766042c89387a1208a0d3c30a93c7241e473433384b726be58cc6ea8e71008a31b46638dc5016e3524b3d92230e62382a6eacdd501a2317cb9c535f8fa605042018dc526bd41a6b8f93890b5e1b148f187d3241e41a430a8e031b3e4f1c80987cf047a0d3c3d086290c42460c90b83750f22318c38386671d8248d49cb9329260a0f4c6e88ec3009601147468c6d198e11546e28f851a92046418e922323f21b82761c6c501a2032c294948b2b6e0c8c90a4c6386ea4e2480987cf0fa61f446318eab1d8611447d55013a0264e2484786152e9e318a809d3890c2a5d3cb8f9389224e404c3e9908f00a21e8493e8f4f0b5e0dcc8cc8e2b263a31447bb8dc5241e4c7a98ec7a10b5e3eac22a920f263d3d3e3d085af028605046e2920f263d49f6b8f93890f42404c2d7927d096e483c98f527da026423c93e87d2a11f423c3e893891e9e1f4c809811d085e16bcb8f821506e60b9c19182eb29824aa498e508fa11e4e242d7971f241e1e8498f531da41e3b1c98e91e51d19423e3e98f4f2712404c25b8da108fe5c7c30a834706e610bc847811d0936449478094650e9e32949df83d5244637442a68f531aea021c05b520f8b5e483c9e385351ae13d3e9c4971f0b5e483c3d08f4f263e533c29a8d70a99f4e242d786151f2d3d3e7a79013299e5c7c9c48da124461f4c30a86c52bfe1f44329874f068e0ba41b98cd91a9e10bc9c4971f0b5e18547a086291b3e538489385350a6e1f4432987071ae254e47798de50d46))) (q (q (ReplayFast.packedGroup 6 0x1f34b8f87cb2c165c14908847f23ee197c29a85372e8242c424d92fb2c6e01343e48e4b01aa42aaaedd60b0f9a5c7c3e591f70cbe38b473d946706ea11fcb829605217a597473a94e72bb6392c82f8e71046a44f2b27c7cd2e3e1f2c8fb960b22a61f24b27970108a2116c22587d32e0a0ca4197960528a21f44626925123e1454e32f915321cd58deb0291f0a8a31f34b8f87cb23ee593c2d7865f1c8a5ad471687c90e4a1c8c73d922328a258dab80c7d306ea5c0417483470f9a5c7c3e5960b23ee197c2d7964f09360dd482481b31f761f4472296b51c5a1f2439287230ef239ec91195731e295a86b509035126d4ed69fa93d2ae6f5cdc9be9406a7a75d149e993b4a007400c8b38f08a5f742f4955905eac171f4c25b838509364902770cd3721f23b828fbc7cd23ee582c3ea86cf25f61f3cb8f87cb083a16bc1a486251d36035c06a8e8d0faa44e48348efea3ef582c17487d29dc33b848fb525d8b4a4972826cb951c52413297dc7cd2e3e1f2cb6987c8ac1757d43e751f7a602356a8a9c7cd22a647da7f0cdbd1fc13f2e3c98fcb2c1550ce9fa8ce5aebe4f4c9f9550ba68a38a45ca91092a16339475b550ba68a2c247148b952e6e542a9f6d521280e4fb2a85d1091c8e427c8218d952a164062a75c2a3054e0f1a7ddcfbb27dd3dbe20b824305363dbca759432a5eb0a9ca9f5637a66a581423f96009e2b1f4432a87650d8a52dc8378f14a73b1f549ce86c523ba488cb1b870125e94776362922322ed5b7e36296dea0670f5481950bba1761f3ab6fc6cf217d50968648f2f1ed132ce65987de9db7410c76d5215aa4258a49f6d04321924fb29d1d04327db4a7c80ccb951c52406284fd40729293adeba28edd1ed23ada90fc7d10c86487a826d0f91a6e3b848264cdf8f961f443b28cdf10aa427a855c74f06ea42ac39e51a3881e041c8d190e8a6ef38b43e850aba1ca4bcaa4acedd27e65252979d2512a7d40167148b952c5240148219019253e2c7486454959b7a3adaa73c0d701aa5802b29c3750936594ca0494e70fa1338e78387d119ca338ca4a92f321564dda8a9c5350a6e35c2a6cd4d922a64fa2ab0c1911a8140e681c9560add3407467191472dd15ae69f991472041557e7148ba6a25f4cc48979712a5ef4bdcaaf4d9d9aee3672a43cd3b1b394996ba29265290d55d60828c3d18723a34aba5713ae6a5c4cb5c93eca28f40746ca90fe9e5b587c6a05487ae8a521ca894fe1a01a3f82899cb1d22653da67b48dbca26750146de8b25250d3f4e94f8fd2aaa30d7caa84fd39ad63f4aa51d4a32211544e56587d127ea544a7f4cfe92a3634cc9fd91331b693b6e8648b25253e49ec76d4eb7a0864a7c80c504da602356abafcedf2ebd40669b2922f203149865659260a0334064a34904caa3346a4a8c4fe1a53e40ac76dd36521f22e9c80ad0151db63f82a89d74529464ed2935d4052946553aaced74527e63b746de959c9ed32c249f94db7ae8a50146de929f26ca51a49d7904320223f8c6db8e39174e3edc87c4fe19c723f8c6ad4ebf9fc638e46db4ee1974e3b8276ecb1d275d5676821929f2b3946de3e589b7236d3f4ea1090152cce356c9808e2928d146de88291b69c0b27bc702917aab3b4d949178d3728d256728dad1b51fa62b0476e5575987230f4aba5299987a4a62619cc2f18663afa8decc2b2379499e7f492672dd95d6eb5096ab2eb53b6e5d58eda9dc32eac7704fe797523f9a69bcba91a6d51a65d48edaa00f2e2c5cb502f971240baa42cac1290938e65d88e38accf2ec4b335019976240627f1cbb11fc5529ea539006a75f4ebc8034e479c8e401a801d4a720053c269d790029b6b36d478453fba7f63c229dad3b528d1553e9da8b12a80b5014589541d841e3e5a727c4930e5e393ab6bd6d728393816702954ea72b0d2c9ca4e639cc61f52b88ce052e21313662687d09f3b31047ce56c7ad8e3f826b2cd650fa15386a7087ccaa3b10d4a8e4e05aa3638129bccff526f157fea0693a126f1542ea85929e9beb32a46fa4cf3963a3f7ab1bd6370fa9546ea8d96eca467107473c506ba0d63502846c70f21195076b008e8d1cf65074a1a564f8e32593ab88d711220a45eaa1bc7d5286e3d0aaa8c04d2aa1542ea0190c89e531f2c10a8e991e52542aa1bc86d1e7953b680e94ecab6b24dcada9436a9b336d450555e3a20a1f227dbcb0920553cbe6728f2ea0e314842f49252a20f1c7439d55f18cc21cea815d02b2be136f66de8f3a9d534634754502593421f2455a87cf204a4f349ad9107292933168e88ed5a91a3b52949c9ef1342280c6dd87c9252646dab67c19b1c4d455613c9154aa97552c7394da99b9a0d0c19e54ed9b2a53b49414e658fa608f47324cab882e0ecc1dc8cab07ce3502743c3591d0d55d6620957521b55b6e20696daaa4f3a34a938d40a2f727bc4d08db113ee1f248bd8da9266246344f796cf26623aa6875930898b7365462d557b83d655ea630c35f287531968e180cf18ca31840e24c4d989a3aa2732c3431cc93a1e19f833c9ddb16ec776570da80e5c3480e8d9521fe4cc2b5ec9b52d7a1f2a831c48f20c53ed63a3875d1f4d3c364f796ed13ee26d43e587c913463f7478656218caa519ab66d4b92d9a36fab5ec7c913423c94b5e5261a4c22c42af2c1ef2bc950dea1b8fd2aa8b) (ReplayFast.packedGroup 6 0x513438c87230e4a469cb6996a11b82249c5c289372aba56ec3e489a31a7633049198e7907aa45149fd8ab51cf656a4a0691b31bfa2b348848f2f20fa1c649198ab519825b343e591f71cf239ec6fe8acd170a4e343928b45199e1984674945d0ec631dc1ea923323ee4e34b6687cb0c4a16dc3d0945708fe42c4228943521fa46bc6b990cb1e9931de58e950a9e5f35c46a38f2f28ae4fac22f845118ee4e0a797d347187230f49f18b951aa22c2484f8f2f200931de63b90fc9d8b47dc9c696cd0f9618942db8ec51f963344667933f05d20d1c13c84b706be0cea99fd33f2c7a3d04af887c928ae083c73d845b291d3f2e9c68ec505d25b343e58c3d187211fcb6983750f923f2cb0093732bb13b168fb8a2d271a2d14b6689b50f9616dc9ad8c3d18721e84b69954d1d8a3d1c4d196a116122e143c8878d1a764f8c79f901f126e52a4a708927228a489c63093fb2b7656a4b5a8f1f156a50349588b95159a1d8c9a39629221246c4a4a4f3fad9a1f2c3d085b71e8e18947a085c92aee3cfa66bc20f24bd437e3d0855d21be4f0a9c6d6cd0f9618942db87a1271a449c66b538d8b6e5b343e5938d0e461c94911942ca71b16dcb6687cb0c4a3e4c04387a10b6e123c642950118f64b6c98f4c7b98fe31ec0e24cd79bbe335c7a08d710b9a3d1ab66c4370b6e5b34b8f938d091e01446b095bf22de083ca0e974f02263db464592a725b6320a8b7c0512d9a5c7c9c68d612b7e16dc2478087190a43ac7988f6d1b3e45bc91d52db88c6115c87e52a78a6a14dc6b896b10f9e16dc3d092a6a477021cb5887cf2b225ac43e785b70f424a9c91d94009e6331ec79852a7a5d257d2adfc1050b6e5c7c3128f93010e1e84a168ddf2792335c6b895bf038a54140fc85e10aba160c9538738a2df1c8c39292231e653586b8f938d010e5b342db87a10f92081c0808f311ac218946ef8cd722de35c43e795bf1e3e540496d8583282e17826b0c7a10b6e5b34b8f938d010e1f2410381011e6201446b08d9f1e664b1c29a85370f9e35c4adf96af257a540487a86c529dd3cc6b8f8c7f091e07129c6c0510b6e021c9c68483096e044c1c28f3123da083c106820324be454422b8c83271145461c28113090610c48a89225190e32341f083db246e53dc73e914922e6310ca0051edaa023c6487e538d810e5b342db87a1271a47b424986c51e79320e6418c891cf94e269c49192a3db01442db91ed2b2618947995593a83a564a9c6d6cd0d8a1e842db96cd0a6a14dc6b88f42ad9b1e842db96cd06be09e472484b7091e489c367954d286e41f461c8c3d07e65c1ab66c48f0b6e1e84b6687192a9a5764630924f271a1f3ab66d6cd2666021c1a3835f168a16dc3d0810528761f3c55a92152bb24294b418eb32d9a4854aec8347214a4ccca1d8ab5020a30e461e93e3170a24dcb5589ef201e3fcc95b9145168a41f44938b95298a546c21b811307aa54342288f83078e53ac5018ff705362b348518ae11ffe52e49a28eb7221228b49984eb3ae565b8ca8081c503f207dc5168b09209e4ccc4f789372d56403c4d18da71f06503495b81050f925b0c50190a3266258a49a38ff31fee46cc61c8c3d27c62e148a2805126b62e5421b8eb30a520324945821901b632ac1ca955902ea249c4db91b7287a46d4baf8edd1fc132ae61e8c3919560ee466494aea42b5b34999943b156a04145c289372d5627bc8078ff3256e45145a285b71aa21e84aa682e920fa2c74a6289271d1e5434a8d8a031f062c248518ff7297246cc90a8a2d266150ee1af85b70f4250ec11e954d20fa54ea86fc10b21bd5b3631385b71f26123c2db86272e3e021cb668c8503be04140e281f92959510695892149e33111c22b8c84a1d7320c87556cd8f42149cb8f80870226189c2db8f9307aa43f483e95bf297604140e2950503f2177ab27cc8507aa041403d8e7d2102593aaf1cea92bc65b32790c3470fa53e4e1078e02a3df30fc6208c3b091e47baa16c7cd0c4a3ccaad2d00f1f065944ad29668a7e31f4c11a96caa1d732240e24d899b1243ac9f88ddd09da1654a164ea993de52e475496cca6174c2c65e4d159a2a3e4a79acdb121464fa44f78f351fb936e66dc8ff31e2627bc80754b1a962474c79051ab840e45d48d553138f9a186c92f50718102035405a56dba5e25b6aa3cc48f2ab55b5e1a380b4a69745149a589371c0a56a479ad71f1369421e3e48e93210d558e2409562ac23321cb08564f98fe43f28f1d1e32da61f2a659c7d3068e3b5aab0c1972ac15c7eb8f87cc999b330c6668cb29dc34d94770549ba3ee1f343e8971f0f9639041bd85af0c4a5b4c7a087c9041e103ca4787d2a24f1f34b8f87cb224e1f2431285a523ee526cb2794190fa5526e32f8cd72936377c79a97410dea0dd43e99605266a11fcb6b8d752db9523e99a948eac9f1f34b8f87cb2c9e47dc3e887cd0c4a16943b294e11e823cd430b9478a91f39e423f9636a8f314dc29a87d10e0e194ca3c85a528fa523c83885210bd21e6c9898e0d1e31554eaa980db01b251048e492811be9593eb2797010fa61f34b8f87cb2c165c148fb865f065a0ca419795db24224bec79a8d9f25fa594c32f87c9093642aaaedc7cd2e3e1f2c8fb960b2e020cbc3e98329065a593c3e88dff0e0e576c3e4565388fe42c4b2991f0a5f7)) (q (ReplayFast.packedGroup 6 0x32ccab591af0fa23f447ac91790f924c0c3e58143264a411471b4f599ada3d64b4c874f1d8e3884a8487ca9c6f35d471b526385e64fc2811c6fb0f9a14d429b92971ae21e2424995af20460ba43e95023a80235c425b86fb0dfa1bdc8bc87c92046498c3e98cb309320d1c043956b22863a1c8d78f810fa24d8c6548d4921a634f49f394d5018a02f4b4a96d71cd2083c106820319ae353466f87df1a8255840899388ab5f1bec3e685350a6e4a5c37e86f50dee45e43e4826f05060cac140832f04f20ff43e787d10e9e56bc8fa9455196646bc7c88cf71b424774690867f21a63e32ad7cd7128a94a5e94b87d4ab5756ac6c095aea2f345e43e656159d0a081cb0a8c68a2f345e429492a32bee1f2c96387d5096e449c10387d3068e0ba4b4794192286120c04391150fa214946e38e8b1a7a4dbc92c8e930f9e377cb044dc7827e00bc6e3913aa58f45e495195f70f961f4c1a392c7224e0ba499094191c7a32cc8b187d1040e021c24191af29263e042db85251bbe32a486f903b28224d5286fc5b71bbe18949b190df2b054b1e96391792bee1f2c2db87a1239a14946ef8d709c7b12d41b09142a58f1b14963936f0d921f5425b8e3d0fa54b1eafb87cb0c4a527a7ced07f1d463e72b61c1072d8545e68bc87d50b6e57dc3e58625258e1bdc79952c7a2f21f5436293b30f421b5c68b95f70f9616dc3929223285945e68bc87d3040e021c9635179a2f257dc3e58625096e4a8c3e787d305d2120ca0c91430fa23f241c296bf0eca3474685947d293e435a8bcd179096e4dbc71887d2a2f345e41a387d2a2f345e49158207016200bc3e986c50f4216dc10384b7254657dc3e582e92832450c7e48d1f2a3259528bcc7cf069200ec9cc9178a1e746ac6a05163840e1f4c8b1834721e54a8e95187d521120cbc1958f38a5474a8c13c87d10d8a0c8419590852bee1f2c13787cf249e081cab287a1243e16dcb2ac7d10f425954362948b0c4a5c6c2ef8d0b1bce435c696855d24464774a3e8ddd1a861c04381903f0ebe212c2bb87e11a2a183a951c5292546081c190884f2b9e14a4195912729aa4104b4787d2ab9f573c98f907d20e23f1caad90e901ae43da951d36f065e0a0419582831f864a8c2db9454aacb516cab2555b9f8e556a8b1c7d3068e458aafbd71f040e04ecafb87d52dfa041c207848106f6490c9d68f6720ba375c7c38f2ca0bb57dc3ea837b2e3e558c25b905d24315bf6afb96fd0df21bcc3648f110fa61f5465991af068e081c04387d52c361d2c7098f50adfb57dc3ea84b7040e5bf483d83852c363b3c3e7874b1ece54746eb8d050f4a12548bb870b0c4e149c90986ff238240dc81f95ed0fa6021c24195d50d0247a28bbd17720f63d9c6eb951d2c3612dc1c28ecf085e081c81b903f0fa6021c7cd84832dae486c91b91c923d256142048eb8a2ef45dc37f87d11f9209e40288d7f251a10249ca56fd9ece14dc29a95f7040e1f4c3ea961b0f9e41ec6eb8385085e12dc09d8e312dfa581499a908921423e54b04958a9e23081c09d87cf1e22104c1a4803b25e256ac82893511a8157deafb85370a6a1b14b8f8f57212a35c48c14f579eae12dc6d095632446352490c4f578d8a35c48c155f7abee3d5cb8f82072df21f4cb8f86c51eae573c915837b040e0ba424194190fa245dcb6b921b1ba23c64798950124495be6083840f06e63f1cb7c93ad21d2551c362820722ee40dc3e99583010e5402aa3c7d106be0144632955aabef57dc2db8627295a1b14b8f8207020e103c1b98fc72df2551cae7922b096e425487681c51d9e1f4423293752436396aaa3d71f040e103c08396f906e614cc9d693752a8e39f27abc7cf082609bc1a4803b1eae3c44103813b260e41440b58101296141ae103813b0f9e41ac0808f2aa0d71f3c788906aabef5c7c08396c30fa54eb62078107275a43a28fdc7d50e324ecaa8dc937228a546aa09d4130cc247ea6e2c7d31b8a57da74bc7a10fa94b7696e8ca92c8d3d0e6548ed69a33465c76b501f8f161f52a51ce131e993aa636287d4ab5f1034ad75309a20a1f248e893090a421f4ca458087068e3aea6dfc9ef1b7d465e7c08c4f18de465aaf1c9ef2bc536fe9f996e928655af64f789b5134246ec3e587c91e4a59a48518d771f065af46df5735ae6a3aa2658cee506b232c29bed6972a7d5c6e3b387a32e354ece3ea87a123995926b2487d4a80f501c9d9937d294542ce859902aa8773e0caff56498f425922b76d6cd0f9944863e696cd945a4e34b6687cb0c4a26d42db935b1d8a27bc0438d7722423e4c2478927190a5bb47c193a1281a50ec76296cd0f9616dc31280871f261e842479501190a31ec96d942d203e4ad468c8f42a87755741af9713256250ec74b8e991f7e438c0268f0ea8775b343e58625010e16dc7c987a1091e54046428c7b25b64e3495b89ef168a4d6c50193f920425214a1d8b451aa21b3c63095d9156a55b476f8b8527a63b748219019253e2c74a12543ba86e2e14a1d8ab51dbe4f4c76e904320324a7c6de8b092ebd44869c68ec5010e0d1cb6687cb0b6e1e84a0c92270d9e534caa6943719ae123c83e96d721d631eca80810501b2036c1dc8f7103ee448268cc7a123aa384468c8eed2786335c0f692e69d8b3b1483e91f7145a4e345a296cd0f9618944da85b726b6) (ReplayFast.packedGroup 6 0x1f4a62bd29908a211548524c498fa21f341e0811b262e4bcc8ef8c4918ae3592abbd71f0f961e84abb855d2d014c5e3e6820f23a659ac82f90c7841e1f348e9966b1bae431c69e552fa532113422590a4a9573214a555299a5321f3268cc7d3010e346294cd12729b61f4c0438481253254bc98b8d470362558c17887c92d62537c3be8537068e50747178f43190a31bc6278d40a62f54bc94c912729b61f4c0438481262e11940d791890a6a14dc6b894df2dc61f240839335038a5b740178d3d0e7608d43a58c6b1d21462698b846326de54bc3e9848129b650b43e591890ef65ac43e49627020e4bbc1d9914d046a4bfa8c4d31726de449ca1687cb283a115c23284632d3254bc94c87d3010e12041a38ed71c5e3d0c8d79189010e35449c695010fa243d496a8e730d4e37748e08e69230146266e880b4a5ff00bca005317aa5e4a6489394db0fa6021c24091190f925ac4ba195d120fa1df4391872521ca488c1a3941d038e4c5c64292ff0fa6021c05884811a7a00b483897071a823a341d48f43230a115465183caa5ff1f4c97f82351dad54beb4c87cea5331f4ca6d865f0f9e0d3c893823d230a57d4178845508c24bfc33387d124ee19b43378e1b249e021c24092992a5e507429a8d710fa21f3c11e834f231254fcb1787c90f9e439497696452d1554fe9c6953eaa5f564498b8d3ca53330fc94c952f1d5d4f363e4803522993ba61a48ee8a80b558c83d8d3c9d7f27bcb55900f2eb63e0ca0693452e8a432494f936528d23afc5d390f924f62c949f99405160e4f3488c9292ab3f567c91792b3205e51a45d38fe31c72356aa6dc7d32832536a7a1cf431f01536ea6d84b70fa6498cb8f92e121120a041748ffd068e021c2418f812a564f9c07f8eaeaa5754aca649262aa57536c3e982e9068e498cb8f808709063e8c7c08ca9235e54ac3e484b71b1a1f3c97090890fa2421482392bb28be1e847658ec90a5202f406280c7225608341018385085e4cbcb85926329b61f4c97082e925760d1c25b8ecb21123b24294945f017a0314063912b0406083404384831f463e04654932f2ac245cc6298e26ae173504b858d510226584485d8e692de6470436c512b85d20d1c931971f010e120c7d18f811952422489587cd0b6e1e8464280bb1a82314462993d1085e389c997959524a6585aa95d2632e3e1f4ca6d92e121124462b85c4072e0d472691b80db01b2120c8e4970b07920f2c0898dd1193e54aaa6dc7d10e0e1b14a9b94db0cce1bfaa6dd0372a6e0e14931971f1d3a41c481e87d32bc202d4627823b29b63c646e852638f9a1f2ca9387a10b6e498c25b949b28ae1f4aa4dd12b0f9618942db8f41041e549c3d084b70fa2526c2408dd91b16421c6a3807b0362072c92a961f25be30c46d082f5249e1f3c7e185291be6157469f84fb2755421e2db87cb2a4e421c3e586251bb216dc7a09089208258d43e95087ac3e4b7e25b92df0fa53bb677692c4ac3f1e849314dd99bb2526c3e586250b6e3d0410787c92ac6587c84387d2ac3f12041bd961f0f9204f48d14dd99bb21f2c3e982e9096e526485b87cf1c821f426ecc7cb2a6e549a7fec2831ff9465e6429196a0d741ac3e451a38f92081c8d1545b85ea516a887d10f136a28b47ee9712aa4f1f342db86251e6554c608d953103de549a782c77d1e0944ae89587d2986330ac6188dd8a12f1f543e99259212d4db69b687d5096e0e148a18283050251528a1c7d30faa4db40438483068e32cc7c08ca927e21f5425b8e3103624dbc04383470f9a10bca9b94c1283a4f6c8a180b50c4a37829b6c7d505d21f4aa9bd53726de1f342db936d0fa53a9e70d87d4aa6f498c3d087d5096e0e1481287d2aa6306a4a98502589060ba468e520981ae4822899c7cf0fa2555c7839132a28f12044f78a2d156a4f3466b901d1b2a451c81295371405482e06b920aa4c7498c37d87cd0a6a14dc94b86fd0dea1bdc8bc87c91d4e47d43e686fb0a6a14dc94b8ea724c645e43e486fd1d8e1f3437d85350a6e4a5cad784b7208a0e1486193f128a93b1e3e58ec70eca511c6b651f58f9e1d3c8fa87d3068e0ba4241808719663e048d78fd11f1e33dc869867f1cd21b82861c2e90fa53a9e93195af0df61f3429a8537252e12dc2999145124e24dc37e86f722f241f47538735170a2e5424090c30f9a14cc49b91450df614d429b9297224e27bc4939179134256bc753923f140636ec931908d163a38a42408b95170a1ccc39a907d2376369c6998db5145a50349d0917b25621bf437a86f70f92189492f8cd721ae184c30d92f10f9e2ad478393472b562b2c90f96732202442488e91111a26156cba293af20421784aab8d3524d63c6c7cf8b252c3258e47f89483160e40349b2922f2052368c82650c38f9626dcad590c31dc21034822933928aa341464d8c329dc3449c516917b134246ec6d38d331b6a503491f9293290a544c58e89ef27424ac456593f5275e280c71486fb0dee555c9358b251fe2403494390111dc21f4c1a382e9010e545c6708cdb0a421b747348e2eaa2f1f3c7838ab513421f24a8b8b0920523f7cb428da2ab5750643e952f186924bc4ad552638f9a1bec29a8537252e1f44a0c87d2ab5f1bec3e685350a6e4a5cad79263204655ac17487d2aad714d429b8d71096e1bd48bc87c90fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x51fa6ebcd410fa60d1c0438c4ea29b021cb6b4ebda9b6469cb4c87cf2d6a1f2cb8f865521ce1f2483d8ebd1cf6453401794051bae4fc297ac37525ea1f2cb8f848122b230fc61d92990f425a643e794db234e19547d5824307a610dc228845521ea5bcc08c835f0662475413b827b21c650146a394d50f923b8c90e94b4a5eb4564b4c87cf29b6469c32a83751c5a0f4c87a9299234e0d7c1ba9159187e310461d844725ea5bba8acd1590f9a16dcb4c87cf29b6469c72294a30f9a16dc3d096990f9e536c8d38655040e5b8ca0e8f930f921dec4288d9f1c3a4874b3854a3a9460ba43e954a38f9a16dc3d096990f9e536c8d394a32e3e12040838c650f9a16dc8d396990f9e536c8ff906120961d3c73387251fdd4186b8f94db2ac6418494787cd0b6e5a643e791a70caa020421b9405048a352cb3f8d411fde4f34392938ea3ff4a643e686272e3e558c830928f020e12042db91a723fe43b4a0d81ad08ae4f6415582a92152359a632c35f00a23194028929906be5c7cab19061251e50c421b940520f60914a8e82771b5a59fc15c84511a820b2caa554a38f92412c70e877b0e461c9434786911fde528c3e694db2d321f3c8d3904b1c3a1a4434787610ef61954b9387a12e9e186c30986e12b6e1f4c043917ea94759c429486d69c8b1f2c66b83751c8a1d943e48dfb291e1f4a90ec68f0d2248728acd6990f9e536c8d386550e321d2c8ac86850fa60d1c1748ed72dc6021c8d794a2a34f469c240931325321f342db87d1163a50b45988b331ad21f4c1a382e92d9a515ca29845f1f263462a16c7d126261f342db942d07aa0f4c1e883cf28a63e4c799835f00a254746e893950fa24a641af937d0f921f3495a972b1e425a229cad395016a021c3e9542da6261f44028835f06ea50b44db937d0f9210dcb4c87cf29b61d3c3e695f10b6e55b4313917d256a359c29e873b1ae6572487e911b08a24752ab6cb950fa20d7c1ba93130f9a16dc3d0956d298a43f4739824328a63744a44938aaadb38a43e8929906be55b45c28b452d322ad451695f114064df44d091bb1b7236bc8d389ef201e536c3e492672e0650348d98acd268a428c49b9471225e400c821901122124c4ca8e8051228a115c228849518ae4e5493489271d7d50b69899699253257c49be87cf29b61f243a787cd1cce16dc3d087d1285a3bb41af920b0a525adc2c1873d249e5a241a387d2a4171f4494c835f06ea4c4c945920b2ce203540bb81751f563a3496d93c508a211547e19458a6275a643e794db26fa1f243e685b70f964c4c9e4861328261f34af885b70f961e84a168cfb0c4a342c3e89121163a443aa09d4130ec61d7458e9639221d4486b0691210fa555b694c87d12ada1f4c1a39688a21f5a6455a8acd26fa1f2494c89a1234e27bc3e694db0f963c9488791092be2280cb5e93450fa228b44da8e1b273e4ed48dd8db91b5e46cc9d790c9168a4a7c6b59145126e249c5ca85b719ae451caa78b2524f65084803902d20522c1c1a38087189e593a70dd4db2d321f3c3e687cb2be24df43e485b7285a1d3c7338eeca8a7367c313835f00a2514a9bed37d006a5b743e9537d840e593c1a387d2ac9f4a64b4c87cf0fa20d7c1ba91a709025a248388c5704ee09ec74694012c9e43d49be55f1a34e1f440d695f124220d7c70d8481202e081c083935922e250c4b0a957b03e20dd48eb8e8d08663c5c1da8fd72595405e94c87d106be1f2480b96990f9e126c1ba874f234e12040d694bf2be2516c3e8921121c65a5ca985017ad120d1c3e94e1ba5321f441af87191c36469c80b87d29c371f24b959689068e1f4a80bc1ad223157c68d381ad0fa60d1c1748483010e57c48d387d3010e06b410390ecabe31f24af8820f189e405aaf8d6990f9e536c3e6874f1cce52ec3be95f11c35557e3e685b71e813c163e692b51e09401e803955f202951fea3f959ea34f469c1a387d2a34f4a643e891a706be5a249278f1f28f65c6439192990f9a16bcb8f87cb0c4a3d04107835f2d12478c3e49431285a1e841ba924f18ae43944148433054a5c643929161239648dc8ef9157019d51ee78f87cd23c65c7c3e585af0c4a3d043e487d106ea315ca3d92990f9a0d7cb44956d2a5e0f541e98dd123be58dc3e9547b879235cc2e2947aa2c35c7ca158cfb22c13c7e3e6971f0f9616bc78f92990f9a1f448d3835f2d1255b41ba8c5724a218543e49431189210cc21382a52d2e392c73d924d1ba2554c87e4c498fa24944908827706be475c62492f31ba20a8404780ce9e3f18947a051a78fa2315c8d387d11e3e536c94c94bd0f921f34b8f87cb2d321f3c73f943106ea399c73d865d27aa4ad42d794bb2a5e47043e986cb05d2515c7d084b3235e5cf494a91df01d203aca1c4f1fa9b61f34b8f87cb2d321f3c1ba8d4b27aa4ad478f90e50b5e52ec31583c1189235cc6b351a78f9a536cb8f87cb27aa4ad42d794bb0c56469cabb929929b61f342d7971f0f96469c6a493d52d321f3c95a8f1f21ca52f43e494bb0fa2493c93b96871dda126c863912d046a1f4a863d0c725e600d474087d2aaef1cec73d95770936536c3e6971f0f965a643e783750b5e469c6a494bd27aa4ad478f90e52976083c3e891d3041e1f243e691df1ec2315401a81c31ec9474e97991d32cd64c5c6eb82772556) (ReplayFast.packedGroup 6 0xd7c02896d72a871f446e88ca72a8547ee8fd86f92ba14a96a9387cb1d521f443e98df72d9a38eca298f32a0cb4194b5453a39dba36f49d15077aa4e1f2a754cdf71d5241dc24992a4a0ef3aa48fd907701fe3aa49d98c470cce4a6473a941d0e0e1bfc81b903d0fa602d46e88ebb2436522c6e685251a8a398a83bc66720ee3aa483493c71cea507438386ff206e40f475e87d29f6b40dc717921b277541de75487c90fa65734083866722f239d4a0e87071d521bfc81b808720c61f3c3819077010e041ca0e971f20d23af283bc7cb0eca41dc7da94b72482311c9ce8ebd891e313c05a91c31d7939d6333941d0e0e3aa437f8e750f924f1c08283d5188230f461c8d511d521c1c333908d23f64a6495290691f8e34bc7278d8126361f3c73d903d25aa43ac63d81c50d4a377469a90db24aa14842ef87cb0c42452ca7d8d0e9ceb04141ea8d510cce5074754870723f64a6495290691f8e393c6c08e750f9e39ec6fd92d50cfe43546ee553ba32202d4ae9908118e203fca9d91a09f47428c89754079612501a8cbd1971f4530be6178c351b893f967f28d371fcd4bd610780b4a13f427c97a959c99c7338c8fb5399a7324b72b88d71123715bb6b7687d4a39b4a648e655adab5a1f52672cce524c1578eb8f95e2a86750cc93056bbad7647da9e3d3c70fa9381620794e723355cd64f79734acdf3e0c9d0966ea6034a6498051b9936a1f2c8dc8e04a8d34d94b33d0112cce51a47f2cfe51ab5433e17b9678a6034ad48e6569d936e1f2cb8f969c9aef26dc3e5971f13de35da7f2cfe525ea4c02776ceed0fa95b36b6687d49ccf399c3ea5097a5ea425a9b6d2f526d9568e3e686272b46380aa93d5270fa93b1676287d4a5331e843ea56dfadbe1f527e9d2f51fa534de97a8d36accf4bd4b3354ada95a1f52ae8d5d10fa95bd6b7a87d49d5b3ab43ea4c45988a1f52a22d4450fa9414e97a9052ac5b58b43ea5477a5ea51da85ed2f521794f0e9e187d4a04f4bd48134c8199021f52868d0d10fa9550697a95409c634bd47184fb1a5ea3ec291fd2f5247d400697a9000a7934f243ea53a5a5ea4e92720ce410fa94ad695a87d4a2fb45f43ea516ba2d61f528c5d18b0fa9357e6af87d49c2338443ea4e199c321f52623c7230fa9577e36587d4a7cb1e343ea4f018d9a1f528d3c7190fa9536e3c787d49be34bd46f852418e4a1f5275ec48f23494bd63e992f509363af483e9241096612bca6d8347035a5a643e791a70caa3c04043834725ea3af438c907d040e041c8f7949327c93c063e48dff0e9e1f2c8a5811d1e02085491b95df22e6311c74652f58902280ca6d8ebd0e3238a45c287250e461df45ca92f515965a643e791a71e0e2ad494c8a2d168a433c61b8c3d24da3c148f18dff1fde27bc4db8dd7124e24dc8c68d772e06428caae96c7281a57fc9989021268a4424aab951324d63b6a782c7c9219e3c1410381072492119404081c518e645fa782d2f515965a643e791a71e0e2ad494c8a2d1406268c8dd8db91b5e3ffc3e4926d187a30dca6d8ebd0e3238a45c2907d172a1f345a2971f1e265d243e589b51a765c0c31287651e0a3f74a0689272abe37ec49b94d9268a083ca479331160e4424b1493f31db5433e75e871920fa469c3e690cf2e3e478c3e587c90c4a1d94aaf8dfb041e523c3e950cfa9b63af439287230e321df483e92f51596469cb4c8ab50f9e28b486784571c5a37fc70e8fef0f9643944938937228a39cc22f84652532525ca8e83d507a6453410695329ce739cc1e491c102263fa4a1a8c9f21e53fa64db955d1fd245ecb319109268a5a643e791a71e0e5d1497a8acb156a4a6451689ef1b3a36bc7ff94db228a24dc4938ebd0e3238a45c28b95168a4a4caab926b1db63af43bc877d0ef630ec06b8045229a56846cf8f929c5b433c22f81b108ae1194a6d8ebd0e321c94391877d20fa4bd4b4c87cf234e195494c87c91c5a1f241039431280a32541e783d31d1a3fbc6e880452a3a5184a4b95b3215e0b8c1098ecd1b1e0342716c7cb1c5a43d48d58e8ca29b37448a687d2992b1f247399435192a327c6aa9102a80b1f2410383d52a76061c7398c95280a355487750cf93de3af483e96990f9e433c95b810507aa39f487a8c7f2d322ad497a8acb253228b450194db0f9e469c32a8e2d1bae428c9989109136e35dcb81940d268a1f2c7838fed1b5e3ffc75e87191c522e1439287230efa41f45ca8b451fde452c49383c92e5e2c7422890212aae36da867c9ef29b63af438c8e29170a41f45ca92f515965a643e791a70caa3c1c55a9299145a2d148678c3b07a643d471689b71aee36746d78fff258a536cb4c87cf234e195475e907d219e0f4c87a8e2d0f961de43bd9309136e27bc39287230efa4bd45658ab5145a4e7c884926722ea47f2933c9a124ce3fbca549712a73f5a643e791a71e0e2c249f952c59bae5c0ca0693451db62c249eb4dd7936e499a76dcb1d216a529c76d50cf93de280ca6d8ebd0e3238a45c287250e461de43be877b25ea2b2cb4c87cf234e3c1c55a92990f9a28b45a290cf1a8247446eb8cd7040e0834a0e8f930f9626dc4d092c51b3e35dc6ce9267273e249ca5489371b5e5c0c851955722f636ecaf18dd1008a547458e8fff268e442493295a1294e49ac3219043164a523479d95b11fb6)) (q (ReplayFast.packedGroup 6 0x433c174930122f947ae9d08f8323d64fb29f8c7d305ce4fc29a0c7d12e3e4d043e555d1ad321f3aa04d40919021f24ae887d3239a19743309409234e4a6470c954d2d054736a0487cf239a59e4afa51cda8121f348d391cca813502467e92890fa632043e6940905d25aec67e8483010e0d1c3e4874d0e76441c38d92231d3a18949edd3db232d5aee3e4874d23ee5aeca8a86151cfe4cf47a085792d061cf267eccfd0fa65024043936f036206bc66b93eb0fa258843e7919124b133f664087c90fa61f34a0491e30906021c1748347232e3a7466b8cfd0b663a5464087c90fa65024241808705d20d1c8f191971d3a335c67e820f26ce4d343e7924f2b7a5d04396935c9d2b1f4474a9466a8131f4c3e5971f0906021c1a382e9254a3e04a048e9d189e02d4a55892721fe3d0c9b781b1035e4d6c77e54098fa61f2cb8f808709060d1c1748f81254a1f344939409041e180462780b5295643fc7a181b1035e4d6c77e54098fa65024174834719021f243e68d950a6214bca5d95670b66493c74a8cc49b2b1f2cb8f89b7190226848dd89ef1b2a280ca0492a52b4a5a74516940d1fea1f244938fdd1b62428c89792b1168a2c2449b972f2b4e5214b9b9261145a1f2cb8f89b7190226848dd89ef1b2a280ca0492a52b4a503458487c91fba36c4851912f290a5cdc8a2969d1fea4ac43e9808709060d1c1748f81168a4d9c55a975f1dbe36f476e8b95163a3f4c592927b205649bc5995261959649849fa8dbd172a3b747e9902b2d32555a77eca2d0f965c7c4db8c81134246ec4f78d951406502495295a5281a2c243e48fdd1b62428c89793f920425214b9b969d1fea4ac45a287d3228a4fac3e88acb24c23bf498c93f51b7a2e5438d8fef1dba3f4c49b90b2998b4d343e8526fa4de1ba46625409a812197c3e78c2f0dfa3a72617c7cb2e3e1f4c1a78c2f0906021cac8940105d2465aa04cc810f921f343e980870e9a502439d910721ca41f438d92231d3a0d1c17480b1189e02d48758f438fa6120c0438f811e864eea875c7d30f965c7c241808721d6540463d8c852de60f240d881af1aae114c77c8ed71886530a6cac7d319021f243a68d950f9a550437e930a9b2b1cec83e9000aa831f4caa087cf19021f246ca93670fa155063e98c810f9206b424182e92a825a0c9cd4d959dfa41f4800566f8f965c7c4f78d77134236c47c153a1a74259bc7838ffea03b32043e48b09221251a484f901d1b2a5ba47428a02aa8341f4aa0568f96122e54714909ea1fb321422c844f2a0231ec87e4c8199025a3c89387d30f9a515c83d87cb06ea11fca1882e9068e3aa404382071966041c9f8900122fe0e8c2d2862520fe50048138df122d23ec425987a50bda31ccb10919b0bc21f4465c8c931ae61f7c78b96f32bb20f3c2138f6ead1f32043e982e92d1e558c9f8907f1a7941ee3e9847f05d20d1cb8f907b2ac6021c10392a5020e4fc46aa917f270a071469e8c73005e5ab2a2bcc810fa61f34a2b971f0f96347492e820f0b4a4cd4b0293e31d5228b48f19749134646ecb5989b51a765c0ca068fdd0c4a3c4c5018375224e2d1423f8b8516125974a478ef12c6e474473d8ab51aa24fa46fe91b326622b345ca93472212338c84f546996125d7c76f8dbd1dba4a7ca344d1d9a3a32043e982e91a1a42f4898905e9a1b515cb8f87cb0fa21d9464087d31bf6081c1ba948ea4bb5c7c92e87ca9a3b41fc3e94c2b985a30acb8f87cb224e37fc9f587d0a8af32043e982e92d1e558c9f8907f1a794d063e686250eca11fc17491270b4a4d04a2b8fc906ea4e969d28d1d1a1a426cb394ce5970a2c2467293a2990332043e997432d9608ec1a3848f010e3aa488c907d20a2466ca738dd12d0639ecb769376a0a31f4c0439743190245fc1038107091e1f2cb8f81c518e64464b65823b20a23aa28f7cc47248247ba828c7cb20a241f43e5971f068e123c0838207010e5b748cd8ebd29ce3cc4b418e7b029a452c90051198fa65d0cb65823b010e45fc1038ea922321f2c756971f25ad44661a396b50fa2466c62796ed27753ab63e99743040e041c3e58a030f9a5b2c11d83471d5a44643e9848f010e5c7c0e28627189e4dd4a5651198f9632043e997432d9608ec043917f040e041c247971f038a31cc4f78d77136e1f349d99119168a0d1cafa8ab5170a28b47548b09126e524cb55975b21fe35049f195a521465bb4a0693310fa22b2ca1d93471e0e44245ca909ea2331bec83b4c819d5232043e997432d0532066408ea8ae871f4cba1967922324a843e65119a2324dbc74b9436a3df488c83b57438fa60bac1a39743210247bc8fd87d32e86373417587cd2cf242048318ab5091e041c5168b851d52354495b83d51d1e43d46a48dfd2dda1f426a4cd490fa62c747548b090f9635dcb4e90791b5e280c8e696ed2ca2311c3e88acb281a3c1c7ff934527da2d149119076a3f7081c3e980872926560aba1d07f0fa53aa63e995490f9d51a68069468a54b1f4c043848305d20d1c7a1530ba47e41dab93d727261541de83b92a50f923aa43e887d32dda0d1c21b8207010e123c1af80512a865b5a952d2a51d521f443e996ed2e863aa43e887d3254a47ec898848f010e3a741a38e65047a4614755953aae871f3c32f974321ca549c3e587d3091e021c74e83470fa2) (ReplayFast.packedGroup 6 0x4fd455b8ab52bea59e458e87cd2da6280c7ee89ef2dd22e146fb8fa720d22d146c093ed2c1a42d486895b4a24f28b43e68e3115961f2c64089a1237636c4699970314061f24b6989ef214626dc7ee95e31f4652046dc9379254a1f44a048b85224e4a946fb8e3115961f2c64089a1237636c4699970314061f24b6989ef214626dc7ee95e31f4652045848d311b724de494c9409170a4ba48f78b452d1e5ba46725127abea1f3c7838fa7168a5a3ab69d71f2da61f2a952ce3115961f44a048b85190226848dd87c90fa628b49528c810f9228b47188acb0fa250245c289a123762c243e991270cce27bc043900f19a60d1c17495e12d32574471791af156a1d3c7838dff1c3a376c6d78375136e59bc5ca8761124e3ffc7ee940d1c5240046d893d7268a280c851912f22123b749f98dbd201a599c9b291332906449c4f78667145a1f3459994030dce1bb4ada85332e4d520ea418b1d16494a965a295d11e0e37fc1ba87cb136e5a74b8f89ef254a5a648008ab5140636bcad28fff281a4d14b4791091f4726843e48db11fba3e8a718ce312ba2438c71887cf21ca57d436493b30f99439687191ef0f9938c664087c921c638c43e68fa78cbe47bc8734e319c621f2c871865f19021f243a787d3010e0d1c17495e1254a5a647178fa721ce46bc872907d2db232f437a8f511aea58641af80512a3a45cc106917f18e2374491b91c9037606dc08995611ee132f664087c90cbe1f4c873907d0e9e5a641a380872bc246bc7d390e505d2123c65e8e9d29a2586405a8c4f21d63ed47a856d98d0a5b6496a86f51d3938c664087c90e9e438c32f873b1c6232043e490e3224e4fc43e983470e9e197c73b873b20fa37fc247808705d20d7c028951d22fe4dbc0d881af2802335c9f791e7016a43f47a14e31a3de1f328bfc7d319021f248719127010e5024174917f068e123c7188fb1232e0cbc25782031bf2346465d8cb72c3939dea048c810f92438c714865f0e9e1cec83e8b951bfe2b344d091bb224e27bc80787d3091e021c5c28b09136a39dc7c19153068e40043e682e92d32280c5168ab50c4a428c9d0940d268a5c347ee9715221236fc76e8dbd201a599c9b28e012e1e4f3c87191530fa60d1c64087c9224e197c3a7835f27e21cf48728dff091e021c9b781b1035e500466b93ef009a02d487e9542a79f38c47d89197095e12cc58e8203164a4f3c9434e0199021f243e99127091e021c700853327b5454e871865f19021f243a7873b23de1f32672d40927ea3392893d1f7224e454c3ea50e38fa60d1c5a29409170a32044d091bb0f922c24043848f27e2438cafa96cb1f021f3c55a823b2d4a28b4b3487cb136a39dc7928dff290e34ec5668daf20a606b4a008fd514065c0c615820f281a3f7479a89ef189e02d48d993452e264fe487f8c712e1a40845ca93e328d1414eb5290e320a61f4c0439409091e0d1c8718f812d4a57d43e796690f960dd46f88cc3156a28b464087c9134246ec73b89b5290e36bc6ff8acd1a763c9485284b3095e2d145c2970323c650344f791b3268a465c7ee82032e264a0c884968eacd35a945168c810f921f4c3e6834721c6429425984af281257d43e7874f156a021c2478f81168a2e144d091bb16125c7c4f7900f19a636bcb3487d32d4a06c40d793eaacd33464b3494f31cfa323c4db92e329da37fc1ba8acd1be23ffc3d28e292d06439c39e8b950afa16142c1923f1eaa3a947a092ad0b6a49c468d8d172952149ca6b8d111cb152a649b94a9124e45141af8da71b6a5cd4b89972d268a4072b34d40921c657d455a96a5145a32044d091bb2e3e27bc8078cd31b5e1f4cb65823b091e021c1a38f81214a12bc2598d191d5e4744b348f83281a46cc5a28b8516123f74b899629268e38a48ca92b71a02280c9fc9021172a51a28cac7d3068e438c043848f1f024294b5284af2e3e12cc68c96cb1cfa08ec75791d11c522e54a0487d321c65b2c11d95f5156a5a945168c81134246ec4f7900f2cd23e0ca068fdd2e264d1c584962919a636bc8d987c90f9e1d3c8d78347168a2e1480e8acd0caa38743428dd1232a3d3268cd71f19021f243e995f50f9e1d3c043848f068e3e04b65810b020a0ea41cb83a11be23464661820f04063d4c6ba91731e8632e462a95550fbd5a963e696a50f961f4c87196cb0476021c24783471f025bb4a298df71f264dfe627937ead4b32043e496d32812438cafa87cf0fa65b2c11d8c810f920d1cb52968321ce41f404396ed2792083c75e56a58fa6021c0828dd12dae083c9e450e38f9a1f4c1a3940921c61f3c11e9185156e5a9483a91f719022c7417590cf05d24fc42478087168a2e1458492992dda37dc9d99069272242d46238fef2a76285c8c697169fdf26848dd89ef201e28b47f78937124e451467c917b1b6a52e4a2050e38fa65024871808705d60ba41a3835f239a30b484080ff091e035c06a96ed234947366fb95a3239a02d40288cfca39b021c0658d9f1bee3e4cb6b50e38fa60ba464087c90e9e399c17590cf27e2021c1a390e31a7a35141af804d239a083cb6b8e630a4a329a8e6cc8127e21f4c1758d3d239a01341af90cf05d21f243a78e671a8a3a9c87183471c06367caa88ca7019533f666b87ca994f1f4c247808725325bb46538dd11bf23aeca4551cd8fa6))) (q (q (ReplayFast.packedGroup 6 0x1f4413c95d92a9a0bac1739679068e534c1af87cf27a2123c04390971b5e1f2c71d8f490862014462c94c1251647043a795a10a52084c6858ffd1c2e1f52685cd0b0bbe1b6c9008d03197e3a2473787371e9936be0438df719ae5b5a6c4cd89136e1f3c7838a0328a624dcb558db9145a2ad46d796d3091e2e144f7900f2a365c0ca0690a3010e1f3483b8b1d068e45145a289272bfa44bc9a391b3280e410c5ca83731c5238144d092931dbe5d7c7b48b25253e4d949de90f924f6553c5988b331d761ba46be4d89970a1f3483b8b45156a28b4a2989372d565b4c4f7900f2a365c0ca0687cf1e0e280c6dc8daf214637dc66b8347010e313cb6b80dd1b124cc48d99043268e57ac9f18927091e45141b98e05172a5c1c4d083f507e636ec9a790212e8a555c76f929f2a9e4042a8dc9272a35572e3e68df718b650dcae596792c923e04a5d9399041e4dfaa29d4530fa6563c3e780870f9a5d1c297853120ee0d1c8f986271bee462c24793012bf63e4cad196910e9e184cb3c9649189e384c9a9904f1f0234ac7e491af18e232a46a096cd0fa219546af90a6a8a71f4c1a38087260259e4a66558f8f9a37dca5653018f9a4c04ba35579aaf23a14ac78f52aa6b123c04395eb189e350474295349c771f4471d94532d9a1f4a83bd0772a6e47ca8e2c0ff06fe471294ccffd253152b67fe94aca0ef3ff483b4eed9ffa3bb2808cffd20214c067fe93009c833ff4720517d9ffa45f2b66cffd2d9959267fe9648a52f3ff494b4ec59ffa3b1262dcffd253150de7fe9436aa8b3ff4aa253bd9ffa4ef266acffd19a951167fe9444ac5b3ff4b1655cd9ffa5732ad6cffd2b594f267fe93c8acf33ff4b3c57479ffa45f28b5cffd22d5462e7fe918a9abf3ff46af55cb9ffa572aaefcffd2bbd57ee7fe95fa9e033ff47804df79ffa37da80fcffd203d469e7fe91a6a9b73ff4a6d4f3d9ffa3cf2baacffd2ea946ce8d993472e8d3da658e8f6918b64322aa7d54f1f6d5486a908e47216a58a495b9330ae8b2b2c3e887cf156a3c1c88497449afb27bc6be8ed4aebf2ad4584975ead8f27bcb63971122125ae4a194ffda3e61f4c7fe94190fa15a463e6861b1e815606207958101fa5a42658ccb106823b9284bcd75016d3ff67fe87cd212e1f3c329808709064db43e591790f9254dc25b82e9068e5064b5f838528ee40949b7908927c218947dc8e57293e366c86b947d1bba1cc48f44ffd896e0ba41a38ffd06660a041bd9026a12f12dc24182e928ee425c9b787cb0c4a4fdca9b8f32a12f0ba48f9936d096e0e147fe90969caf083c72b54ad8c4e52b2ba3cb1d2e8d5bee3e4971f040e041c3e991f3091e0d1cb7d9479238640c26ffcdff0fa55d16ba28f689bff1f448fb971f0f9637fc3e68e411c061d946fd8347296e5d5494c8625289a49741078dc120fa49046238e792c0a4cd4b1195831d1a209c8378e111e025b7cb0796791a8a47cca15828107f257a469e4dc18f9a37fcb8f87cb24ba5d543128dc1294e4a643e891f70eca4be432a83472d6a4eccb2492e927ca17249a993c31f923d147068f8909f63842a53ce0322f247caba3d747294d52de3e891f72e3e1f2c3b28655296e1f448fb971f0f9637fc3e68e411c061d946fd97552c423d041078347266a123cb1154b787f652dab10d71f0f9a18943e54dff9c061f44b8f87cb1bfe1f348fb83752c4237f473d925d041e523a6ffc7cd2e3e1f2c8fb87d1070a37fc2d28625096e0ba41a3908508fe4e926ffc7d12e3e1d943e54e039c061f443e48dff268247da6ffd71f0f9647dc25b8dfe9c071f343e4971f0f965d5430a86251c053f965848b1d1c8d404680894211c823f945c292f6a3e728b48f987cb2e3e4fc43e99409091e578c71887d11ffe39946408ab7230e30b407f81a9241a57946bc8eeb246a249c3e692a523de2e545a28e292d39461e64087d3068e50247ff823d230a399424780871c621f44b5491872472463c8a78d812b35320671887d1254a32043e4874f0caa3c1c8f987cb2e3e50247ff8b1d1cca28b49f887d3068e578c72e848f010e27bc6bb8acb170a268458487cd1f4e439c7338b4520fa360467c90831d4e4ad4a0e4cf9924e36c467c9209266242d48f5541d8f9a50747cb95d301fe32827ffca2d254a38c43e88c810f921f3c55a8f070caa2e5471487cd1f4e439c5a289272d3b1f347188acb23e65a746d78fff2bc61f2cb8f8e5d13de35dc9529409170a32044d08b091b623e0ca069345213e44249988cf9256a45f28f9ce310fa21f4c64087c91bfe1f3c1a79409047a4a94247918523e6351401882712472463c741914f195a31146c08e19270e335c77451f39c621f4464087c91bfe47dc9f887d3091e021c3e7834f047a413caf192a51b9a3a8c07f91f32791578e9528e3115961f44a048b85190226848dd87c90fa636c469997032da627bc24795e31bfe1f3c55b823d2bea28b458e943b281a542c64087c92da638c43e895e31bfe1f3c95295f52cf228b43e9834f1e4a280c4d089271b6227bc851848f010e4a649a593312dea149c321948b1d765232a85d50b168a596498a832b065a0c8c73d80ff247236a2af1ca03190226844938db10f925b4c4f790a328121f4c24791bb1a665c0c6dc92a51c622b2c58487cb136e3f74af19379224e28b47d194812212) (ReplayFast.packedGroup 5 0x21cae68431276e0474742944526de35baa22cd890f9a5114a5d910b1941455683b8d892e3e47cc9f882790fa60d1c19a91bd091e4f44043811d06e6455484883ab073a0eb48c2957924494b66b658e2f067208ec1cc83a3075e5b04a8792d919420a7c10194bb199a4dbc7138eaf2ac155e696c8203199935be6b79578a37b41dc20091bd298145f63e695cd0a5e45f2b61c7d32e3e5b0aae6d1f306e61f4c8f995cd20ee3624724922705ce3ca41a39535041e4f22724d0771b120d7c13c8e490962021c8d682432d8248dc65882032dad573683b91f3244e59e4ae690771b125d548fb91f3244e0b9cb3c835f2422123c9db93ad2b061f2492895750c2a1e947d285cf1e794eb66c482071f3a4eb4ac1cd89068e3504ac192a90f92367cad652d9a5b23622b61d6c31b11313ea8280b5189e04149dd5077a0ee1f326c4cd8928f226d48f989b718b61f44b7d8e410f921f3c83580812a495bee4da8d892df5316ea3c91f3136a3624b7d87cd1bee41dc62d94370fa659e49135479a8f21f3483b87d3068e2c245168d89134646ec4938db11a665c0ca068a031b723fd47ee8ec51e1a4ac48f989ef21461f241038b451bee316ca1b96792c5a24dc8a293352a9258149138b1d0f9e2ad43e88acb268e548478396c72e8a4e64592929f21fe47446798d6b1fd64accaa2562d9d8a316c3e6962d1ae637dca5694372bbe3c0431387d3010e0d1c6c487c9040e3ccc2988eed091e1f2cae59501282d3c364f78d89134636c43e48a2d1e1a4414b8954799b121f241039479266a1f4aa3ccd890f9247cca3c83470fa551e6103907128f21f4a762d1f31bfe36243e487cd20ee37dc62d82790fa60d1c762835f2592489c787967905d650dc79e8f230926103cac0932d2add36263e991f30f9a41dc1a38df718b6021c6c48cd5286e59e491387d1299a1f3c3ab93991d42592480f94db2c8e46bc6e887cd1bee316c6c494372cf241dc1a38ea12c92591c8d796d313de514ca8d8a2d126e5aac807922728762c24b81940d299a4f5c7f28acb156a4d143e887cf1e0e280c8518b1d228a2d1461c935b256e4cc4884974527e64a7c5928d6b172a390432a89b7253a42ec4d09403124e49ecad894209ba3374484b92f51e8218843148e0d23363d347a9854f22bd5086a1095449d43469c6c453999bee316ca1b96792732469cb2454cd8f9a37dc62d8d89286e59e41a38087299936266c48ea1208a4714b544ea19b1208f43e683471bee1f2c66b8ea12db53626a298d890fa21f3483b8347091e37dc62d82792bb2553483e934f29a65b349e88daf1ba254b411d83f3077536be83b8df718b6)) (q (ReplayFast.packedGroup 4 0x41499d95051d46497ca7c531ba3e60dcc3e9848f263636248f983730fa6123c04383471da608ec1e98f8507de328c9c9531b9bee4c6c1f7950c9bef1f346c48dff0fa637dc1a395351b121f348f987d31d324fc46fb83471f8a544481c94f91a82335c83855358f96335ca9a550d9b1237fc082950d2065497e3e68df724bd37fe6ff91f30f9a57346c487d3091e021c1a393f1276e081c8d4907f1f3a524c69e8dcd2bdd4ede6c493b70fa60d1c043848f0f9a41dc3e5862b0f9256b498096792bbe3e048b5820f189d41de6c491f31f8a1f4c83b8dcd1a8a59e4b8f936f22fa4a6494b571f9b125c7c8f996c30f924fc43e9907705d6530413c8fc51b9a4a6c6ba913720ca1f3c24780870e9e4edc7428d6ea0ef41dc6c491f306e61f343e98fc527e209e485f8347010e38bc96c848f2b9a46f41f9931b2d964dbc0d594bb226e083c99b8c7120615b2e83b8d8923e65b0c3e487d32e3e3f1413c90bf07e641943e7874f06e60d1c19c83572d964b64a69848f27a2021c647810b07425b04a879197053e125c10795032d9e3d52647c087191e57ca96cd0771b125c7c8f996c30f921f343e9848f27a2021c1a395cd04f24b648aa8d8923e609e4b6187c90f9a1f4cb8f93f1237a3f146e6929b1aea0bac89b9679234e41943e78757091e) (ReplayFast.packedGroup 0 0xf9a1f4c1a3931b273237dc6ff8d8923e61f4c24793f1010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840009000000080040010000000000000a00840000004200000a4000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840009000000080040010000000000000a00840000004200000a4000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840009000000080040010000000000000a00840000004200000a4000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 31, 53, 58, 86, 91, 101, 103, 156, 170, 183, 212, 215, 230, 235, 250] 0x4000840009000000080040010000000000000a00840000004200000a4000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)

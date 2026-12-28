import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da3ac568ab)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61b435863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63b47586b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xc758723e)) (leaf 0x1121bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x19224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb6d66234)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd65a5348)) (leaf 0x3883906a0c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de344678c7)) (.fork (leaf 0xce19431843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x10b139) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc6d8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3282d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xced96242)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e234467891)) (.fork (leaf 0xd219c32849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c460881)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d42a835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c440871)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdd5b324a)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10aa13) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10e1f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1a233c668cb)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635c69853)) (.fork (leaf 0x1d61ec3584b) (leaf 0x130830))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12222408809)) (.fork (leaf 0x1101a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcad8e240)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1c2344678cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4c821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbbd702de)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021c436851) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c4568a9) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12581a)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1a432845) (leaf 0x12a824))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa3144a855)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x106605262))) (.fork (.fork (leaf 0xca15424845) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd2d9e33a)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e234466891)) (.fork (leaf 0x1d21a433829) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x5b036)) (.fork (leaf 0x15629c51883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea39452865)) (.fork (leaf 0x13e2444788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc357f2fc)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b23544c859)) (.fork (leaf 0x10c177) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe05b924c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d633c6588b)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10714b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11620c05803)) (.fork (leaf 0x1131a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba15422815) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c23827) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1161b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba15426845)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd85a9248)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 4 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be3446784f)) (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x112a23)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13a2540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21c434867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x87)) (.fork (leaf 0x10e1a1) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11e80c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1e638c698b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x143856))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842f821) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43a83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1b235c6a8d3)) (leaf 0x17e2dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b435865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a228448889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121892)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1c2344678c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2444688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d432835) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822c456831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdc5b124a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xb4d62234)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c4568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd4da2246)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10413f) (leaf 0x6b056)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13e23c4580f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x11f80e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43b839) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee35c5b897)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12781e)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(filled h 42 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e635469893)) (.fork (leaf 0x1d61b43584b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x11518f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19226444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb7d68236)) (leaf 0x10e1b9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124898)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c6384f)) (.fork (leaf 0xd619431843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3783f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc728e3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b23544a855)) (.fork (leaf 0xe21b43284d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122814)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21a433865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x85)) (.fork (leaf 0x1c22844e821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13e2744d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12689c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021842f859) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1111f5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de3ac678cb)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61ac2582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x15222414809)) (.fork (leaf 0x1131a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224446889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcbd9031e)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844f891) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x116a2b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126e46274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbcd722e2)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021c428831) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b454831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdbdb024a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6588f)) (.fork (leaf 0xda19422825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11a804)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0x107607262))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15a29416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x123896)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233448851)) (.fork (leaf 0xf21a432849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6704e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc4581300)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2dc4f897)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0x10615f) (leaf 0x128820))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1da394668c5)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x14620c11803)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xce18c23827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f89d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb9d6c236)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1de1bc2782f) (leaf 0x133836))) (.fork (.fork (leaf 0x101147) (leaf 0xea1942a845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1161ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd95ab248)) (leaf 0x10d1c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3446784f)) (.fork (leaf 0x1ca19431845) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043c841) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ea35462895)) (.fork (leaf 0xda1942682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2744a893) (leaf 0x140850))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd1d9c244)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c234466891)) (.fork (leaf 0x1d21e434867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x4f01e)) (.fork (leaf 0x16629451883) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39471865)) (.fork (leaf 0x19a2744680d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x105177) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021842c821) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b435865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xcdd94242)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a433865) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844e899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11d88a)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432855) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20238440861)) (.fork (leaf 0x1622b448831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1b22644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb224a)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de33c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb5d64234)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1b235c698c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x107145) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd5da4246)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1da3ac718cb)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x103153) (leaf 0xc658523e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da394568a5)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe25bd24e)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c658c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x11218f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11b806)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1bc3384f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x141852))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x124818)) (leaf 0x10f1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c6388f)) (.fork (leaf 0xce19431823) (leaf 0x129822))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1da3ac728e3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3646a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a452889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xcf597242)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e234467851)) (.fork (leaf 0xd219c32829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x5)) (.fork (leaf 0x1822844e821) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc05792f0)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b859)) (.fork (leaf 0xea1942a835) (leaf 0x134838))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023e440879)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12681c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10c15f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x10f1f5)) (.fork (leaf 0x17a2844e88d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x102a03) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1da3ac668cb)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1111a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcb58f240)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1e2344678cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023fc778df)) (.fork (leaf 0x1822844f891) (leaf 0x15b6af55c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19626c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbc5712e0)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021c434831) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdb5af24a)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1a432825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10a16d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xca15426845) (leaf 0xda19416825)) (.fork (leaf 0x1d62b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a25449815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x123816)) (leaf 0x19a31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e234466851)) (.fork (leaf 0xe21a432849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x6604c)) (.fork (leaf 0x1c629c51883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2444788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc3d802fe)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc598a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe05b9370)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c6584b)) (.fork (leaf 0x10415f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ba354668c5)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61ec35863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x120890)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x1822844f89d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be35c6785f)) (.fork (leaf 0x13623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb956b236)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xda19426845)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de3446788f)) (.fork (leaf 0xd619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043c861) (leaf 0x138840))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb155b2b4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43282d) (leaf 0x105603262))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1541a815)) (.fork (leaf 0x1762b4558a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd159b244)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233464851)) (.fork (leaf 0xf21a433849) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x4e01c)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2744680d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11e88c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23646b859)) (.fork (leaf 0x104177) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021842c851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f43685d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21b43584d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcd593242)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2444688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11d80a)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1722644a889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b1360)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de33c6388f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x112a23) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xb5563234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x102145) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b45588d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd55a3246)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x79072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x101153) (leaf 0x11f88e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x14227c4e89b)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12789e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x11718f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc8589310)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1a433847) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14227c4e899) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb8569236)) (leaf 0x1141b9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde19c2782f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd7da8248)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xd619431823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63cc758e3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21b43282d) (leaf 0x131832))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba1540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2644a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21a433849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc157b2f4)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f63cc698b3)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdedb624c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1141f5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43d83d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1f63ac6d8cb)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x19222424809)) (.fork (leaf 0x1161a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x121812)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1a233c66851)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x13a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbd5732e4)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822c456891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdbdb035e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ca19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e27c4b81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c237c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb4561234)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd45a1246)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21a432829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x6a054)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc4d82302)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43b859) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c4f897)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x10815f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1be35c678c7)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e635c69893)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x18620c21803)) (.fork (leaf 0x10d1a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xca58d240)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1a233c668c9)) (.fork (leaf 0xee19c23827) (leaf 0x12c828))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4e821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15623c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba56d236)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x108a0f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x107147) (leaf 0xde19c27847)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a233c4784f)) (.fork (leaf 0xea1b434865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea35462855)) (.fork (leaf 0x1da1b43284d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd259d338)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c234466851)) (.fork (leaf 0x1d21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x5702e)) (.fork (leaf 0x1c629451883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f23c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235464859)) (.fork (leaf 0x106a0b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdfdb836e)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c658c7)) (.fork (leaf 0xd619c32863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1378be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b235462855)) (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13625449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xce595242)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c234467851)) (.fork (leaf 0xf21a433865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbf57723a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd219c32863)) (.fork (leaf 0x1e22c456831) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1722844c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdcdb2362)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e31c4784f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc758db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb6565234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xde1ac3382f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x109145) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da394668ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd5da4346)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3182b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc6d8623e)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x17a2ec568ab)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94c071447f90aa213c15c447d94e6159c42a881688ef189c5354475925a24ec543447391ae236c15c446d8c5629aa234c84914e9113e1ba83730541111e04e80de88670bbc1bc442f869e0d5415a441d9dc63bca1adc35b1a89106e1ad8d4288330d6c6a0441786b634fa20ac35b1a790b6616c8c5a88230b6462c440785b2315a202c2d918a9100e16c8c5286170c2c62644018616312a1ffc30b18910ff61858c4687f30c2c6224311862230ba1fbc31118590fce1888c2a87cf0c4461443dd8622309a1e9c00b183d0c5e18b8bcc879f0c5c5e543b7862e2f221d6c317178d0b8e1718bac861b0c345ce43ab861a2e6a187c30f171d0b7e1878b8c85b72dfc16d82df16e10ea616d8b6c870729a43e5438194ca1f021beca690d190dee53485808597299c165405394c6014a027ca63009d0de61eb83c486d3194c32a8a86811b0234150435b9a72000469d41bb837629ba1acc96712d20a8a196ca730652019c19843238d962ba43644321974a2e9c055431198460afc612430b9882310c0abc15714dd0b966188ab518650b8662e8c5f05bb062453742d9989e0b0c62842d7981e30345f18aaf17c9002e0058c0917f1002e1908323062e2f3c18a8bc106222ec41868ba306160b6416e82e105ca0b5c0058ef11dde2cca005c00b16810b5e16b8b4e85cb0b945ac42e185c22d9a16ec2dd16ed0b6616c8b8686170c2c5ca432397a22f82190c317062a0b8c5fa8bf717c62f945e88bdd179a2efc5d68ba515522e9a16dc2db16b60aec5ae42db85b62d7a18bcbc305822f1218ac2e306222eba171c315062e0b8c16f82db17022e0c5bd8b6f16e22dac5af814516b90c5e1878b90862b0c345cf431186220c3c1858b9286230c345d0430f9712000c5c5430d972e0af45cc430b85b20b8c5c242d985ba0b645ba42dd85c20b745b242e185ca0b845ab42e585ca0c2c7778eed16610c2e0058b3e85cb0b5c5a642e385b20b7c5b942d985ba0b645b142dd85c20b745aa42e185c20b8c7768eeb165d0b8e0058b3c85c30b5c5a542df85b20b6c5b042d985ba0b645a942dd85ba0b7c7758ee916590b7e0058b3a85bb0b5c5a442db85b22d4416d82dd1dce3b9459442dd80162cda16dc2d716890b6616c82db1dd23b9c59542db80162ce216ccb4705af299c5a1400b94c62cd2004c00915ce002a16ac00915ca002a169c00915c6002a168c00915c2002a166c00915ba002a003c009158e002a002c005152e001a161c005152a001a160c0051526001a001c0051522001a000c001151e000a15fc001151a000a15ec0011516000a15dc0011512000a15cca6914ca2a0a15aca6714c62a02151ca6514d229fa150ca6314ce29f214ec00b14c2002214dc00b14be002214cc00b14ba002214bc00b14b6002214aca5500150a4e527800a85232934005428f9462002a146ca2f00150a2e516800a851328ac005428793ae002a142c9d300150a0e4ab800a85031f9c003427f8fc6001a13ec7df000d09e63ee800684ef1f6c00342758fb2001a139c7d7000d09c63ea800684d71e9c00142698f4a000a133c7a10005095e3cf8002845f1e7400142278f32002a0fec797001507ee3c9800a83ef1a9400341f58d42001a0f6c69f000d07ae34e800683ab1a6c00341cf8d32001a0e5c673000506e63388002836f19b400141b18cd6000a0d6c5e3000d069e2f080068343177c003419f8bba001a0cec5d9000d06662eb8006832f175400341918b42000a0c1c59b000d05fe2cc800682ef165c003416b8b2a001a0b4c593000d059e2c8800682cb163c00341638b1a001a0b0c58b000d057e2c4800682bb154c001415b8aa2000a0acc54b000505162a480028283001c2a38004827f001c2a28004827b001c2a180048277001c2a080048243001c29f8004823f001c29e8004823b000c29c80008237000c29b80008233000c29a8000822f000c2998000822b000c29880008227000c297800082230024295800a821f149c004410d8a4a0022085c523001104262908008820f147c00441058a360022081c4fd0011040627c800881ff13dc00440fd89ea002207dc4f3001103e626a800881ef107400440f588360022079c419001103c620b800881df105400440ed85c60012075c2e10009037616f800481b70b7400240d985b6001206ac2d90009034e16b800481a30b5400240cf85a60012066c2d10009032e14d800081930a4c00040c7851a0002062c28b0001030e1428008817709fc00440b984fa002205bc16b000902c60b38004815f059400240ad82c60012054c161000902660ae80048127056c002409182b20012047c1410001023609f8000811704ec000408781aa0012042c0d30009020e06880048103033c002407f8196001203ec0c9000901ee063800480f3031400240778186001203ac093000101c6046800080df021c002406b810a0012034c0830009019e040800480c701fc002406180fa001202dc07b0009016603c8004806701dc002403180ea0012017c033000100b60188000805700b4000402980560002013c029000100960028027000d008e0028025000d00860028023000d007e0028021000d0076002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa401382bb0a6613343b9877b14e214342a7851104de1fbc2958a730fde1dec3b98a6f123e152430486150b9218fc1ac85d9135226844e389c5138620ac35c86bf03822a1c29e881702ae1ce412b86a9051627d2295c5450bb2172414444cd94da14cc03180390052009c01e8a6f039e1644538854f04de14ac2e78a7884d729e4266853b14e2173c51185bb04de152429c8a7914e609ac3fb88c7045e204a29cc5350a721c6a29dca6f039e164453885cf14461c7413785ba899b29e453a8a6f0b3229ac53885cf1446143452185bb04de14fc1bd85830a761a4c2b9888d0a5a14d435689690e36269c0ab84cd03810a262a982888a8b29cc3f78545102a214429e8a6f12ce09ac4d489a113ea271c4e286b90d7e070429381570e720a2c35445df8f661776271838c8a6700dc535803b0b3229bc270803900c600f40018029004e0aec2998a710a1a153c288826f0bb6154c2a482888a67166429945db94e61fbc2e185c90afe176615183590d5a26822ebc73d150d15fe2bf8a7289c3138453d45d5919629e22d0c7f710250d161a28a748a5f325c656451f929229e2270c03b14e626e429780670056009c27d8063007200a4013803714d600f428f8a7114da13842ea85cf14f1138601e803b005600dc539852f005229c453684e10f1e16822eaca7114de17540e785910a5609bc2dd45d58ed61df4121878f0aa5147e013852f14da00ac01b8a6b0076019c01e8003005229c428f876b0efa090c3c785a08ba7170c39045538c1e18142a985d195de19122d0ca71004e14bc5368067000600ac15d8a790b9e168427d451f94d629cc28f8523033e29e42cf85cf144623344a484fa8b7f234457b88ca8a5f14bc53d45bd8b2a0ae20dbc191036e0a8a135ca7304ae09ac40945b991a22be4467453d943614f2297c03b14e626e403180390052009c01b803d0076000c15d852f0b7229b22ddca6f038a2ae40df45b98b3229bc5388a6b14f2288c2e785b90efa090412181e50f1e1c842a4871b0a7e055c0f581c10b76154428b850904fa14da2ddc4c714e916e65388a790b9e288c53785b9039e1644295871f04de1bdc11f45b98b3229bc29985b904de165a2dcca7114f2173c2cc8a6b0b7229c4511888d0a5a14d4292871a8b7315cc349853b0b060dec29f457394e229e45118275119a0ae40d6852b0e42055c379837c8a6729c453c85cf0ae61e3c29985b90a5a14960dc85248b7329c453c8a2304ea233446382b90f8e06b429a87208a5f29c4378803714d600e43b5803d00060aec53c8a2314da16642f487870b9e16e438d86410c8e0ae413a852f0a5916e653881cf0b221c8a2d8c67d0ce90b4674e82d11d3d16ae1e38adb0785168e6e88de48b43168c2d0459b9c760b3471e45939d7a166a294c59314e5141e5398815109e14a428345a994e21fbc4dc853f0aa620ac4d483590b5a169c23f84e3039e081c39d852a859f133c16745a394f224e41e183c715b5168653c85210b3f222444883c28a831504763459b8a823b122ccc94f14f1165e1218ac5047d1656539827104e620422c9c835105620522a9c6050c1e19020f6c6c703da1b1228bc55314e5067e0cf85168b2307dc0fa86c28a2f145c15c453394e229e429986f30975163e2f285a48b1b1ab4296458b94ea13041a345899256245c1e2451794e6145c13f88108b030e4456683928a2f067c28b457f857211fc3f587ad102d15f64d28b27134515ce53781c5157206fa232ce6f08ca39c22abceb109ca3aca2a9c823106220522a8ca7310262c4440845419d820b4c761428994d629b4291877b0ee629cc2868a6f1372290c3f7826f0a8a204c40a885104f20a244d4882b104e14fa144ca7114d60aec006896706b214d42f282890c52169432389e30a8114e60f587208a4329e45388a230a42233413a853889c31384535453f8a7e29b2299ca7114f214b45118532839f073c0ea86c28a9f29bc0e28ab9037d15364dc87ef0d62268a2a5c6fb0df20a8a296c88f0a59152653686090c2a19022a3ca3b14ad15165398853137a20522a1ca7114f2222425d8a2304ea150639081eb057114fe31d8afb0c790a26538852b0e360a2429eca21150d14e629a84bb0e4207ac29bc1ad057114d637a86f30545148e2918a6a8a671c6c46386f50de61f1c15140bf8bde188a00dc01b017d14c653781bf15720712297c6ab0a4b06c436244e18a3e14943b584e08a5b223415141c5838a29ba295ca710e4a2c2438e4529834207d415c452790a2214c543452594d6090c536877d0a47188c57d86208a4329e446387c709f5147e4958917078d069e0d382b88a37286450f8a868a3310fc56684408a2f09f415c450994f2233c58f88c88a0f29cc361881503ee11fa281c8950dea17bc2d244ff91260a8a27ec7ef134513ee53a8349159e0d121a4c34914e913e63788a7a89ef0b4c27f44f594e2174c53c44f38ed61ac426a44e189c229ac53683c70bd224ac31144eb8f5e204a270ca6b122e17d431144d58ad226e436244d385d60b9c15044d194ea0ae423f87c51095132e21d8443015e118415a4275918e09d446644bb94e2288c38d44b7857e1ba433d867489671b4436b847289630afc33d86ad0ce906fe0df8a6e894728dc50189c114a1126e5048a0d0719123e53d89f3164227ba241ca6b014e) (ReplayFast.packedGroup 6 0xea61d48407061e30e41ff43a985c23192190c321080a0ff41f38c3686430b8463142df875a181419083ab05be0ea431b456b8ad6013453545998b3229b22c1c3d309fe0a8c2bb85828f0726e427e4143857e108c0a381428cc3281c330476f8576160a2d8c2bf0b610a7e00082a908420a7a2a3c2bf030205540a140098012151a3b1c2bd0b1d1d5e5118a708a070af4281462594d61894579846c8ea7090455f824482db0b0c23181530392052c0b6427584ea29e206bc2c101ad1c8e3918a708e3f1c7c53847218e4229c238ec71d14e11d4600087aa8e9f00143f4474b908a29d228ec2d50a39038e0718a6a8c47188c53546218c4229aa39ec62514d51cde4678a788e4b232453c471b91a229e21bec15706f902d627a8a67016902ce27a8a6701651c66000829e8b3b000c2ce4717903629ca38ac81914e51c4e4268a748df7212c53a46f9908e29d237bc2bf0285025615e809481cf039c53540df81be29aa070c0e114d503960728a6a86530ca45394035857600d20e0c1c114dd0c9e1938a728db70b0c0b641bd837a29ba044c003011119d615f867486870d0c53a4331866229ca197c32f14e50cae1958a728d7f204453946b9902629ca354c2d514a11a9e40b8a7286970d2c53a4341868229d2352c8cd14f11a8e4638a788d4327bc53d469f93e629ea34ec00914ad190e4f58a7a8c8327d453d463f93e229ea31ec9ed14f518ee3208a6c8b4b0af42d2456f8c7629b2235c64314d9119e31e8a6c87e718fc53643b788ce11ac542404d809a15bc539430f87e60edc60b8c1905ae2fe45ff8be917a20c3a1dbc3b70d3a1a7c1db8bd1061e2fac5e983ad0c0a0c841d582df0c6e0ea45b48a9d16d51a7e1db8be517d22f44187469d97c62fa45e8830e8d3737fc1458e00884f109c1504699934e2c4c4cf46378c6e2df22abc5571d6d1a4e2ab8eb4876f0edc602432186422ea2302c605176d1a4640a8a728987078c300420b840e2adc10544b9898612e4542468d9b5a0d5c6d74601857a0dd4300468999c61cc46724381856e08bc13883808d0f37fc46e8e008d0b338c39b8ce48ce729cc19480d5065519c622783db079519be68f83471a3919b66d688571b5d19ae38d8a708cd30acc1c6457b8af629b2333c9b30b51199653a884b08ae1f2453c41c3838629ba331ca0313fa2a1a2d9c5b30b5a29ac1ed80de8cc32834159843a8cbf0acc271843a8cbb236446a8a868cab0abc230843e8ca70f441fa83cc8c8b29c42e784ba8c731ff42aac56110250f4e35686b305450d1e538878f14d90c5612c8240862305f4120430b868e29d2172c6b50d6e0a8a171c2bb0aa90b2e53987ef1362206a069ca7514f2116422880d30f920b2a047c08f01960a8216ccdad06ce36ba005c2e50c720b64185830d187e0c440058bd105c62f641e982d717d9002e1e982d7062a2fc4603800b184118e61708c6885cb31ec63c863905ca31aa31cc30d1876100420883f785c2319a186c3f70c720edc603830d062a2fca31ccc1d076e300c5fc43b7861a2fbc5e8830f85b62f52186c2db05c62f6a16dc3b70c721914186830f0c6e0b6a322c321175518e63028bb88c6f18dc5368b790af62dea31bca7514de2dec0398b788c6b34ac0038d2c8c6735940028d668c6335cc3188d7305e635d2318ca730c6235cc17f8d748c6329d43f98d748c5b29b471785991c6118ae74481911d150f3e76982d51da90c5e76d80091db90c561718bdf062e181418a8bbc85c70f3c315832105c518ae3028bba8c5329e43148d590592355a314ca751aae1f246ac4627883e132a30bc1530392070a307cce3043a3392303ca7b0a6a00e44f54605976613d45da4603981a303c330865f0571180604f80948beb29ec4f989f5112614d22f9ca730ad2245c2a845ef85720b0415a45e394f6281c37289f28bc329cc40a881b0ace09c415c45db8e5a1cac23f45d9938626bc4d245a9934e2c544d045918b6a1c4a2c1c5e70aba15522b9c9550fa1154e2f285e70545153e3f789b113490dbe1b7885714e515165388a6d0b8618f40d087208a770dc41b582b48a7329ec4f58b1b13e514c615e8531012e0252298c07700f60812295c95f12c20a8a0cbca6d0c7e065c290c64905710cb65398331065a110c21d80eb015e0ad2283c62914d513fe4018809054513862308463056912be53a834b0b3229b2144c86b10ea0ae20cbca6d0c7e065c31d426f813202dc22b42578ed61dbc53583eb0447029c06f4191895e26ec53940679136375201ec6db0dae2a1a01dc6d90dbe2a1a01cc89509fd00de53d825700ce00ac01384fb005200dc535803914de0aec013802b000600f403180670076138412b8a6d0a560644538877b0ee6290c53989b9003a14c43f7826f0a42088c2ed85c90a8a1762111c28914d5064627d8a4314e626e45358a6f0a621fbc1378a71044608c42908523102a14e441389a906b217942e481910b4e189423f8507039e1c9229cc0ab14e61fbc4dc881514e216a42e78a788a6717ac482452194e224ac48b83cb14f222444a485cf0a4114ae28684e0899b1ce43998a8684af00ec53989b904ad0a2e47688e7057109ae3fb89671341095e536859909c200e401d803714d6018c01e80030052009c15d8a6f04d629bc536859909c200ec539803714d6018c01e8003003a))) (q (q (ReplayFast.packedGroup 6 0x90a484ca7b14ea29e45388a23121629ec53c89089217242c53649159baa377244bce6308ca1f947338e75112d244e6a382b71a9123264648a78921729c453c85cf129209d435285370e41242653888fb14d90fc671183f11c49241e2e386a5035a1c820bfc45f02fd093e12e824f150919de33b867491f7288c2e7864503d61c8247bc63f164e1a82468c72911a123c6576871491df303c6068127824e04b415a48e98cea0a8a295c52b0a9d234e15c84730f8a234a468c72f150d233e6fb8e0a9033382c70d416780da20620afc16702be119a464c8c9119b11cc35248cb94ea11fc15c87c50e25232653c8af90b8e1c6a463c3db0789230e3dc86a682d31b140b486ca91770f4c4d048b99cb6399c73a48b78b9e29b245ac18714dd22ce1d082b4914f3a4c2648e94912f1e8c31685410f4a0fdc2c98410876f0edc15a417f88ba2a120b2c16502fe119a43fc72d057121f61368a8490e30f2456a83c490db330466b486b94e6159c433486993721a42433c9b910c71a4458586a685030a0439b41a794f229b42e786a504ea069c31d485f8e5a1c82165ca7308fe0ae43dc82ca90b71cb42e387208e3729e423982b90f8a1c6a42cc5ad0b49215e1ed83c8909b159c34881830d8d156e2ad82e282d71ae40b58716909715943248506909329b432385c50c75211e2e585a4896b12d424b47398ece20d43b0473388fe1ce439948458abe0b8a41ac6af0d560a8a418c56105c520ae211842105410cbe01f8222865725ac53d41a186562b2c19741998332068431d482994d616dc3238476904f1ec43a848238ece13963588760884f139431f4425884a109a111ca6b04be088a40fc14f095a0acc32f8adf0871206e1538718903300fc0b98034902f1e1c538481594d6097c04d80de902707240e682b49023029c1c6480b94e60acc25683288fff1ac43fac9b90b5119a6272844f07ae19a2333c6b10ccd062e020818b00691f3e181830505411eae4b1896505451cce293873308fd1e864b1879f8f8e1d42251c3ed123229ca1abc86b06ae29ca16ac91505aa1ddc251479d94d6039c55380e08f37028c07144179c96389c20b47999c0638523cbcdd91be91e566ec8dee8f2736cc6e443ab875636723c8cd871b3918d66c38da28c6318d4318478f99d233f23c5cce91a05100e2018cd28e8b32f46694695997a33621fcc3f919590b861708c888cdf31bc644463385c2320a315cc6f190518a631487a11c0918a62f7879f1be117be2f7879d1bb517be20a879b1b9510561fe866f1b690ff61d586331b3d0eae2f783ab07fa10546a745ef8c5236221d5c5ef07561e6468a45ef8b1e1e5c67f458f88121e54675440988061e4c66a440388061e3c65f440387f21e2c65743f987ba100c64c43dd85c20fe464242e187ba0b8463843718b3210221b5c37110ba21941b585ee8b0f223c2d682bd0dd6172c2c745858f22161a2abc9550b0914564e586948a2728a450a44ef94961f3a276ca491421133e5248744844309ec1104057899e015a184c4cf0611107627784ec8817145420541378a2a04da09ac51302690b6e16d87aa86430b6c5ff83210c5630521eec2db07ba107460042d185a2155a3d3c2d10f4d1e8e3d187a68fd339ac73d47e79cda39e23f2ce6b1cf11f8e7288e608fc3394472f47df9c3e106a3eecdfd1c211f6e6fd8e108fb337f470747d79bf6383a3eacdd11bcd1f466d48dbe8f9b36ac6df47cb9b5637023e0c4071b250d6e684835a8f7f342c1ad47bb99be33d23dbcce119ed1ece65a8cc88017002c65247ad8016328a3d5cbff07b90b6e3d582db17ad1eae5e98bea862f3b2c18b44119d920c5a200cecb1d9d0fde7648ece861b0c3464643a9861a322a005c30d0016323a187c3a918e50c363d583f708221004187830d18791eae1d48c768f530ea463a43179d9a0c5a2a0cebf0a81155e75785568f4f3ab42ab46939d561a4a3d2cea90d250b4674382d08f473a1416846379d0618da316ce810c6d181673f8604883738b420d44199c5610622cdce290b3618b471a459b8b3639023d0cded0f3f375c3cecdc70f3736c4337cd9b0c6718a46c244079aaa101a202cd5308090ffe6a883fe8c6335341fe4629882a18c43198d4b0c52356a319c6331ad118c63188d7686b7346c1ad43e79a320f9a1d6cd17075918d668983aa882b1e6420a86351a2219bc69046358c6a34ba3ccccfb0f2f339c3caccd10f2732ec3c7ccab0f173254201cc8107f30b8463643dd98260c82170c62b05c2100c1fc8c3518220f72170c2e118c118ae5fe841d97a62f9a16fcb6b05bd0f3e5b482de862f107418b83cf1db10c5e18b8ee0883b107431583cf1dad18ae18b8ede85a30b4474d862b1d210b461688ea48c6f18dc74c862b1d1d18de1688ea28c0b181474b862b1d1918161688ea08837106c3168e388837166c7224419883218b471b44198b36390a20bc4170c5a38ca20bc59b1c7d101e20384170c52358a20bc6331ae1101e3188d7e880b101420386291ac1101e3198d6e880b18c46be43ff87fe10143148d5e880b18cc6b643ff8c6235ea1fec3fd07fe18a46ae43ff8c6635aa1fec6311af10d6e1ad83fd0cde34a21fec6351a6d0f9e20d83e70cde349a1f3c6351a690eb620c83ad0cde34921d6c6351a650eae20b83ab0cde348a1d5c6351a61) (ReplayFast.packedGroup 6 0x29b240cc5cf14f10db66fb881908310d966d683651b5d0d866d78dad06c20db43f9ca750cda29ca1b7cdad15b236ba1b2c36f06ca29d23ccc799082d1b8e488890485ff1b8c2e6885882f305e40bd82a081cb039453542f385fe0bcc53a87f314e52a960bf812502561382550c5690efa1b1254fc0dd05692a765388ccd0d12335c6764a178ad2285a45cc62d14a622e230bc61714dd2a6e0228a99839a06aa54bca2314e12a5653583db065e29aa549ca7102c224240d34887910e222c1514a9199c633943428741150d2a3e15382e712fd2a3602083288c4f138c158862692c712744b14a8b99e6333466b4a8194d61dd45404a89806a0a82541c955123a0ae2540ca6b122e15a439e4a6792121c8429b85d489ef299c27b4a7f94a6396a53ec4a3121a0e4253bc7870cd525d64ba8a6980060ad2533c8dd14f129960a4820294c3097c1014063937226aa018c0630062070252fc4a3121a0e32391c3470e452976052839094b7365c53a8db71b7219b46c1879094b30f6c1bb887082d71c5c0b5827f057125ce2fc8846896b14344b94499893212d2290c6470a4115ee159849a87e729b41f98af508d502b610180ad040d0cc653982ad066101ce039857b14e91f26041807f04010b263e482c914e9295e16b8bf893c7113c46346af8bf61abc2bb8830912f29bc0a981c903810ede16182b88127114422d8093076d1f7e48f8929150d0f3e1e7889687e30fc43ef441793c60fc420b4605879e18122cdc3f10b351ea645387a88c63244c31843ff92260ffa202c91308091f0648987c08753229c1d4430f914e0c3a170c2df114e0b82186c8a7061917be16f8913114e17bc6f743fd914e244c16f83fc87570b7c45389130755100e45382df0805102645382df0811105616f88a7122610546e4463385be229c319458f85be229c2c78cfc87bb229c16f83dc85af229c16f82d68f67002c3d947a3879e1e8a168c3cf05a11e9e1e787a68c6f0f3c31b462d879e18b23f1c9e30fc51f864f187e088330fc420c441b87e2388420d4a5593c63932529c9e31c9d17b62f685f105451aa649486a894a317b42f88358949f0ad427082b1087929360c08185054106360c6818f0541292e24a8e7c81cb039454c80e29493036415a436b9b5a0dac6d74a4594d60f7c521c04101bd28f65398041034128e6671821b19c928de2888a410ea528ce17682f1054128c605384e3071528be53d86f11446190a516c5c70ba928ae129875294530f6c2c04a21981e193c6064a1f8a1a10ca50bc7750d890fe616f88a718fe0fe250ac95d147e1902508c35106a62a12506c807141724e448249f5885e0b141a5493b927629e22acc5710ab20b8a4f9c14f13e52486271892093e7012c25681aa93e31a346d089ef9b02362a36cc6d9192127b66db8db90d1a36043c8471d8e3a2c0c33542db8f0e1bbc16d49df937222ea3d6c5110a71002e45387ad13da31f44f589df001527b61d4800a93d7241c63549e39c8e0cac72448a79862054461943cf914e29ba16fc2df0ad60f3a1f8ce251c460fc41f6c3ed14d5277e187830c93b717e42e485a484f329cc2b0863904f21a424ecc17d0e6f12f424b416382f6058a02fc27304fe1cda01bc05f006e00d24bbc27d04e21cda4bac97712ea0ae24ebc187031226824eaca6b065e04e24e9ca6d13a317e42fe82a2939f09fc139872490b7216c538428194f6222442f417785460f4c33d816882c700fc01a415982c605dc233414582b205142b741618c7605842b7427784ee0a0242fca7b144623da425ca6b0c9215944258af10e79170e53885c310bd212e4258a6a832f29b415c8575032d273653686470b8618ea02ec03700ba00d24e5c4bf092d27263b98526820b10f421d810502fd271e2e48762938329ac3ba85690a4526f64ce89970c8526ee53989bb0d2126b62b489b907a607b24c8c2ab12fd261634882790d7125fe1638718925709fc13985d487db24ac1f68a7292fb29b42ba89508087010c01a4979874e0ad24a8ca6d0b9e14fa49bc95106d224dc01e859c92e709640be824292db15d453648c394e611fc46182b892d729cc23f82b90f721c5a478c8f10e2d25961ae82b492c712645424009943e00224b0ca791446173c35140c784a6031a4adc4651ce9031e063875314dd2486053892092b33994739495799220774649495599c61cec672495398fe18aa2e9c4a909bb137428e432194e211fc2ed85d285b7172433542d785b60b5c190494f809a15a406f494b85e20bb409c49459b6e25066c58da0927f324436a8c9280c3038c03080de920f32440e88c928b7f29e44838a7088b316fc53c445588aa2b3c22c493b91b6171435249338e7e0ae2497c0a10422082a496c3f70821249e65c8cc09243053c101486b90aa21aa33bc3d30ced13264b384c8923b338c39f8ce49233053c22049098e4207ac3354009938a002237cc9b9134113263d787508827132453740c7818e21c41ed427b85fa0bdc15040c7818e0f7c1e282f105da04e2063c0c714dd04e60f081e3054104be53a86f9161e11a2063ca7b14f229c45118909000623dc12984e703c2078c48c885707b6029c1e2838d0722031c07782a1005e00ac2cb80df01d209b41328aaf010a04bc1b8841304f604e248dc5750df1246653a8a7310aa21aa485c25902e2)) (q (ReplayFast.packedGroup 6 0x24b220bc7a50b250b7e5b68bd116d21eac20b891305be229c3148e1487f32da45e883f8879f2dbc1e7479396da1e4a3eacb6d0fa9168e5b685a285c32f4417045ef96da2f445b487ab0bdd0eae5e88b690755100e5e88b69080510265e88b69081118ce5e886328b1f2f445b4858e87bb2f441ee42d797a20b5a297cb690a5d1ece5b487b280172da40058cb5199515065b785408b272dbc2c94b8996da37325c3cb6919652e165b48cb097072db46e745d18ba218ea5c0ca75129215d44654b7f94ea25242bb874a90ff1cac43f4415828e1bda1fecb6916da2f441fe879316e21052432c0a710c915c64d986b11341084e1098a848ab715c42ad478b8f160eb25bec14911ad2dee4d8895d134103b607680b705692de63c386e110452dde042806b153d2dd653984ad064d2dce0a788d696e3365c1b78d9896df3ae43be8eba96db370c1bb8dc4951733745454269859209a41c1447788ee2bac2364b6b8436085c15a4b69994e07946544b6787be0f121abcdad06ae36ba55bc443156e10fa050c0a104152d9628886409173382c45c480794fe399a400c801100e0a8a546c3eb15192b5e3c8878f8f1e18c2443c2b30871196e1e58ad7079119666078c0d0cb6196454347518546221c3a84b63912222241eb83ca96c329d426082fb06812d7e5e88a6d17f228841ee4a5797a2295a5aec9911b4922e657e88b89233128448c4b5b8fee1ff41514211885e084450848b78b32142445b8a7887ab0fd41ea83c696b30abc32a8ab708852d5e15a82b1099514ee6d6853b1b5d2d561d68ced1a010ede6d683b71b5d2d4e55c8e56960b2c143214b51828e10ea040c38d01020e521d6c7ab075918c63d5863087cf1eac1f347bf8f561efa1adc7ab06b50ff63d583fc87571eac1d544158f5610525a7c4e3029e10e456f843a960b2c143204b4d89ce19023ceca6b008a1e725a5ca73032215a44c24b4994f6282443d86a0968f053c1288139013e080a5a2c5e90ed21d825a1c14d08c61102493ccf115161a2449347238e46090a46bc4e3040521962738a0704051b7664886dd192516e653c87c511ae16e2238cdad10ca36ba237c47108dd2d066d68daf05b22592576c6cd15da1b2a59fc93b0e3525d600282b888df11bc4ba4b3d8b9615ba375c263068e091a374c6e90dd60a8a59dcdad051236ba574c15714de131c22848e994f62244321482989ce1a7a283ca6b0a0e2ba441447ab9a1e098c686430d861a31fc64346578f5623a2328c6510cae0ae259cc50d0b552cde2e78a92902f0d1c40b8596966b173c0b04393819a03441c940db81da036c1c94a7d921a128c53e80d90719111e5358447054117de2fb85fb05452c6653c86a316321c92480c90105e60f124cfc9a91602267a599c50d030e092a598ce751bee399c7058afd14fd0f861f08a72965f094409c8240965b1e1c2f4863a96570d1c39044e594821e1c2f484e4965329041728787164717a43b04b21883e39f258ec25304812c6e49e8b098b320f1a164c2c914f122464488a78822f045c58445798af215dc1a04b1784a60902283c50714d52b3e0ce8ace8a0f16dc3238506961729b44a48950910322045134b0987a61dba571cce3042e339252ac39315560e52529c80d101e14d2513ca05141d285605682b4917726cc45d47b78f6e333466d4623901e26820cec73d033a188a507ca7b0c7a2c2432049378bee17ec1ac48738292151a3f1cdad1b5e1a344398a728fc315d449b43f187e21f8a20dc41b0fc50ffe20d87e0875b0eb41ff43a98752327a186c30d19411f8e52987e28b37294c72e44078b36380c70c4405880a244c2038d9493e710146c84991880a363a2cdc59b14a9106670e84188efb29e45138a7084c7098c3be8a6a92ff094c09c82448cd3282433442f785ee0dcc4c8481189c620424b9ca1514f5251e12f89f291f723ec538488b88422642264c7f709911e8624f81910d6216a22efc7af0bbd0bd644687a083170bd40c546398c7229ca431ca6b07b6120a3cdc4e7141d0be617c897e8db3222c4b943b790ba14ec43283b685b70b6c5384009928e00222e9c86314e50fa61f485d283430684539466f8db2324a281c7a90cdd0e1e2d785cd0a050e163cd8a6a86ff0dfc1c28a7915c616641c38a6d129224f453a83cb05ee0bf409c438795c629e41c283870102021c03e837f0b32025458b8a6d129224f453a83cb161609ea58bcadd14e11c7638e8a70962b203c40682a2962326e44c24b0b82920812583c59912720f22215ca230c7d10a6214842b05412c0e2b2871495ff281453d45b98b7229e24bfc42912fd2bf670d841895f7061457cc06d00692bde12a824d15092bd653d8b17101e2bce1ac864295c70e9c5388ae295e3129c22e844295bb2b7453d4ae794e626e4572c5690d712b8e53c8a7b15a6173c5364ae1868e08fa56ec87b14122b66372885e95a729e443d8a230d492b3e4c282b8879b0fec28583cc959b21ec53d48f791ee29ea564c5d3158f2a140bf84a508852b061f887e086cb360c6c5436186c20d94542407380e629ba55ece071573295470b859a956b324401d8c92956332440ef8c92955f0204043820680ff01fc0418206955b29ac23b8ae90a0d2aa63c387608ddf24f453646ed8dde1bb41514aa79bfe0e9c7004859804600844778a6b1442) (ReplayFast.packedGroup 6 0x324c53789571845313637886428a67245c44485329897078c5154c4983ca28aa623c1dd0d8d137625584dc988b14142858a8493b312844ec4c438b322122620cae311dd233653c8909119930fe27082c508b52e760a68463087924c61ac8b9c8a0305440a786c8880324c401d4261893a1404130840094c3053c5304c3d8ad21b1a4b2c36712c9229e43b88a69877053410b820098730d140678340986f09d443f4839859220e41a04c1b868e306a3b0c7870ec130d62ff8b7882c324f40b04b238f0e1bc45914b4594d6097c5a24c338b461f5a108c34f06aa0842618c1510d9105860b081a682eb05d440981c690fb24fc36e82b8909b099443e4211842a0842257c2c9095d10464268a7285b32edc2088ba905b224b43c74c2f97ea2e3a60ac8d9182930b616282b49857173c5384b539c0e2d4c4ac4bd994e607b45ec4c29924615a42a84c2782fe115a591c76b164510ae53d86f1085530960c3850d092d308e0eb82b4984301941a2412b8ab20ae2092c12502560ad260ac8d508e6159c60a41d383a62a123fdcab9175a381a2aaca730ff61552057c0af0401307e10a8200983b166454949599cc611944ac48f191e229ca60dc1570375085610c8215056930664a989eb1771305e0a98456982b00f43634c1387f60f1a608c15f02b21b22066c0cd01aa0c2a607c14d0569254e2818953122511560a9846308a93036539856913722d6c35c4bcf99da0f9a5b5c73b12ea2daa33cc991179d195e34586790cad2f56536878717a9038602583df01c1302e2e7872098132abc15a4c0784c61cf2602c1391665300e6dd87d4928b2f8c5358a6d17f225145108c018f1e1a242374bfd8a6a06e4322440388de100c5fe4bff8cda360a5fec6890f1d001e5d7800706c12fde53a8d970cda2e4a5facb4105822cea5f9c5cf0d4924be5a0892f06c12fc653a8d990d1a2f225f7c59915a52fb609c8b1c888b12840a784e308892fae3c78b959506000c496440189be2e5218bc401062d2fa632e8be78d4a2c3c2ea4be19c0e10625efc9f31b492f76704841897a32f4459d4bdb83ee0ae25ecc2890d7d10466cc8a751b1a21cc6d08d810d1a2eda1fbc3f708212a7654e83ac97af303c3288c0c97ab29b42e78949028a2e7a4afcb0f14591e7e4af879e97a70b5c3154bcf9b4a2e3e6dd8a8c970f37a43ca46059cb2399473b862d05a20fdc3028410968b012c1ef80de95af29b4328887f0aea119a370c6e11689181656b860508ca39ca5c1cd8110e52d1e3e384c8944b37e4705469d944a1a72439c635176e1de43368d990f21183e739859288df32e4666858e842308441078a108427338c672860f0425046e737846f1ce1044e08d8113171d1fc600a800d168d13963b584e48f571fc42f387aa8f7f108c0f08872880b1efc202435b86b610123e0c7bf0f8115061ad87c08803150420043f78a820fda3eacb830fa92e165c18de2951b2e0c6f043a987522e1a186c30d170d0f9e68383e6922732745c24879922629ea3cfc8790f3d04b65468a7281cf29ac022812d01cd2d2e24f8b4a965b2cb453641178226045a440c88114f5189e011801f0c4d220e20f81750942272a183c2f3060d1dfe131877e88ef11dc53542f788420bda357c7f10d5d132644184c886f701cc1bd438385920e0a076c08701d922e66fb88b891df303c6068bcf11dd29de53885cf14ed2e667058de91bed18c63c3816082e705cc0b782a08b1f163c318447988f239ba3b0c6e10ec11e2e676878a962737a46f947158e2a2c4c35f4b8987b6113c43849b5927a2e62297c52f0d29244e51a8a010c8114ce51f87f9127a14ca314c62d0c0a18a2488c9110bd6244a3bccdb917110f3e53f83ce8d530f5c1e54693946a26d43bc86a88b270b4430285410d2610042c983169567110c559843c848f2cac1234bd185862d025e7c0050ca10eae30183aa979b05e41204bcb8b36399a3d2cd8314e629d46cc868d172511c66d68daf08e21e9252dc57507e50dbe5c4836f14b52f266d08bb6978f04e41254bc589b2117c21e4bc387be20525e0c12915492efe4b3853515de0d625decd0507cd2eee0378a9e9773326c5c24a2794f625745134bb79b6e2e225dacddd1be511e623c8e70976714bc6614bb18a5e1d125d7cdad1b5e1f8c4378a8695af1a4c2c9479395ae1e4a5d6cdf3175736dc5c48ddc975336b41ae8dae93db27b45c44ba7925a00145414ba5800a180a5d1ca0513ed0eb668083ac928b2f8c5358a6d17f22884201447b928a2e2223cc47908f60ad25d0c5650d212e7e2fb82a305c715dc1714b9d8d62018a5cdc04100692e6648687f912090eae1d583fd0f262e5e3468d80972b0f8c28e4b938f221e4a194ca7307be0ca205cc23f017209025c8c3590a712e3e29a89c6971b29b44a485cf0c752e2e4fd88f696df160c15140638fde018a272c6f109c9160e15d858296db15a44dc81ec967f29e44a48b3e945b29e446d8a2c962b07943788251048125166cc8a7514e6360c34689448f6b0b9458a479f8f6a1e7a314c2d10d2618a25b4c08505692c564d887ef135527b66cc8a751b1a36844f6469d929a1a720cbc9cd032d2bbe2d789c6925b338c5b58ce492272c54453c93d1209217616082b88e270eac3c9446994ea11a457787128f5715dc42247a590ba0ae2314c5410b26)))) (q (q (ReplayFast.packedGroup 6 0x66460885490b790e4e2cb818714dd0e062b489b907a60a8c53687ab14ea0e0473e850d05f616221c0cc0d0b2a0e043e184ef07050b4e4e68549135a0ae2165c6f3036229bc0c38c70843b15a44dc888d00b22314460887b112239f4536855309ca29bc0c3850d0de60b242718597071a0d1c1368c6d04ca0f641f283d10a7e055c28b8a75083e12f461341fb8cf6285a076c0ed040107d62f888450abe14a20efc88f111a195c29641dd9cfa124c52588c682d70f6c04e874901ca0e440428a4880b301645374079883e143417d89d880b3156c29682bf111e0d6444685351cfa143443d8b1f1122061c0ef82f305f60c0c1828485091a0bbc3e78a7514e601e473e81df05de29cc17d8a750ab614b415f87cf091a0bcc0c384bf111a14d4286887b163e224410e815703721a2c0d882d302d6176c23f8b2b18de0b040dd805900e607741608e7d0eea13542c884e7140e24620eeca6b07b60274583874b12f6077473e8187097e185c5bf41dd81b60ad462a86cb18b61b220b5ce7d097e061c0ef82f311120bec1778a73043a055c2ad852d05a606c40dc888d0a6a143458f889102d60b043968b2b0376016403986fb025e16644bd885714d6285c30b8b7e82d739f40ef82fb14ea0bcc0ee8e7d097e061c0ef82f305f60bbc10e81570ab614b434582d314ea0afc3e7888f06b2223429a8b1f00e606ec595896d14da21fc4a48469131625ec3928a7310f62c7c44888e704fa31cc0b583e515d620a42ab41dd8df6252453640798272130c04f83d309ea01e40ee81570cea31b425d871f02a221242cb81f503f629ac52087890c4a08142d889310e821cfc21d89c30fbe0e4a0eec4c309ea39f41e98a7314ea061c25f85350596000c00f805918da31dc0d880730382204c03481dd10c626e419142cb898613d473e850d02720f4c04f8a73030e12fc1ac85350596027c09c8e7d0a1a0f6c62582531482189406d8a14859729ac4788e7d0a1a0f4c0c384bf06b214d431386570b6229cc4d884f50362036c1f282cb17022cac53681ad12921c925c0c5970496094427948f1856a26e42b488f118da29b40d884e5165e2a8412048f18386165c30b8c550ed61b1a1c9c47f056e23c203cc4c309ea29d473e850d058201e45368863129214241c983470f0e165a1c9ca7514da25245398e7d12122c2c4be847f17020ae44bd827d18e62bac38b40db81b60e4c22b474987b602741c645578722027453542d38b9e29b210ec55b0a5a223c1ac888d0a6a12c20efc891111239f428688c714d6061c25f855b0a5a223429a8b1f143e16ac1e28a730b320f641f283d118ea0d1c136826512a229b432288fb00e6173c0ab81b903622cac0e081df1cfa143444141df89aa26e42b481fd0eea304419181df150a0b4c10e85570b3206b4392455785721d0c4c287490fde155a63ace7d0a1a29ac0c38a6d09ca165a638cc6d0b2d19de345867698df170438f42cb94e611fc3f78ba105951126224843c988f2bac3534a5d89b60e8c52e45578aae0dea603c07312a130160e68c4696ff39f424684851316261c4c6c69f0bc6139c5ab484984a630122adc2bb022a39f4286888f163e223453685cf0ab60bcc17d830305de29d45bf8a730aee25244c78a6f0df61eac5ea885514d6312463b897e8ab739f4286859f14da223408a8891111239f428688c714d6154c2e78b1f0b3231bc4c7897b131a22dc6388a730abe21142ad8c73109239f45368891111214344638a6b111a04542a98c6f131e26344478c7114e629bc0c388450abe301c63a8b1511f5301e73e898f131a31c45398e7d14da1434463811514d6154c2af884509ca301c53788fb135a0794131875290930ae463a884898ef29b453a8949068e151448484d098eb1e1c6034c73939e09f43534c0794de061c535850d068e18bc1218589180d31c650f8e7c98df29b46388c6f111a223c1e94c6f8b3229b444888891cfa14344638a6b18de39f4286888314dd31be2728c731122222473e850d118e29b4446811514d6154c2ae84e50b9e0aec1a389510c76056c5378187143e22446374c739cfa143453781870b2d31c653a880916fd31be53989b9111604e42c48241130a098c5b6852098db0d1c25d4c69855610f2633c2b905122e82632c2c908a501660e180590375318e60d8abb957606f2475c8eb14f531863788a70948b2914150457192ba15c2475c42b164a28ba419ca070d411f76164883306810a7e163829e8df31ac437c473d9bf21f7456087e50f460c5c20b862d1cea399c53f8afd16263832312c4e70d3d11b6312846d0e7a02ac1f2838c8eef208440e47719c0237fc3b8877711c517562b186c90d8a1dec01e44af8d4a12bc2ea48e391c623ac54345ef94d6245c42542df8bde1e6416f86871ba930fe61f82b498bf28e44ab4c5d9c122ae229bc2750a6d0cb6040832c98b7098c4a743ef87de1372269c2a109a631665268af898331ea45378c7f190e306262bccc114e23374493407780ee01f41c74c5583ae29ba629c2f30ff216aa60fc599127a0f22492c2b3072d0f8649283e089b3136460f46cf8ad226fc3674c5194e21e1c47d4b0390aa2c0a2c7cccf0b1d313e04d8a609233107c270891898471cd43994bf79b022fda2e0c15703850fb62e085a487cb0f941f64bf394f224f45f949579922) (q (ReplayFast.packedGroup 6 0xc141bb81ef084a143444183050606008400c8a790e9605f43ac87550ebe08cc53d8a6d126e19142f4882902ae05ac20a400594f2143444182f3094205f420f8a710eb21d543af8a6d0bd2173c53582ef05f60c0c182837704b20f6c5398a7503de072415686530e421cc40b68005046629ec20a8937013a01844c6400594ea29c42e7890906421c84329841f097e05d400280730f8a199410e810483df2c7c53d4175897e194c0ba801f004a07ba3b7c35914f51d2e3a58a7910f629ea3a5ca7914e21d7c53d8a2f126e29b2396c2ef184916ee1778b66800b29d439685db0df601cc2ba85bb05720014409442584a22f1a20ac2a1084a10520e4ca6b13aa189a0a5c1c9029606aa393c4e70d3d1c5e53a885512351b8615883a107151b2e53c8a710a6a288c549469d93ea0ad22b7ca6d068e30ac2b7469383ca190a345c2530272092233bcab9170e3822335c8650c81198653c85c711b6288c43d895f15a5178e53d895d0bc5195e51186568cbf200c3cf465790f625745d142a7856a1384153465382ae19aa31eca73188e1c5a31dc03914f5189e12f89208c4b0174150461596862b2c5ce4609882612f44cf45c5827e04f45eb8a6c8adb247453843a987523244186830f18d62b0c649413194da29ac3278130826729b4535864f026513a65388a7914f6288c274404f94d629cc2b6804e80a329ac539856d14c601420fac1f514e505ae0b58a6a8b7b21dc48845a78de22ca2076c0ed14e5165608c86768b0b004462c42d985b229d22adc87713690b2e08e82ca855b24e41564557852e308a294cb0314e503860708a6a8a2f1e1c37044bb94f61a7c58f863c896b0bcc3ee429f85ce0a7a24bc5991071059e17e816689271cfc5b5448594061a4a234c78d0d39077e0ef8dfe88a3007c00c8956888b009401089568877139c3308adf110d032e06480cb08a10f3e72a83ce811b013406f402f819600bc04644198696016c1a0440b829e102a1f6c5a707d9102e256865e87df2e0c53943938832381c70483898d0e37543ca4385989a29ea1c0c2c30d350d2653a834915460d2a1bdc2b30bb90916131876b04890cc615b8ab285a7048c082405380a629c2165c3d3137207ea156c5990cb50a9e1588ab283df107c15a84e1056211120efce01154e22ca0eeca6d0a420ae42e2846a81e7143446340ed855a0cc406e8a5481cb0acc40840539cfa14344448e7d00a629cc448843280b30a9c1c6405380a60944447888d03ba0b9473e88911112287c029850d01e603b44d88059118a230453680e5022a1ff45ea8a7514b229ac62881ee81cb29b43c3888f111a0b945208e7d1122222450f850d12ba03cc02c88c5118214b40ef82bf03de29ac1ed88c714b20bcc3e78a75135602743e2883b01ca194423341ef94da2cb459486150c26165429041dd94de39f4029850d02fa220c1818305165d03ce286817d162903b60298e7d02fa014c0798e7d01da12244418a6e81db014c0798e7d0942077402980ed14d603cc58a8e7d00b2231446082fb06060c1453a87c5165e29b45968c510a41077620f849681e7143473e40ed9cfa014c02c88c51182222443d888f163e224444683db03ba196c16583db1cfa128416482fb06060c14244848d092229d43e28a6d01da29b458a83ef07b639f407981ef14820b943c386e1020a048c083845102ae087439340ed829e2cbc05384e309ca03b428c42cb8a1a0f12076ca2900c203b210ec72b15ad048e5528bc102461382082c79d020907be1ed84b5068e1c84484887f15ae000c4be8105870a1382079c45702ae1c7453b83470969014e444810514d6224473e850d14b2231c182830303ba10cc42b83db10c6094c053813901e6253c06f80610496014c087805508160dc20ccca6b07b6218c12980a709c601845148b43010a2d5a082c10509ca29b2082c059137215a4447888d1122222446088c5020a06645ad8e7d143e09cc1e9843b05460b2458f821d0d0229b42a981ef0a4229bc562863b030e2b8210ec3d308762d6c15189b9154229b40f7c9b91cfa154c3d5876f14ea29bc03982fb030e1d4c2c58b610b12205c0f289091886319a0ccc56913720f4c73e81150cfa29bc26a850d030e29b450f88170a7e30442a485950a2e0e0c1bd85850fa504164448891020a39f421d8432820b15a44dc888d111e0f4c02c88c511820b240cc821d068e041459089e713d214d437987fd014a09cc4d5841314da1ff42b483d31cfa154c3d5876f0ab229d4537807305f6162c612863b05a626ec1c98520820b087408284e514d904164448e7d0a1a0664055856911220b2c15f8a6d014e2aac04f87cf0b560f142c4810f07a20e24291826314de09943a981ef083e0412165c88d111e08741a385691372016446288c116b609cc165838114d910ee2868e7c87270b0c4b243818aa618ea165ca6d068e23ec290427384e209cc353421d94da39f428684e514de061c2cb4199911a223c1e98059118a230443d8b1f112239f40cc888d0702087415b888d111e0f4c02c88c5059222244488a6d137225a437985691cfa139428682cb09aa19d4537860902ae061c2a886b9083e12fc2cb8a7505e62ba44e5845704da099432980fd12c50e062a98a6c83330e0437989690cee143453689b90de615a473e84e505960e4c26a83470e42) (ReplayFast.packedGroup 6 0x12b40c884fd14e52a36271892493ef13845ea458f8b1e27da4f8cb8f13e22a3261eccb917410cce1598332986b0dbc1f7496b961a32e462b486592d62192554cd8b15512b96539858114520f945728a6a98571f3c4414c2994f225244b04b4187ca0f1a3f6c9170fd92cee6c686348f630d1c3c3823e816f21342cb40af816e02ba17ac7b105e92c1e3908b070e3d1fce53d852d11d511c659d847114e61a3453a453b968214ec3f94c2794f622345174c239806304c3ea41a187be0682610c2b305e204b260ccb8f151a304e5b88da086870c2c56a8342982322ac6ea4c0b85b20a82600c2fb098230925fbc40917252fc60c7803697cf2ef45ae4bd78f8a1c92111ca6b07b6088a5eac41f156d2bbe17982e915dd140e281891318fe175a5e6ca790b9e2c624aac95514dd2f2653680df01d217a432785d08343011c0d0479f814e1e7a5e0c78f12ae2ec25d2ca6b17c62e2a5d1c773150d2e862978b8107592e5e1ed8810971729b45fc8a210c652e1e5dc89eb05ad2e165d889eb0e89075e0eb81bc934f104c26089a683ef1a040fb86c884ff09f413f86a697072ef44984b1994f2252458c4b81999a2ec216bc2d7122631fc5e94acb94ae2ecc5658c6a90ef1ecc43b4b618d2a2a8c3db8b0d16c10b865a282e0951b36f45464b059b7a2e123eacdbd0fa927ce6dd8b848c5727cc3154ae193e6369a4c8c9910c552aa64c88da687cf33bc1f343ad99de0eb21d4c3a91989002e1d4800a861b0c346624aa3861a331a34ac30d00150fe61fc86948e8b0fe43a24a5787f2330a281ca570a051ea652b87a885af0b5c281416182c229e2531ca6314f5246e2cc8aa291b7005c46d4847883e211a257c1c9095d22ce5708a788b2b22cc53d44eb89d629ca2c2c91b14f10bae4448a5885b30bac2c2411d823a16520b7c2d908f5050e0b7814289130bcc24445d18ba229b2505cb0514f516862d08a72910b2214554469386561a4a165c11905951fb63f68a0a96ff113c1c64b6b948224dc20a42ff911e0bfa363cc550d8d21de3db887696c32ef41ad487790ee0d6a5abc9b9169b28fc3fc89a08e1f1c3c36241179012045a5a2c2d70f512d0e22780e48ccf29044ae8666822f15dc08b4b2d86b214442d44b0d94e2333434489b4948f291c61a492794ae1ea41868a71199a2c343e08c19124d2ca6256814a962b14b45174927998e336c4934b11875232e40058cc50f6d2c366668a7100161eec3db8689197233122c7c87b14f1050e0aa8142881310242c743cf97ee29ca1b6ce550fb22b041b683ce8913104c244857c960f29bc1a3815718c52c0e539889110f60acc1964aef8df229ca2c7cc010b1d2bae53982b302592ba6571817c8e2b1c545394a5f94e61a9c34882b714bd18c653685f70c61254e16b8c6b12a52b862e7893d0d452b5e2b386c6833b29ac2b4819c959f29d417d858a9597241c537436f97e20dbc5db486994e62d6c4344ac583ca217c5384ac3814e235a3c8c89114f50de6009800d089e0de23bccbb70ef22dc43c84abb8f1e2ae622886dd174d03961f580e480b30fac02c4ab394f6223c4754aab94d6026c5a24aa98dea2bba552ca73137e230a551c5cf0e492a6604e8a288bbb027c2ee4a97851629e2521ca6b014e0fac1298a42951f143458b4a63944614d43214a4b952e14e2287c3f70a1e0c5a50dc2f311fa0f2a39dc73b14e10c8e4d9832292d729cc49189ca92ab2aec0dd49319b3229d431587d1172e26422c1c96706b225a42c1491d9446302a459ca1b171521de62b8bbc8b4326c43d885a08c37186c2d2485584a22f323e9c3e510e11f3620c82b487030e040ef47cb916637fa399c3db078918ae3e587cd16e236922ebca570c55155e42988510aae175c399456594e6255448e85648efb1df4498456588fe2e844b545298a5221542b287d28dc721dc3714a15990e2ee2388ca3307be0f1237ec6fd0e221692141c29105060a34543480f901e045a4fac3bb048127a60538b4d040d276604e8094939b29ec5208384939729cc2b48b1092db29cc3fc8a73137225b24daccdb19e126ae4dc8c3c931b29d46cb866d179125b65358a73122e15a45b68411159d20d641a8b22884b1b742124571948215c234fc6f10d3d257e03281cd038d1cf67538e630e7924c60ab8a769243290453d416194da1e1c2e781609237173c49e8274923329c43c385cf121124565378155098e06ea488c5690d8523c6343891491c729045bd48db889e2a3a34eca75085e131c610869c918b10bc162830a9183055c28e417582ea29ea459c8e31c0122560a888d689d7248c2754887937e1a0c50b486588220ae242ec27b14e9212642c893f174a255a423c49f139507660ec8a84908b223c423483992d20d6429688469053139c25d480b94e60fac025880a89af135c1d1838a8d5729c43788a7683f71aac0fd48198ad21b12024c04915311f76536859910322cb23e9cb0d0d211f0e43d8a788f3f0f6c4a7479d985229ca3a5c139162d161602085848a3b29bc0e18aa30389109649f885d12ad10563788aa8855b0ba4609425d947e224c44a803907a6188a0f7c25d0a3905d64ae817483932f9c53c417d8d36000c0ef4175940e12ea0b5c85b119500165388a79000a1d7c53d8a2f126e29b2082c9c3138a2342002c00514f21434441817d0606))) (q (q (ReplayFast.packedGroup 6 0x3f663585d6819732446498ab112ae076c1cf40c98192032c22b80fd09d122fe53c88bf15ba29c245fc18503022d0a45ec5870b0518163f486048c1f201c73a862d0fb22af45608e570b363994307486b927a2cd20ecc1d90a051e1673e862c83a718b46488ab103a51d3e3c2878d150d09de0b4886b1215017e13b805f12ee09fc139874e90d70d1c53c8a710b9e24f445986d91526242442d816510d521fe4b18c008e2f29e453885cf14ea1fbc4a486d91656041438b486b91ea1782332c1570cc9170659585c08df729cc3f7886a8bb7173c53a8dff1c0222fc45e88e7165621fc2ed85750df507560ea871e986f0d1c54946c382b2057c36146d9986e2caa2d9c5b30db117f64a485fd0aee15ba5a9cb530c510d964f9836515a1305e6018c2306cb19b41b2439f87320e7c542432d936626e40c8832c8b2718b42328e630f462f042c94bff99061e525e0cdd5157a31746ff8e01154e1e541d08bc1079d2c0e5608b02948f131c44b416982d229b45238a7097e30cac51745939582395c3f289590b252f6e6f487a0931f1f6451283ff131d206e39a881a96f3324c21286bb130927ae03781c083b327ac50a41d39cea201c57e88cf03b2000c0e9497987161b844bc42e185ae27ac1704b15982e0ad2479c7e911e5212672b859b0f66256c39a884891b71f94467873515fa201c46d4669813a19a2581c8cf131d22e645c841695df105c1fb42d185a211943db4aeb9b2e29d43e88bff132129fe5c789f10282311a0e9cdff1c02077c1d2839d03a5295e3e389608f431e8c6f98ac10f42263e3f28afd0e6a201c40dc3171cea206a4bdcc7f17a5257e467891395822bf4480c7e5100e23ce39a88db9cea21261fb881b8c5a105a3f3c69b0da2310a203ce07080d1f6e64389128b37166c3f347bb8b3639a23dbca7f0fcd1ece53f8e688f4f37e470647a39bee1f6a3d0cdf71c191a5634a87ba8017002c3dd47898d2a1eda3b3c00b0f6d1d863d987b68e6b3a9c3d146cf9d4e1e9a20bcea7082d169605585a487cb0f9428888f3079114a658a8a7a89fb31b453944cd8a5229ca250c2d710910a763ba86ce852f128427e4289853a0a5c4378735099a0a22382c01111b510ee503843a888f0dcc40d430186022fc21fcc44707f10b6600682d88dcf1444480466398c631e2223c50314ad08f612987050f3e1b1211aca4318e508b6195882b10520dd43a4416b84a61e7a0b4ca7914e229b453d8a230dce173c3c3872102d229ec5118a410dce0ddc474816b085624dc35b86ff082905a63988a7702ae2b741ed8a4102d20bdc4388235047a08ec331876114f229c40b482f714f6288c3738a6d14ee0f6c52087670d6226e45bc84e516d617ec4748b1510e20afc292850d047a08b40268aef15f2111a3b0c7670d622de45398b6b0bf60acc4148b150e920afc605466385ee131c1ed8a7b02ce05b44af8143054202744ec8a2900fa0ad415880db09360cac25d416b94f6288c52086e706ee23a421589370e0e20e20b4ca6d14f229c45ed8a750f4229e45388a7b14ea1e24536894914461b9c2e787870e421ca42e183db14821fbc0b589c315d6261c4bd898f0a1a12ec47483c90e061bfc3318761000a05a43e288df12352bae53d8a6d14ea325453847a195ba29cc15983db14f6288c52086e70ece1ac45bc8b6b0bf623a451788290f422c543a482bf14662c0c575882a992b29043b386b116d61ffa647c41f191b12fc396470f84a61e7c3874c738f7e2d0a1b6cea71cfa0db433c82b3095a2d3a22ac4c708a909be137816c82d71c5c0b54bb98562255a198c69b02fa11f4231833085c30b845dc4b05960a37721b4c36909a1313619e833707950cce2568332982704845db4bdb98e629e2368c69b0da23132576ca731b02304a465c717119505a6576816917b51bee53a89490df51c760e081bf02ae0d1c38e435786ae377262cc5cd0d451e263c480088d530ba4354472d893e1cb233ccd8114e629d46cb866d0cf12d462138b50988f316454e4c139b162632582c40906dd25d649f86dd12e92b464f98c13160904f66668a7113da2edc6238403027a2b42194c2ed065131e66cb8a7517be31e2645c73102d90ca602584ad05520ca2644c2f30fde202a642c27b0c490dbe6c68da106dd320e0908b929903339439d8ce298fb0094011853a8243047c0908470828304fc0a0847098f7006400e853a98f32e3c5ff8c1898e729ec3738c7292eb25d44ab4ba99b020fbc31a8b0495a321645e8416b923205aa4d4c44511dd20de539804b07d60acc4058ad116e91de641b884313510d5e5db877906ae2ea4212840298ef01cc0ab81c098eb245c3e94b87990e2e1a639ca4102e9068653982e906aa06822c8c87f0b21238e3f788e298e30adc159863c8b23164415c4c6f976e2c12636c91f10a21a42623ca75176e27b41ab8c4698cf29c43c38a6c987f0d6458a445588aa30fa40dc2ed10353136626869a98c72f7c4f84c5b9bfe0e947004603927e180a60ccd8b183121265d9884914ad31662128bb296a737cc5a941d99bfe38041c083a5073a076262acbb30a5d313636987ca81ab03541a44c478c06100a60ccae11831310e33f8aec95332a641504bd5938626bc4d147eb8d1a19e2367c6830d9d0bd63f582f48fdb22243f64481865612040c885a889fb) (ReplayFast.packedGroup 6 0x26e40c88a73184219a441543d594f6011c21683d511221f0c5cb43d594e229ec503867b14f10dae6108a7280c70f4c03143699cae39d419dc9590d9e18dc20b850e864f39f4479425d8eea26aa07eca7b144603f211ac6ad04b9075e4a58a2a81fb1c4453d40db98d6140c1878aa318ae2ef45ef8de91cfa1e8406d8c7f1609036e6f48a79088a24fc1b5817d0dad016e6cb8de90fce29e2023ca7914e22b7402d8a73008e0b64639404794f229c456e805b14e6011c11a8a7480b729ec023896701b603f415e83d3137229e45388015001a29ec51186e502d229b42e7805b16561a2a07eca7b008e29e407e82f712d2075c29682bb0f7e0a820ebca7b008e29e453880fd05ee26e451186e512ce036c33d81d7055a17341e942ad898e1efc38582a10e421c7c0368c1a849f18b41c08b3083a7210441e896114d903f653c8a7b008e03f44cb833b1122222407987bf0f9d03f653a866d1b2e29e45388add1baa29ec023846512ba39547318b2718d60c3c0b48cf91cfa31fc07e87db15462d8458687d1177a168c0e98889049d074e53c8a7115ba29d4336816919f231ac1878a7b008e2c9c63f80fd0fb62a8c73e87ef1372288c372846512ba39547318967084e19ec156850b0a0a074c53c8a71008e2b7411a8a7483a7074c70983bf064e0f4c2e681c904a61e7c385870d014e1c7c5148a5f039e23b423f433b94f226e453881d70cf504be63b812e849f384c1278a7514f229c456e8234849f19e4127850b0a0a074a193c9b903ad08d653d8235117a29b2156ca7914e219ec53d8047164e2b746ea8a750cda365c0b48cf918d60c3c63f80fd0fb62d843e885a315462c345de8e7d08ca257472a8e6312d2259c1568a7914e2011c56e8a7514f608d40ad42ad8cf20ab41e985cd049e384c4e986fc855b26e40eb424f9bd21e8c3d08ac11bba23cc5768807153a2bf45d988cf08a211140ef415b917a29b2023c04702b6093c0ad8047057a0572127ca7914e60f7c538823d94f61b9451184bb11d202742bd415d937229e453d8a710dca288c25d8a0b111a0f4c0eb415b808e05a42888c4a808f29e40238add14e1011e53c8a7b008e28fc4448a0b144629c2023c04702ba011c539851102b6011c0b48a7114f229ec5118a730a2231244dc823d14da25242e786c31656223c44683d300b508f60b480db0a22165a0adca7513721efc0ad41a1911e22345ad89de82bb29cc4dc8a7914f629c43728a230976282c447888d07a6075a0adc16914b229c41ed80db04f60f1c2cc86c30b2d016e380823c808f29e453d8a7114461c4453c8a7b14e2288c37282b307b6036c0ad8a7914f629c451186e505660f6c06d8369008e016c1bb80e480b729e4536894914e2173c53d8a230dca19ec02d834716561b6436187030dfe057c0ac86cc80b705a428880db0b2d011e50585e3105223a4447888d0102287c1e985a90e1e06441798a330996267c0aa804708260c9c02d89ea82b729d438282e9098e302c39682bf02aa093c2888727141623a4040888f111a2d8c296832d07a616644d087fd02b605740d0856f09c206ec19d8456849f131c53c8a7b02d2296415683d5078e19ec536859909ce281c4b082c908ae117422f824f048609945644711947e222450546cd96021b321b4ca7114f21fbc4188a7914e229b44a485cf0fde26e453d8a230dca144451d8a3511160d1c595885b11f61cbc3618377111e223452c87110b760f4c15f85d9054615dc1b48466911714440b480db0b2d20c653d8a230dca282c474888f111a287c4ef46c394f229b42e78a7b0dca288c59583470cf61b6438186ff0d851b5e5c786d681b729e406d8add14e11f9e6c58c791b421e8c3d087cb958237743f28bb70e6a31ec0908317070222e206dc181030a036c5a18a728ee329e45118c588e1f16a4414832c8dd327442ad46d78fae2c0a33dcad914f5036e06d8a7b031229e44dc8a710dca075c14042298ee21f2c3f386d715ad075e386870e8247105c18b40db906229e406d8add14e1036e3f78a750fee29ec3fe86e905e626e40c28abf0302062422783db13c619c41e68505046e08a4263888b149a0af44ec809d16b60d64514894f0cf60b2c258807d0d92038c03081570246036c22b82b50676075a418ca7910622b745384831917e23d41ed8181030a113c45f89b90312061c53d857d082629e44bb8871108620b4420883d05ee313428585050a2208dc1148a4d0eae275c15e89d9013a25a41ac84f51452253c43488310e4a01f430683a101c601840918b1492ef05a40c4818714f611947318c7f0cda22fc7098e7d18d60c3c67c89770a1614142888b7b1caa03f43ed8aa303a525de0c08185089e25dc1558b9692ef05a40c28abf12fd23d60b48181030a113c1ed8a7510e2142c282823714f60bdc52689d9013a28a403e80cb0a22061c0c48b7b1caa11947318e7d19f231fc6c08c6b061e29c43448ccd0d2a15046cc8a751baa28545518b0d177a24c45ae85a311ea2e3c63e8a7f17a62fe247acc6b061e28546ea8d811bd229e470987a30f422b046ee87e50e6a0c5c20b862d1cea201c57e88cf1c0223b45e88bb71b42362c54e8bb30bad074e6cb8dd51b0237a453c8a71199a1a2400585410fa2168c5868bbd0cf21e8c3d08ac11bba1f945768735153a0c5c5d981d3082d)) (q (ReplayFast.packedGroup 6 0x2e2638a7102e205b43988a6d0b9e2cac30b4007805a011c53d8a710dca034c53c8175106e119472a8a231bd203846cc8dd51cc61a246668169120e33e407e84bb141623a470989fd1406014c1ed82eb0a0a142c0948021154e028c514857b074636045368c7f001615045fc8b45142a2a8c5868bbd13222d742d187d715821f9439a8317082e18b473a880715fa233c5c78bf5000e23ec14a84688253034c016804714f629c4372807905ee059c51188e9141620a441b84c702e2068415f84b114da0a840ab85cf0e920ac4409871d038601945958c8b056903ee2e485d081c329e45388a7b1446034c37280e11112109c0168047106e01e45388a7901f60efc53d802d1112074c07e8967100a1b94023825913721e0c53683d30d8230a42fc85cf0b6620942d2804b14bd03860948a7114f629e451186e501a605d4016804700f2059c0708a730fde0f6c263825902e2057424581d711220bac1e583cd0a0a0cfc53685cf117a1c7416981a5033614620ebc04714e200b4069816701c229ec53c8a2314e601e43f7815d12ce1b9417b817103a6217c3c183d3057a1734156412994f600b4094896912ce29c40698a79008e01e40b380e114e61fbc4dc81d71122223c29683d30ac21e0c41686a7056e2e5a0ebc04714e200b4069816701c229cc53d8079067204a44b3832b066e29e451183db098e1b9412c817103a6217c213878307a60af42e6827b160e1c740a18155122a1c1c53681a508ae09b4118876303de0b4a0ccc5cf0e3904a653d8a7101a629e4511802d008e01e40b380e114e61fbc0ae40e187b629ec372804b05d229e40ba8a23095a0acc199822d066a19c45b18b5081a700b453d8169008e05c42888a3f062a059c0f08b88805b29c40168add14f100b653c80e102d233e453d8a7501a6011c016880b191229c43d48c7f120e28545518b0d177a1b940ba848b137204a407d83bf172e0adc2f981990352088a094cdd50cf229d4405866d1b2e29c43448ccd02d2056c63f800b19f236042a087d10b4637a43d18e551cfa11941ed8e6304b205c47098ac10fca1cd418b814f0f7e138c05384170c5a39d44038afd119e37fc7008aa706620e841d2839d05860ad4022805d153603a44f184a70252311207dc04702d203ec485415d937229ec4d08a0b0d5a0682070c0e114f1056e286888281c30acc02384ad14f629c437280d302ea2d3a069c169008e29ec288890b068e29b451a8a3b147e00b453a8a710dca096446385ab1122166453c89611446173c47d87c50b862cac36c821d02ca25f464480e102b900b6538802d15ba29e2016c1d701a629c453d802d0dca05d453c40d39caa09dc06983c11c260eec1d781691baa29d4539866d1b2e360467c8a710d12333453d849118fe002c2a087d10b4626e42328e7d1cc600b4179804704b2241c53c8de90f5228545518b0d177a19e43d18ac10fca1cd40538b97062e0adc20b847d0c5a39d44038afd119e0e040ad806084ef034c5398a71092226e401682f313421acc3568a79047b29ec511852d1415075e1788c7281a729c40698add14f103ee5368a7b0dca288c2e780fd050217f4595896712d21c1c4e9883881a729c43448ccd02d2011c5fc8b450d2a33e40698d810a82365c53a8a730cda1f446ea85a31372242c1a38a6d005a0bcc53d86e5120e29e46f48a230b9e23ec2e18b2b04521cc40b68c7f02fa28545518b0d177a19e446780fb1c26222413b40fb8fae29ec53886e502ea39541ff8a2306da2bf44c380c900a6282a069c16903ad03267318e5508ca2402016ca7b147e29c453c8add07b605a4023851114da1b94485834711f6288c42d84710b9e194c5958dd51bd21a246668bf9168a1a5413681711c262c9c51a8a3b05e6365c53a890719f200b40b4851103ad00b65398d8113720c842a087d10b460574448888f111a176c1e483d3091208a44c5802d18fe28545518b0d177a0db42168b96805b29c45368a790b9e29ec51182f314ea176446882cd06e2103c2068309059e1074064830701a600b427480fb0e3a29741588812845329d44a488ca82bb29cc4dc8a7b0dca29e451185cf16561ca453a894910be258438b81c90bc20a6c14140fb89d203fc07d8394808f1634538823d14e61ff43fb8a7b008e08a41958a7914c6223c0ae423d87b6011c210842307aa08a41958c0b047a29e22c6c3db14e229e4023842108460f54114832b091629cc11e8c0a89972f7c60b43d5808e08a453883d514e629d43f78a79091729ec1958a231416107c447888d13bd0f5602383d5091629c453a822914f20fac53d86e5065612ec11e8a23099620ac50585a9057616321eaca710452011c53c83eb14f61b9419580fd047a288c41588e905e2231a114c16914f6144451f822907b621c41b98375149a312453c8a5914e219ec5118a6d0b9e0ab2114c22914f22b74538422994f618dc53c888f111a0f4c6f48dd518d60c3c0b48511147e011c1ea86690f12119420f8e551c2628d451d8e63065633e41148a7b0c6e22440724229961a29cc6c08bbd1372150457582288cd30c3c55182d717f118de31b8a710cf629e231bca7b008e29d42658637008e10840b485110b2e05a4288818512fd18de5368a7114f2252436142298b4639f453a8a730cf21fbc3d185d9158208a446d44cb8846) (ReplayFast.packedGroup 6 0x99402a821314e2006c09b8e7d00a6173c51180b30262107c60086a512c60e9c10c80d680ef29cc4dc80a509c6113c1508139098614c451b807700fa054415b8ae513322a82090c1210a1a39f47318bdb1bba31fc0a041219caa384c6ea8be30f5232e41c48d8119f215041868a6f14d629b45108bf905c2315c5de89310b4603345538d9907aa198c3ec8ac118d60fe453a87bf05ee138c6f488cf15fa066c00682fd030a2bec2d58597009e0fd41fd826500aa333400d81370e8a02cc098816f1bba04840d4841f10fd06a673e829a833729cc4dc844f054204e463a82bd098614c43a9807702a20adc55086ad1819048605282190746035a066ca6f024229d417b87bf09c61fc4150827b15f601b41b884c703522d3c0668a470569048653c8d991b022f8c5358a6d14422fe467c83d51b1636846ea87a919720c3453782e118ae2ef433183890a8224c42d18a7308ca39542998e13033639f41408de90f462b0473187e50f421cd46ee8317176e105c090824e850329bc2888dd514da29cc53585331c26066c73e8de91b3236045f18a2117f233e41ea8d8b1b421ea465c830d05c2315c5de86630712150449885a316ba119472a8e6301c1084e72a8be30f5232e41c48d8119f215041868a6f14d628845fc82e118ae2ef449885a31b320f543318de90f462b042888c6b07f211945388ccd0e8a05bc6ee8df30f4e2bf43db8c7f07920d7a0cdca7314da29bc53a8a6b0a66384c6cc8dd519f22f8c3d48cb9061a28845fc82e118ae2ef41ea866318d60fe41c48d810a8224c42d184e308ca395420f82fb0a1a30040c385ab0b2e126424e8de90b320fd41fd83470f46084c4268a71199a2b042e78a2312a21d14039816f0f1e37746f987a715fa1edc0cd8a7505f6107c53989b90ad213844cd899d050229cc4dc856909c229d426382b7019a10d457382b5042a15240a986c70db50a0621e8b9d02a20ad436282c50a922b3c4b289ba8337066c02986a5074a37fc55e8e570f760a021f4c49f13ed010e0b882e900da010a1eece7d1642130439643d5997231ac2818cc107f20f741e643159caa009401181df0629095612a83e88227223c08943cd96aa28e419accb917422d54190c56d12e90b3619082cc846b26e411a8b56860f17ac2ad40e1866a304c07042df9b0229cc6cc8a751bfe380455383a111da0c1a0a0cbb7186a31f40a0842508dd02766c08a731b3229d465c87991bfe380455383a111da255c5e8809d05bd0f266c08a731b3229d41908451088a24fc36e8ba717ea1e4a190cbf91b3229d44a28320875729cc3fb84ea873b29ac53989230ad2148c2d785b707a60e720b7cd99075a25040b7439d94e626e45b68864872b32e416b8cc107ba0fe45d08b551562084a1c7c44f15190db63438e631c261a344f987d915821f941b64389861a1e221c3c87b110a09da1b8c4e305ee1fc40bc42239b16233c6d08afd176e2ed4111436d8e6a0c5c6f488b886d30f5c094433f9cc6395457e8807067e0a021afce631caa377c6f987a715fa201c73a862912b2395c19fcabd0712317219cc2b7015622c41c7433595a20cb63d18913005a23c44674115865a045419a432199722f8c5358b93064205041618ae307550cde12a8a10866b28fc1c385bc864332e45c98c7d18f614ec496832086672e3c4f88c7d18f624b45aa433189c616ac3f882f705fa04e442a432d947e288c1c385bd0de60b42141cd8b15c22b442328e130505088e3ec8abd1582088a141cddf05050c8642c83fc862b11e44af431197c62e2c535430989c6207a183c95717a22fda169cc0318461a344f742d1910a2e42167cb8107cd0b366ef898e857f14340c785968447395c111415595fa39543ec8abd07fe055214dce5508ca1edc73188071cea37a45a9425984b229ca14ac53510bd0a0e72a8a791bd21a1c3eb88cf1be62b0457e8abd10910a0672a846506d109de1ac8a6284b326e43ce41d79cb21eec0eb422d957a2f2c23288f284471eec10ec59b103508361eb8379078a0dcc42a41d79cc6181208fc13f023e29c453c8a230a5a171c2df8b0f14cd071e323847683371e8c6f98ac10f4e2bf43db8735062e105c3168e750f66395c55e8c5d03332ffc1c0416984a20c420aace551cae1eec4ad862d082e0b44287414787ae0efc1e0832c81db03b4607412986ea1772070c7a31baa00b44898ddd119e2edc63d838081a71fc442a40a39c26244a04ecc8115d1011e53c8de91baa19e45768ddd1be61e9c2328e631caa32e40238afd013a37fc700880700060e8473a892d0b2502766ea867915da37743d384651cc6395465c804715fa1a6c4038de9190239d42c94047944a2bf4589860e805b37a43d18df30f4e244a005ca7b1446002a010ca7b14462d22005c87b0c7d001e538800715ba29e2003c007014600b40238a7114f2059c17b8a6d0b9e29ec51186e502d209640b8868b00161cc4595400b829e138c09c820c800f011c53d8a710dca00b453c8a2301a605d4005800706560384263817100420b1440982b500ca0272010ca7b14e21b94511800b0042019427182a6813b29ec511819914d9008617b816707b6131c12c817114f60d0c01081cd008a0d7c1b1806b01d202741508155028e115c0e38a9b08be12ac426402189c20ad4153845701ba109c0aa88911531))))) (q (q (q (ReplayFast.packedGroup 6 0x1394538404f94f2013c536805114d629bc53a801b14e629c43df856913720eac1c382bb09c60bdc3f882a080a329e467c801b14da013c2328e5500a2143473e8e6300ed01465358a730ad2006c4dc83ab14da013c4918597068e29c44428a230b9e0f4c028826304820e1c0f285e70ffa09e44848507025501de53a8be30f5232e41c48d810a820c34635850318ae2ef44988d9916ba29ac5108bf907aa0b4c6c583f914e60c1c70986870ad226e41d5892314e233341c387450bce1ff413c816f0a0e31fc43e8ad1059901465358a730ad226e41d58a71110a0f4c491839d0a4613543fe8b5b036e06c4322404f94f229ac00d8a6d00a229c42e78a7110f629d453989b90ad20eac288892309c60bdc3f88855009e2b144578ae680a329bc00d887b14d629cc4dc8569075629b44918a710b9e013c573839d115e098c5628a36809f288c43d85110ffa314c14a859911461a9200dca6f14ea131c00d8065009e0d5402882b307ae04a4526806f8f7e3212028ca75058e0b9c185404f94f6013c537801b14d629cc53a82f7098e1efc0288371047208ac52684f3013e2252028c5690ed626e43588c0500ca138c64281e30fe2027c2798151040608940df404f803631ec6ea8d991b0233e43d48cb9061a29d4037837118d6140c62b8bbd16ba2e3c6608a6f030e39f40288a6b14da013c70983890a821f442d184510032119472a8e6318fe2e9429783351b1636845db8ddd17b501be5358a6f00361efc53a8a7900a229b40278e131442375463d8d9917c61ea465c83891b0233e42a087d10b460bdc27184651caa0c3464282bd03c61fc41ba8c6b0a06315c5fc8bbd07aa362c3318da1176e37740378367011239f439e406f9b32375467c8be30f5232e418684e314de29d400d82f70f7e32143f88c6b0a06315c5de8a6b14da28840378bf907aa198c63d8d811b1636845db8ddd1bd237cc3d383fb07ea166426184f503c601440278e13071215043e885a300ca131c2328e5506860b2428480771cfa1cf2044ca73137215a4286859718ea1d4c538834710d2098c37985250c8901de53c841f0a1a300405c896314e20e944b08dff00a60552037ce5514d6006c536804f1c26375463d8d990f5232e41c48d8119f215043e885a314ea0c34635850318ae2ef45ae8b8f1982015c73e805108a211947318bdb1bba2edc6d08d8b174231fc2eb405785f614342d5405194e629bc53a89b914d615a400d8a6d009e1efc17b80650006138c263851100a206241b88185157e29342278139048a027c2618c7510e228dc291881903da301427a83d102a2067c102805718a616641fd850905920d0c1b383630e2a2bdc081833880af29cc4dc856914ea01942638ae70d220adc1b38343037a113422440518a2229cc5378a75137229ac2b48a6d0f7e0bdc00d8019098e165c1a3826514e201dc2cc83f515aa29e402e8951089e0a8409c8b2f18ea0af42618a37016a098c06080bd00ae04d4028813301120d9c037886918ee1bcc322408994f229d4032834301120b246028961111a0f4a03bc01b18f637546cc8d8119f22f8c3d48cb9061a29bc5358a6d144229d45fc82e118ae2ef45ae8b8f0f7e14446668cc119ae29c402780771cfa29cc70983890a821f442d1800308ca395462983310b5631ac17e874514f2113c0b783e51bba37a44e58df30f462a0c3d38ac10f1e2bf45c987b706bd01de2888a7313721efc17b841f05f6300403c8487060226744cd85ab093212742cb844f02720fd44268c75146e2b9c55082b702a22f12027ca730a6629e200dca7b14da29ac00d84e514e1006e5f187a919720c3400d830918d6140c62b82b314ea1a345358a6d1442138c6ea8a6f098e11946cc8e5519f21efc43b8bbd0fa2168c17482f707ae04a42698a4d054201b46f48077154e029404084d70fae0e2c1bb839b01ae107c73e80b706a60c7c6c18b5d171e233c05980a3077e384c066804e81af375453a868d1b321ea465c830d061231ac2818cf910ee1f442d182f70f7e0acc1eb8129054237a43eb806d149a134c62b8bbd098e119472a872d1cfa035c53a82e90566138c2638325063e110c1a2845d0766028a06bcd8316ba2e3c46780b301ae0efc709804f07aa2fe206bc2b309c609542cb826d04ca2b1a03bca6f14ea0bdc3df801b05660f5c09482a11bd229e403684d305d237543468d9917c61ea465c830d061231ac2818cf910ee1f442d18c57177a29ac5368a2109c6131c2328e5509c20fa473e807709c229d4192831f08720c2c0a68c2c80ef360c5ae8b8f0f4601dc0a6843909520c6c1a2830b0b320fd41fd82c917f20e54731847b1bba37cc3d3807d17b6384c444896114e103365fc83d4816f0d1418585990592258453840b39cc601f2051c255016d01f62888a3f014501de53a88c5056901564448a2317e5006e53d801b14da29ac2728a70809f198c111401b94f629e406680a514ea0bdc53787bf14da138c263801b029e09443f88b7314e2080415081e50b9e288c10d806d160d006e5398a6d14de29ac2998e131baa2f8c3d48cb90712360467c8541061a28845fc82e118ae2ef449885a308ca366472a8c6b07aa198c6c58da1024229cc5368a6f14ea29ac2998e13019a02943df82f71baa144403b800d05fa061457d85ab0b2e013c2cc83f507f6) (q (ReplayFast.packedGroup 6 0x2ef44c885a314de03045388dd519f22f8c3d48cb9061a31ac2818c57177a36045358a6d144229bc539801917f20f5460c8569030e26e43f7809715da37746f48df30f4e365c2328e55005a013c70983890a8226442d187a315822d7c73187e518fe288c2e78117129219b4666804700a630a413a87c70a6a0cfc13b8b930bca0fb443e8408818339f463f85d7017202cc53840bd9baa360465c8a71199a335c1e68d8b18322f6c3d18ddd15820fbc3f28735062e105c3168e75100e2bf44678dff1c022a9c06583a104fe2ec45f540b99972315c5de8cc101720f346668cd68173398c6ea84651b02395402d40b394e626e43f7856905ee025c4eb8a4d057a160a04bc0a51122165c614834700fb20fc585404f8bd61fb200ec17102b60c0c00e402d94f200b443d8a6d003229ac2888a6f009e09644578ac50ea500b653c8dd517c61ea465c83891b0233e42a0830d14de29ac5368a2117f20b8462b8bbd1322168c660801900fa241c6668c7f06222e845c28c1914e61efc28884e30fe230ac73e8d8119f2241c65c8ba11b1628fc7098a711446173c3f781711baa119472a85691372398c0168ddd131a0fbc17b80a500e21e3c4488adb19c624b406981c903d21b8203ec09718fe39f45378a6d1baa2f8c3d48cb90712360467c8541061a29ac5108bf905c2315c5de89910b460f5460c8a3f1c2628d451d8d8b18d614442328e551cc600b46ee83ef08de324c36e86d10fb201f46f488ce814b29cc2cb8c75068e1a444178b0a812f29c400c8a7314d615a45378a6d1baa2f8c3d48cb90712360467c8541061a28845fc82e118ae2ef44c885a307aa30643f789b909fa28fc7098a351476045c63589490a2211943368e550b9e288c63f8e631bd21e8c56087e5012e288c2e78187097e107c2888c01093a165c02b834704da09941fa833d161605fc41f84571852279c32940979b2e2bb46ee832d1be6014c3d3896103920cfc3e38b93052a11bc1468ab481130f5442c8cb918d6140c6608ba1011204fc4ba408999722f8c6358503198229ac1ea8603174101de3e9882d0d21013e53987ef14d6098c128839d0f5e096200ec305165d006e3248a5a803329ec027830914f2006c0448019065629b400e8599017229c200eca6b14de29d400d804f011229b405980a5003a1414285801908421efc56f832b05d2131c05e83410592112c5388a7504220d441a980c110f613945118a0f08b2139c27b884d00ee08241058249029a293404b869c817321ec2e78a0f15a6228a052ca6b0036013c044801914da107c73e84651caa02e4066859914e2288c05240cd94d629bc00d804f14ea29b426382e901721efc1a280bc8173045453840b394d6006c0278a7501120064536832b10f60ba453881150b9e283c2d5859915a6228a038ca4d00dd006600d804f14ea0224537801900e2131c3ab85990e5a39f42328e5514e202965358a6d14422fe45f187a919720c34635850318ae139467c8bbd07aa29ac2728cf90b9e29d43468be30f520c342818c57071210144988d9917be300c5fc8a2110f624ec13a887d18fe10244f6836c80e329b4535801b022a29c200cca6f14ea131c027872d1cfa29ac00d80890f7e0ba45f187a919720c34635850318ae1a342328d991caa0e245368a2101660b1c1628019125a007405c850b0a0a02f427d821101822fe41fc80a5179e2f7c2028931180603343df831f00e2134a066c47b06d903060f2813914e20aec51182d0817b29d403680b4817329ac00d804f14ea29b417485ab003b045453840198032007434e40b394d629bc00d804f14da29d426387bf05d20d0403680b3016b113c354407186320c7418983cb156e01c422f8077041502ce08a8a70814b31ac5f18a6b14420fe45aa878b19f21d142728cce8113006c43d8a7514de131c53680890b3202940598a75009e28fc28882e914de01b44158378816702cc052841f1cfa29d4027868d1b322f8c3d48cb9061a31ac2818a4119f221dc3e88c57177a29ac00d8a6d14422fe41ea8bdf180628fc2888355069e24b405a8a75009e02942108a6f0f7e0ba418f8afb147e14441508378816b360c23d82830f4a1e3c666874481670d0c164896114e1029653a804f14de02242cc8be318d6290467c8a6b003629b45108bf907aa21ec26380b314de29d402787bf147e1444174806d014902ce0598a75098e1cb473e868d1b321ea465c830d0a06290467c88770fa2315c5de8bdf180628fc2888355069e24b405a8a75147e14443df82e906320c7c4388afb089d02d66c1847b05061e943c78ccd0e8902ce1a182c912c229c2052c2f706f20a82044ca75009e28fc28882e90b5501de126833680a329cc2b48866809f29ec53c8a6b14da013c2728a70809f29c4537804f02e206240c28abf030e39f45368cf900a236646c087a919720c34635850318ae2ef45ae83890f8224c453a8a7314d614cc709801b0d0e33042b489b90756248c2328e55070e398c2f387fd04f2141c63f887d0bae14bc5d08d8b05a637a43eb8ac10fca1cd418b84170c5a39d44038afd119e2b440b78ccd176101462888a3b146a29c45378a7514d6006c2638051048a04e417b40518b9e288c535888510f629cc2b489b90756248c4d6839d0a46305417987fd0b6e12bc14a88ad17b1013e0278a6b14da) (ReplayFast.packedGroup 6 0xf4c44340bf94d616b405f4199857216d4291417f94e629ac2b489c10b4216b41e9415b94e6338c67286850aca1d043ef41558f2e19da0a3cb130f4d04de6f487a2817302e4290413597c206645ee40ed8e7624ca032ca6f039a01940e040d794d629b45108bf917c633041708a6e80ab015453c40bd94720c8205cca730f72273c35f40b397f231ac65c8be30e8a0f2204bcd8107aa362c1f78c7f010332e46358ccd0e8a29c455d846e80b7045c53c894912ba29cc4df85690b42261434884cd0a6a20bc41281dd18520474296402d94f6002200ccbe317f20c445c24009803229b402d8a6f005a323c0408a7114f221ec4a48a6b022e221408a8a230b9e2efc2dc853507a60a8c0e4858f0b52047446c88d51402226445089af08e614843a785630c4200245d1408194e2016c53c887b14da00644a48a6b164e28d451d8117110a198408a8a230b9e16e415185350392047446c88d50e36148401e85750ac61674430874f0a7d016e5358a6d00b61394538405b817a00b40698a6f0f7e28cc53c83d714da29ac00c8097022e0acc2718a71022a288c29a805b06562b7c21088e914c604d4040888f07a61204076843880b732e45f1802d061231ac2818cc1199a335c53c8a71144602f45378c8f1cfa375404b8d830f520e241868c570f8233e45de89910b46034c3df8a331bd20f5c5368a6b00320acc27184651442395430a8e6301ae016c08a81170a6a29e42e783d701a60acc27185eb028e22241df80b9165a16941bd405b9c2604dc001813500220bdc1b987190166016c52a82c912362d54640828a81af29c408a81170a6a034c5198a7912920f5c06b8a7914e2173c51185eb111222cc1648447149a30dc2cb40d781ae0dcc1e240d794660f5c52680d6826f1ea465c8389061a31ac2818c570f822ef44c885a303be1f5c56087e50e6a0c5c20b862d1cea201c57e88cf18320f545fc40bd94de00b46ea80971b062f8c3d48cb907120c341848c6b0a06315c3e08cf9177a26442d18a6b003229b45108bf907aa362c60c8ae11bd21e8c51f8e1317f214446478e7d01a633e453c830914d631ac2328a211caa2f8c5388ccd18fe398c05e842101c2244c09a8635119e0c542018aa712ad02f63df8a7901a60acc2718615017904d63df8a4d14661892099c8a50a4504c6160887c825712cc32e412983ca292a090cc7b042a0d82066c14903c21bda060c0d30541025e016809706110076286801c812f26e400c87ef019a29ac2b480c114da143453c8097003203345358a6d018229bc0168a7101a629e44a4850d022e1fbc08a80db065625a42c185e50a5a1dc409082c9088e2932090ca790b9e1efc0698a3307ae0acc271850d1372045c3f7853501b60cac4b48583024214b42d2805d16fd048653c8a230b9e0f5c15984e301a61efc286861501722cb444785a512f2072208aca791292223452b40db93be223c53140d385660da2066ca6b14da03342728a70819b29bc00c802d14da03044dc87ef14f229ac2b480d3012e29bc00c802d14da030453580d308ca398c5f187a919720c34635850318ae33e45de887714f2013c7098a211caa375415983d702522fe41ea862b0b46033452682f71b2e31e406d40cd94d629b4537802d0032030453c804f14e20acc1eb81290f7e28cc08b80d6812f025c491887b168e17942d785cb0a460334556877b0ee62f544d1864d0a3627145f440d794f2173c4a48597068e0f1444889610f8e09dc2f286ca81a70bbc0c38846812f248c2b48583012d03060168309003229b40168a6f018229e44dc8a35147629ac3f7832b083e1efc21080d7168e03342ec80d314e1035e5208949147e045c28882b307ae04a45198a4d078a165c448834714e2173c6148b0b0f8e20ec365857d0d5a154a060ca7914de00645358a6d005a2c9c51a8a3b0fde32340608b47019a176453880d3968e21ec4dc81171446173c442853503920a8c32e811d0ee63052066ca6b07a6221453840c1803229bc0168a6b14da29043df84e305660f5c30a812914e202f651983d7129228fc08b8511144602f416487c50f8e111c29a8a4d0b2e0f141a3889111f616fc4be82b8817b173c5118949164e30a4392889113ce14b452a8081023a0e84534828a8173173c5118a3307ae0acc35682dd0a5a30a40e482c90f8e111c1e985350542169402e8978812f26e43f7899f13be025c26440b387ae113c1e540978f5e1dda044cad314e101465f18088805b00b453d4047923a29c2016ca6b14da00b42728a70805b29e400c8a6d14d6011c538802d144629cc3f78051168e045c43d8885177e018c4108bcc808f29e4535801914e629b4016804f1c26011c2868e7d0a0a142c53787ef1baa1ea465c83891b0233e42a084651caa0c342b489b918fe398c0ec8cc118ae2ef44c885a31bd202f4188404794f237545f187a919720e246c08cf90a820c345378a6b14da288400c804717f20b8462b8bbd1322168c00e8a71005a31fc1888cf914e6013c7098e7d016602e2023ca791baa1ea465c83891b0233e42a0830d18d6140c62b8bbd1322168c6608a7314d615a40168a6f003229b42328e55009e384c023850d0a16141473e8e6318fe1fbc4dc85d71bd202f2023ca6b003229cc536802d009e384c6ea87a919720e246c08cf90a820c34635850318ae))) (q (q (ReplayFast.packedGroup 6 0x29ec53982f514da143451189bf12ba1fbc08b8535023229cc17a8a6d022e29bc4df888f0a5a0f4c33e8aa10ea5046614a8a63137a27fc4fc8a3b12e225bc26a89c90c790276010806f19f229e406d8e1318fe37a4666805194d631ac5f18b5f17f201446c087a919720c342818c57177a00b40cc8dd5183229b45108d8b1b3236840a08ddd028e2b841c485411322308c09b8afd0836398c05981550f2a2f2c04e84650fd239d472c833a81b700840378cf914d631ac5f18b5f17f201443d48cb9061a140c62b8bbd1b02362c57083890a8226446118a6d14f200b45398a7b1cfa25740cc8dd5183204640108a6b005a29e453d895d14da29cc0a187ef05ea045c06d851100b5046653a8aed0fde0bd408b8ddd18fe036c2888e6300ef29ac0168147026e384c57e841b033237545108be31bd237cc1168dff1c022a9c1d088ed12ae046c23781b70429016e536811714e60bd429a89490fde016c5398a6d022e046435680770a5622440e9405b8aa60a8c296805b108a1dc4308883f07e501de536811714e61fbc4df856902321ab403b852a828737a4010806f19f229ac6358be316be2fe40288a6d14f2384c63f8e631b02362c6cc8da117c61ea465c830d0a06315c5de8ae1071215044c88c2314d600b40cc8dd5183204dc73e8a21028237740a38df315fa106c232821502862af20ccca73137e15a453d892310f628143de83ab0c720a520a1c2df02a9048643d8a2681c32814379885e80df29cc53d806f14d629b42998a7881af1e5404e409f98fa0482037c02104a200b4535806f14de05c4124834714f2027c2868240813f29b453d8a7114e629d417a8b0b0aee25744d882410a22298c0cc85a880df067c0108251044a0dc41248347029e235c04f82f7005a11946ea8cf91b021ea465c83890a820c3406b8a8b177a26442d18a6b14da288453989b114f6257473e8a791cc6384c5378c7f120e131c0a1806f062214bc5388ccd054228dc0708de9187a01b40cd816f1832225c6ee813703be051c6f98afd157a0862112c021005a29e45378a7b10f609445388a37144d087657e8219883608565e588f30a2208720cfc50d02d1066e3bc8b0a833329c44468bfd0a5903f653d835901f905b653d8a6b0a6629ca010ca7b14f200845358a730a6629b205fca6b14e617ac540864d0c96245c2b48775017e29ec16a8a3f137205b40cf867f12ce224c4888a0b0da614f20b6ca7314d617ac2f789170ff20662010ca6d02da29e453a8a7b004222f4535416d94da29ec537802114d629e45388add19f236045f187a918fe076455187890a822c345de89911baa168c0b6850d1cfa28842328e6312ba39545938e1317f20c445658a9d117a36646f4819a82db29ac5398a7b14de008453c858706b2157c15d896916b6259c2a9832b14e21b94511816d14de29e453d802105ee29ac2c38359057605c4597416d80ca1dd44dc83d3042a26b450b855902a20ae42a3827304fe113c45b816c833737546c58c191b4204dc3e58bda83032d746ea8d8b18320862010c0210a1a29ec2888a7914e629ac0c0802114f6144453c8a710dca12ec5368a6f14f629c451186e50b9e05c4128870b165609220c0c2cb0342282c5118a7081c329bc63f801880cb29cc535877503122db40c0402194f229bc63f806514f629c437280211baa089453d8a7914e2288c3728a7314d61214537819b05961dd42b489b914da161c2e78b5b01c239f40298187041219ec4de8a0b13fa285c12e821314761c0c48f8b2b0e3e00ec46040e1833629ec53c8a7118fe31ac2eb86e5004229bc3d481d900ca39547098cf908ca398c070422594ea0894536822b94e629ac53d8587022a06a2112ce131caa33e46c08be30f52076455187890a822c345de89910b4619e409b8ac114d629b45fc831114422b2c54e8aed1bba051c57e80c9003a39f20c0ca7314d606240c281810426113c63a40e19bd236045f187a915461e242a08b0d177a26446ea85a314e229ec5398a6b14da2fe4510858715962a746c58c1915c203846d08d99022a06a20cdca6f04a21d4a0b6ca7314d61dd45b68c530fa6084a082c41b1bba37cc116406594e629ac53c8a7b14e21b945378a070976144453685cf14461a84447888d033608ac5358a7314f629e453886e5140e288c350888f111a066c6f48d8119f229bc5f187a918fe076425d851114da28841888bf915962a746c585cf004237540328da11b3201e4082406594de29ac539822314f6223c446819b19f236045f187a918fe076455187890a822c345de89910b4629b4510831117f22b2c54e8c19026e014c5388a6f14da173c53d8a230dca384c73184c7047e1ec4595885b1212194c398847100ca05b45db81df044908ae53a801d020908966ee88cf1be62bf420d822c820b29cc3f78a6f14d6066c4d88a7b090a1b94111856907a613f42a78251020a091a00dc01b14d9088e0c48171110d071e0e38a6a84333684070421594d616d4323885b0dd611da109ca73137229ac3ba841103310826538872b0b9e1c7c4dc81ce840b09fc139845883d309f41388458838f16d40e3419994e629ac2b48775139606620eec3d904b613720dfc73918cd06f63c781b7879e05520d4c2cb16dd067e1e9896c82ff29cc535817f110d0676535877510962d2c0ce82b88337) (ReplayFast.packedGroup 6 0x45c1e984fd054626942ec829d096e234420981d10b81007601e8a6d14f229d45388a6f00360074115403d94e200f400d8add14f100f602f8021047600f2031c35902b900f66ea8be30f5229bc63f81d915461e246c08cf90a8229ac5368a2117f20c445658a8b177a26442d1805f0042144401e8e7d003607945388ccd153a362c60c806518d602fc7098a7902ea08ac72a8d9900c636841ab406580ca008402f8a6f14e601b453582bb14da006c5388a7b0a2208c401e81e514f2288c2c385cf06b208f425d806f003600840f28a710b9e29ec51181b90e161c7a037c69908262554583815700dd019601082f70271018e731846517b5017e535805f003629e40c08a7080bf01dc02f8a7114f229ac539801b14f6288c53782cb004229b42c385cf16b6018c032801a80ef017c53c8dd519f236043d48a6f18fe076455187890a8225ac5de89910b4629ac539801b007a29c453d8be318d6175c1658e7d1baa36045368bf9017e05fc2c3822b138212847098e5516b636642da8a9d1396362c60c887d1b4204dc09e8ac11bba051c57e80c880bf29c453d8a79144629bc00d817114e629ac0108a6d0b9e017c031c59703ca2cac63a870b06ee23da02fca7914de29b453885cf14f6288c0b88021003607945398a6b0b2e15a459587090e02148a01ec06314d629b453d801b14e6121453c8587004207945388a23007a179c02b859900f20b2c2b487751372154c5ad852d0412217c4de896113fa135412e8213045e1c0c48f863d008e0a1c3a7403d80c629e403c8a730036143417d8a6d14d61dd40e38a7b004207945388a230ad208242c38a6f05962d6c4dc85cf090a061c20f8737033a247c02b87d30b320ddc02f8a9310be26f415c878d13fa00f412e406f8e0619d2031ca7902da29b200dc01b14f1006663f8a6f14d629b4510801880b730f448383d4803729ac01081e5005a006c02d8a7514de29ec53982f514e2288c0f1823b03c229044ae89b10fde2acc47482e50232238c3e7858903ea1fcc615811a80b7078c11d81e103ca09ec53d8a7114da31442e78a7b144629cc520895d136223ac5598c2711d2167c2d38c750b321f7430980b880a729ec03786428037008453d8a71144600b40f2801b1112014653d8a3f12ba190a00dc05114ea29cc0168063004229ec5938a3b146a360467c8be30f5232e41868a6f18fe076462b8bbd1b2e2d741c48541132219b46018e13199a330466b8a7114d629b45fc831114422e141d68aed06ca04dc02d8a6f00a229cc53a802114d629c40318a7b164e28ec51a802d05ea288c0f28e7d00a6061c4ce898b097e2b144fc801d14ea29cc53687ab14e2173c3f789b10ad213f40b7801b054616c40d8852506461dcc01d8527025d016e02d807714da29d453987ef136229c453d802103ca29ac4fc896f0c7a214c2ab88510e9e011a03bcac510f6223c6ea8ddd028e119400e8a7514e61fbc4d88a7b05ea0f4c73185d9043a056c0de405b9b0233e45f187a919720c345378c7f03b2315c5de80511b2e2d7453a8ccd1982335c5358a6d14420c445fc8b85075a2bb41b28063071215044c88a730cda300c2888a7118d602041e78e631bbe01da028ccf917c61ea465c830d14de31fc0ec8c57177a00846668cc119ae29ac0f081e304f629ec031851114da28841888bf9170a0eb46c08d8b15c20e242a089911846131c028805b02e229c42e78a2303ca0bdc40b81390ca6067a02dce7d14d629b45108bf91c2633345388cf9005a2f8c6358081012e06645d48dd5026e37740a38afd083602945388a7b005a016c53540a5816605540eb8de901ad014603c802114de29ac53d80630a22266c0168a3514762c9c0c384c1133a02947098c7f199a29c467c8de900a102965398569136229c453d819b112202920cdca73136215a427e8a6d022e252453d82f503ca29c451185cf02de2b144fc801b054619f42d883230baa055c01d88c30a3a31dc1a38544803729b44a48a730ad217941f6801b154905be34081f703aa0c8a031cbe30f5232e41c48d8119f215041868a6f18fe076462b8bbd132200840f28a7114f600b432b8dd50b4605bc33c813714e629d43f78a2312ba190c4478053111a12ec4ff89b11c2633346608cd714d629b45fc831114422e141d68aed1bba051c2b4806309fa398c4e189c5152206f40a0416f833600840f081e304f62f8c3d48cb90712360467c8541061a29bc63f81d918ae2ef44c881e514e229ec01686571baa168c511895d0c86223c029888d14e626c47098ccd1982335c5358a6d17f20c445108b85075a306409b83d30342269c2d485b102de398c0ab8ddd028e05040aa80b302e20bdc09c819f80da2be40d181c0833701e45f187a919720e246c08cf90a820c345378c7f03b2315c5de8991004207945388a7b005a195c6ea85a3199a330466b8a6b14da28841888bf9170a0eb460c81371b16061c2868a2312ba190c02988e914e6384c040856910e637740a3819b02aa02cc53989b10fde02920cdce131cc605020c0ca6d028729ec52085170b0e1ad435b8c3e8283119410e411b8cfa13ca08cc95d0f69036e13386a6813b1e8c0c089130d0e233a010ca6b004229c453684e514f5008653c8a6b004229cc53d853314d901be592863e804329c4010806f14d600b404e80db14f2)) (q (ReplayFast.packedGroup 6 0x16e1948a7280870a64144403d8a221c9a016c40515d500265de887715d5001653d80051482002200dca7b13f22864320400994d600240028a6d14f200b45388a7b11d62acc4468834803311c45c7400994e229ac0028a6d028629e2002ca7914e229ec002801915ba002200cca7914d6010c53a8a6d14f6281443d81170cbe0a52002cbe317f229ac5368a21003a1ea4551896b0f1233e45de840500862bac6ea85a3003231ac53c8a7514e231fc1888acb14de33346cb8a7b007a14447318005147e384c00d8cb900b6020463c836f026e37740a38afd0836017c5378005191e39f202fc05f02aa37a46f9822d1bfe380455388ed0742239c1db8957172a1c4a00dc03d14f628fc709804314ea29ac08b8a791baa29c42e789491b2e144467c8e63000a161c54e8c79003639542328c8f1bd2045473e809d0352360a00dca7b000a0acc53587750dca29e40218a7507ae00f45938a230d06281c03789b311222234296817714aa047454b8bd70b2100665388a6d008629d453d8a7914d6018c016801910f622140708076803333e45f18bf914d629b4510801d0f522a8c4b58bbd00861e242028aeb14f229d4538806300b6006c6ea8c79026e29ec01e851100e2333465c801914de05c41288d971cc6001451f8e1300fa29ac5388a6f02e229b42e78a23129200140b481e500ca205c2df827512fa23ec15c407d9cfa37a4256814f00920e045d388cf0f1e2bf41b7810480e329bc0b88a6d1292205c4be406394f22b7453d8a7914de0944511803d0a220014184895d00de22441eb82b300c61d4a021ca7114f229ec021807115ba002202dccb914de2f8c3d48c7f03b233045fc831100b501de32f8b6e80e329bc53d8043140a29e4511887b11ee079401e807114da173c288800505d229b417b87bf146e0de42d5826309a616642b58ad3113604ca038ca7b147e00f2021ca7b000a010c5368a790b9e00243728a2300e229ec01e8511000a28fc17483d711220f12038c67b14de0bdc0698a4d055901be53d86e51065010e6ea8cf917c61ea40378cb9061a2fe45358a6d1442007462b8bbd10ee010c1ea862b0b4631ac002803d14f628fc6f48e1314f2173c1eb82e914461a342888e6314de31fc2638077078a0de42d583730b32293413a8597068e01c44a88ccd0102366403989ed0cc602dc6ee87a3069e051c5ca84250e26055402f8c8f1cf901e655a88e110f901de002803d14f628fc1eb82e90a2222441e24043807a29ec0028a3f05d214441068a6f008629ec51f83d705d214440f0844f078901c6536807d185101be53d8a79140e00141eb82e9007a144451f867b11220f12031c1f303e20e3201ec063007a29ec0168a7910f6289c5384063807a29e456e8a70807b3754002803d14ea1a346cc8be317f229ac5368a21003a1ea45518cf900c632e443b87d10b46315c5de8cc114de31fc188805b0cc604dc7318ccd00ee31ac04089ed1bba051c0378e131bd237cc0388a6f191e0012038ce7d0282055455e82f701a637fc7008aa700e20e844ab892d0e2501be6ea803d1b3233e45f187a917f229ac5368a21003a2a8c0318cb918ae2ef46608a6f18fe0c4402d866300ee02044f68ddd028e00b44d98a7914f629c4511800514ea1a3443b87d10b4604dc263895d05d2398c444853312e6014c6c187a50de61bd4529879713ae119417b80d300de25bc1ee8071057601b43a88de905921e5409a83410616106c10a83b907ea0d4c2038c5b014501de01e8a6f14ea0014021806f85ee1efc060406394e229bc0028a7914f6288c2f18c8f1cfa00f453a82f708ca39546ea8be30f522fe45358a6d144200745518c7f06222b2c545878919f22ef420289310b46161c6cc8e63153a198c0378e1317b6377423d83090f7e034c16582a116b60aec031406f94d61dd40028a7914f6288c1598a6d0b9e1b9453a84c70b0e0ba444480fd127a17ac213855d101e258454982c90c5e15e41da846c80cb2244032403d94d629b401e8a7b005a257453c8117136601bc01e802d14e200142868a6d14d6045c53d895d14f2288c08a853514c623a4444843280df16a4356852d14e229ec08a8a6280cb222450f403d94e200141eb8a6f191e29ac5368a79000a29ec51182b3022a1b942c388bd07a623a425d85a9093606440ff843a804312e41a6401d85c229ba00dca751b2e132a002ca6b14e600f453a801d14e229ec53c801b0042079403280050ad2288c3b4806f0be21d743aa875f10b626e40fd81ed0fde17b4294847f01b501be00e8a7b148229ac01081e50036007453c8a7114f60bfc0df8967184d019653d8a2314821fbc0ae8a511046319a002ca6f003a006c01081e514f60014520882318cd00765388a79003a14442868a6d003629ec511803d14ea29cc3f78a6b0b0e160c0ae401d94f6006c00e8a09004229e443d8ac480bf119410e401d94f200f453a801b14da01bc53c801d1cfa33e402f806480df08ac53840659caa29cc5368a7b14d614cc709803d14ea006c5108bf91baa19b46cb8d8117c61ea45388ccd0d121a545378c7f0a820b8418887d1154625ac56585a3177a2a7433c8aed026e3774560814715fa032202fca73007a29d45358a6d003a29ec00d8a790b0e00840f2817514760bd45388a230b9e29cc537822312ba26c43f784850ad2) (ReplayFast.packedGroup 6 0x286c1fa8c4509b629740658390841b29ec0df800504a61b746498c910daa08344a48a6c841b29b42e7820d03aa07c427188910261083643d8b3e83e3029c2718a29172e2abc5dc4135955e032a005ca7b000a29c40df8a6d0b9e138c0058891026a2524098413583aa04fc53d8891158a02cc4ae8e5512ce25a422886dd14e22e9c63f8cb9075233344da81bf03c607840f2844503be001470980fd1926324436a8a751b3209ec6f482191baa0f6c22782d914e636045fa87c10fa204d45ae8bbd19f208ec2fb87871636069a005c00514da29ec059896903ca29c42718ab1192632440ed86d50dba08340058a7b1562324c64881db0daa1b74106887b14e2173c0df8253014e0f6c45788ab03e2142c282821312ae10941bf892514e626e44a7892b0d7d07c636e8c9319221b544388c1f119229d2098c1f104ea04c210cc5cf14f61b74239859514022b4c01dcc930076324210ac27b14f62fbc1e5421385620e7c1cb420d94e2173c53d81bf033e2e5c05383db02720ac451482bb12ae0a2c2968a5d07361a946228c1e816729ec53881bf03ca001436e8c9319221b540ed8ab1025212ec474864309ce029c1ed8811072203644ab842514ba0e6c622885705d602cc3e28a748413222453d41ff94c629c201dc935129a00ea0cdc1bf033507ee6498c91128610020e2c6f1037e18fa0cdc5350c7d04fe09f850d088a001453d8a7910f62c7c4448891030e075412985bb014e0f6c52c80f303360c14181834702721d2c0e2881109c607ba0fbc0a7030107ce53d81bf03e906ee13a887c827f07cc53a8a7b14f2143436e81d51926324436a866f08a200141298a71037e07d44b48967027e1bc405382f703ee29d42608187046604e4536806d0b9e205c0dd41f79666082c1a38493008e29b209fc1d514e206fc1298a79030e2a3c6248243158a29b41a385cf0c8a011c1be8493051e1a3c34b84cf0ae61d0c09f838314cd06ee32981ba83eb190c0478c4883e729c42868a7b14f2061c0df8a6d185225243e2800510fa205c2df86f1189107c653c895712ea19842e381c9014e0f6c3704015801a00545f6415594e229e444485cf02a907be1c88061155e2922032cbf9014a21b45a2830d18ae29b45e783e715c623bc5fc8064806b0bc40208185006907765368a790b9e18c437688cc83b3290413541d794f2173c5f98b090d490716539856914ea29c43788a6d0bd229e448c8949171a065c30c89b90fde2612084c3e303dd035e62a80bc817702ec08081091509023e53d81c70709016653d81c70d3d00f60b680a704a600f427180ac807b035c4ae8a6f02da094c05381c703ca01640368185007a02a404884c7038100f6273803d091e296447b405981ae25740e381c502da04e41638a6f02a6131c0f181e103ca035c4ae8253014e071c0578457011e075c11b818913c628fc5ab805883af05b409c8a6f098e054c16380a704a602bc22b81e3011e02a40f081e501ae071c28e823113c601444448a78838b07840f284e7007a123c5c440d794de05b412980a7038e06040a684e31586080405480af012207940f18217038a078c2718a6f065631a409c8a4d098e035a0e2c1d702da094c56181e514de071c0368185038a2cac53685cf14f1075e09c82ab18d210e4047819103ae147411b818913c62d3451f805980b229ca0ebc1e5038e2cac53685cf14f102c60b68253014e05342718ac304020794058413d94da173c2338951027902663be845681230264048820080b3029c056813911d214e402c41d582da00120e8c62b026d02c610b8046815302a405841c7944629e20dfca2314f106f609c8ac2837329cc6c1868d124e1f420dbc13914ca0a820d8c34908322a7a0d4c78b026d00960118025003e138c1534177861a315c4da8c5f1429028e5ae8134813b2f2c3f4809d014605da0d1c679019106860b68b970c4e0aac09c419f85562e5a0cec2a313a20b8a0cdc50d060a0c0c24a8bc6816302c41004199990231020c0c1e116f902f665c8bcf017a0b3a083c50310da05b465c40ff8d2a1e243448cb9061903be07f810701dd05fe3318b71171d032661980c882ef0fdc288831682eb24dc41c413598662e3c09a416f8b3229b42e78630800f001c537416d800e29ba05ccc33017105a649e85eb0dc50576404880313362654531415b9cc639542328807064d028e20b8465014505562df8542828729ec350848f1122231a077c0ef150905062778268827b194424141379866306409acac1119e2bf405fce6308ca02fa060cb8f025d02de6378097016e0302099c5cf1446234a097c0971756051c06040eb81d61f32091c91715cd0476511858480cb18cc03240b38516246a03cc0b300f1046e107809e80cb2fe45368bb11352019208cca7514e619b46ea8bad178104165aa8ab901c103f61d4876681c3315406dcb810759035e03681c0811b37a404640b7919e051c34380b6811b02340a38df30725032646780c081732b0405c40c195822bf405fc8070f6e027405181228173233c3f28afd013a201c0518aee816f37545d540979bd2025a059c8df156902965378b45170d028e73a8784813b39f439a40978faa1e8a046cbb71bbd02060468a6a80fb0b4453d407784ee29ea038c29514f501be4358a6c80cb2e1453740638a0a077202fc34314e9)))) (q (q (ReplayFast.packedGroup 6 0x21ec53c400f814a2fe2005ca6f000a002c288800f03ca1d6c515400f94da29ec009800f065629c40df802f14f6004c43d8a78805f1a846498c910daa086453c40158b320442009c01314e626e4007800504a6002c288879f14f6290451f8a3719f2312c0f281e1002a00140058511016600bc4f140158b2e29b41a380151336123406a40158026360463f800502da32e407e8541199a0ea422889070dba29c45d389b5177a264453d81bf1c260f6c6ea8c6b00161444222834714da2fe40528bd310da041460c8a791bd2077c2e78c33119e2bf420d801504f60bac58d85bf0375003e53c8a7b000a002c2888a41145629c40df81e5164e324c64886d5001e21ec350821914d9003e6f48451088a29e40ef80131b0231fc002816d197203f4007800b14f6290467c85410a2228fc5158ccd0752241c36e8a71174e26d45de89911baa30cc1ed81bf03c207946258e13147628d45938c6b14da2fe40528bd310da041460c88cf15fa106c00a827b05d6075c0a1828d00f100566f48d811b2e250408c8e630139003e53d800b1482061c64880050016144400a8a6d019a003c0088b1d0b2e205c0f281b514f604740058a3f14f504761828a891302266c02680d4822329e42e7847315a5035653881bf002600140798b39112216642df820510f903360c380cd000a002c288801514f628fc3e789e2819b002c2888c9103c203340d9823e8027004c53c4015800a002c2888014812b14445208b1680270014005851114f6290404a8013001e005c3a58a4d14dd0256005809514f6290400283df0a2203544a58a7113c60f1c52185990166165c5cd8347180d03560058a7b148200142888a2b14dd02ce0c28a6e812b002c51f8a7a811328fc53d405182da022432084e714c1002e0058a6e8037006c53d403b94f6079400d80528073136c10381030721008e53983df054228cc02086728017008c00586dd1926324436a8a7114f602545364023807229ec00581d5027e001412980a7030201445388a7b037e075453c888904a6029c0c084e3057a17340118a791112138c088402394ea09ec263803b004629b408e842480a301441ac82bb089e067c09c81f080a329ec00281d516ae0144539819106d6017a028ca7b000a07545ab85a914e629d416c805e8073014453d800500161acc356803914e206fc059896713260d640cd82bd09ce048453d80b30d660d6453889670a6a002c35680390336264c4fd8a0101aa29b2090ca790b9a048453d828d00aa29b2090c121052204a43df8c930d7a09ec26382f70076302c0118b788253044453a412183aa29e42e684e71922324c36f866f0f3611d4509877104ea04c40a04111927204c206ac9d103f6276c4548904816729ec0ea800504a629c40df800b0d5a1acc01c8c930dba324436a81f30c860efc0f281f114da025653c847300a9014653d800500160754129895d012a029c1ed80b30d661ab401c8a71037e17d40f9805109ce142c28283bf03ca04d41c840b394f2002c09f89b314f625744d088fd101a188c5318a70812b29ec4ae800b110229c2005c00b14f1024e04086a6811329ec0f285390037071c538400b94f600140ea811114ea006c16c805f10f60754005832b14f6001400d811114ea0b6402f8129012620ac04d81d500160cac53d80050036044453a82d900be04a4129820b0dba324c64886d508e60ba428585050422131c415808907660d1406a8a2f14e1022617483df14f60f2c04a859909ea0222049c32b000a28ac5178a7080bf094c0fb8b42803704446cc8a7500160cac53d813f000a384c0ea82530dba31fc65c83a901fa324c64886d5088a11445398d8117ea024c35886b30d5a1aec67c852d14e233342a08ba7037e298c4da87d10d261fdc5de8e6301aa18245ae846514da2fe4052886d16aa2504637805f1baa04bc00d8e54812729cc09f89b900160cac53d89a104d61ff40498a6314e1017e53987f7137229d426485d3059209cc02f835d0849024e005832b14f607540028253012602cc536411180160cac53d813f000a044443d8891111e223407283d30fea29ca088ca71001629ec0df86930419002e0058a70820306444dc8b5914e5032e2d484e1032226e44d98ab7055e29ca049c87b112207c201dc957088a324405383db056228c43708bbb095d002e536800b041a29d453d81bf000a075412985cf0242002c10685cf14ea29ec0df81d5000a094c36e8c9319221b540ed845110f611cc22c8ad30592166401d87bf098e024c53d887b13c20862049c1c51456142c28280d506820ebc1dd827b0196026c04a8111041601ec0808092819707543df82530dba324c64881db088a114410a809b012a082c03d849308aa087c06584e8824307c405383db09c622441ba8373030209ec0db8c0b00da2bec026812114e629d40ea8599129a131c61c849712ae109422c807f125607a44728079090624a438a412184ea1a94370842481ab06bc0da824881970884278403b94f621ec43c864113f600ea00dca7b024229ec4ae85cf14ea06fc00282530196006c32080d513fe00ea06ac3db03aa029c53d86dd1926324436a88eb0cd627a413a86a50d4628ac0fc842505160b241c8838b07660eec06a40cb827e00141ed80a714f625746498c9103b62ac41bb888f111a0bac45d850b0a0a) (q (ReplayFast.packedGroup 6 0x144453881c704a6029c04a8a6f045601d40cd8005136616a403481e103c60614526844f033d02562cb8a6d068e147c2e7804703ee155c04987b9027a15d441d8aa5035a1c92043ca731296278c53c8083806a290c0c28a6d00e6205c5854075845629bc00281890d5a1acc03a83db0106144404a8999131231242cb8a6d068e147c0438a6d0a3e078453881c71296231c4f181150f22290c2a98134810f29cc5368a71038e29e408f81c50b9e07dc114823304ea021641f813c81071acc3568083038a29e2041ca7114da1acc0e38053022a06fa03ac6b30d5a066c538808904d604545364069800a1444515406397ea05f43fd403f8a2216aa019cdd51cc61194060402594ea131c0d8401b800a009400d81a0804b001412f80a7003600fc0a784e30066021c01280870ff2001400d80e5152a2e5c15b8ae680670f6c54a8b97145203a4158808501ee05b40bd80630402040c0618033056a29b403481cd0356129c6228a8510ae043c2cb403382da138c0a7800504be029c05481ab094e29bc4268a85098a185a012c4a30065006e043801b004900ce48b8268803700143c8816d04be029c313801b029e138c0f280750a2224841008a7103c20f6c1b9844f14f205e44ea8597068e29bc0b38a6d14ea011c0fb82330fde2c2c39f883b0451006e31381e50036014a012c791010e00140b68627014e01d40f083db06e6018c2278179007e26e412e80250a2224842cb8a7904fe0d1c129816d029e029c27182010186189c0f2830900660ac42308b4f0716129c1cc80d1073e02ec0868a6d08a6055c0f44033810629e453881c704a60ad453680030066011c4a7816301da0bcc1024025800a05b405383db0c4e0784227803f04ba0aec1b989d500ea29e43c881e514e2071c47b8253029e138c100808711d21a4c06a8155037a102c2e6802501f60adc09282c304fa085c53a871f0fde07241be8ae7051a1a3c49484ed0f3504960b6840b000a094c0a780a709c60804041862714e207940a0803314da058c4e382f30c3a2b9a07dc00504a605b40a780a709c608041ed803f04ba030c041862713aa05e453881e1173a2f145788141024a049c622803314da205c07d885d02c509fe1a380b114d9021e002827f050208f412f80a714e60fac025814f0566251c5ba84e3040228c40438bba850329cc13f800504be012c5948a6e81f729b42a980fb16dd09fe0bd800504ce29ca13ec03d14e109e653c88d9143a0722091c7f9024509de251858114fa2da2071c4e300c2038c3e4814084e7026c06f427190da0412094c129071904ce5668949026502c60588a7a800f001c002426d921a2d020eec1dd14e107d60e381f480fb071c03e4101936604020dbc16d036d0676400819c84d7071c3034269865e29aa133c16d00bd098e129800484bb094c074403d800a00f453d41098a0a042212dc16d030109660e389cc817b075405e40ff81fe29c2128c3df014e0e3a045ca6d14f21e44271820b0402079404581cd089e29ac1ed80df005629c40e382450f0e173c549823b1635073649086b1042a29c206bccb901ad068e62b8877170505de2e781c8803f1fbc4dc81f28013119472a8bf9168a05b465c830d0016093c635817104a2007c0e68c7f02ee251c0528bbd0012068a128c4651caa2d14186814f18fe029462b886d177a00240648c790cf22d5425686551259093e5fc8b45061a0b5c62b8bbd0012032463c897b01c1093645a8816848b071c12240998132116a123c59911f20f1a0c6c18d151d091610989cc848731fc0ea8b10847f31fc0ea8cb9075105b60b68004847b05b40024119823229ea088c11114f501e603c8a7a8027004c53d40b3816629ea0ecc1d914f5005600a8a7a823b047453d41d383a629ea04ac09514f5071e0e38a7a82eb05d453d4133826629ea089c11314f508d611a8a7a80ab015453d404f809e29ea08ac11514f5011e0238a7a823f047c53d42378ae229ea119cc2914f508c62c18a7a845b2dac53d422b8cce29ea112cb5714f5088e3558a7a8443198453d421f882a29ea10ecc6114f508666288a7a842b2c8c53d4213926e29ea106c4e514f5081e5698a7a83f728dc53d41f994a229ea0fbc8fb14f507ce2be8a7a83e3132453d41ef92c229ea0f4c64514f5076e1358a7a838b14b453d41bf8a6a29ea0dec96714f506ee5008a7a836b279453d41b38de629ea0d7c6f514f5066e4ae8a7a832328d453d4161947629ea0aac96914f5050e002816d03c6313a0a0c4e3149d04fe0568c08826b29b45388b3714f1046653886f1038e29e44448118826326e431c411994f229b42ff8118825f0c143994129815a07ba090c5f7167a0a8a08eca79127a055208cca7114da24640b040cd819a1d6406681e50a1a28ac53740fd8a9629ea066c0cd14e2071c53d40d9889e067a046ca7314ea0f3c336808c81ab2bcc53d40cd94f623fc481864312d2259c4e88a6c80f3004c053825303aa224406680d5172e28a456184e3005e0ac411b820105fa00dc538808700f20ad2049c63d012503564448a78819b0bac53c40b3800a22440098a7514f2222452c83db014e094c05981d5019a07840f1823709c6204413d82010722036404382b500ba00ba066c25303aa2b0a059ca7114ea29e4444800500f300f42868a58805f094c0cf81bc8027) (ReplayFast.packedGroup 6 0xe6538802f000e00e467c86b1042a29b201cca6f18fe3334538802114ea001c00d8c6b061e0014053800b142a21b401c83eb01ca1e4453c8267006a0aec020802a8073006c635830f0016285400280211b2e29d40038a731b0226e43f78569128204145aa8bd3190215b45fd847f022e31c43488b970c3a29e408a8791022601da01bccf90d62001c10a8a6c805f05b465c402b80e60974536864f022a173c4a480770bca11aa014cc6b0a06175c1384021804200f45384021800a008453983eb056628c405382e90055008600280070042094c537823d09c6029c1ed802f14e200a40aa8005000e008411e87f9137200dc48b803904a6029c0c082bb00be113c2aa82b7172d00e631d89050dde29e201bc03d038e00a453784c7000a001c01083db04a61fe427180a710c6018453c820914da015449e85cf11661b8448282c9024e09dc23583bd076a01cc41f8340805f08d411286ad0d6629c40e381f504d6190c1df85df03ca03940918128805306f40aa802113a229b2010c01b000a003c01080e514e626e45cb82b11b02029c27183db072200944388e13000e3954635830f005231fc11f824303aa32e40058253005e142c282816b027228540db803902a20534094813f18ae0af449784f300061f0467c8bbd132233345368bf917a603845d88aa90066250459d8d990f1e1fbc1188c810ada15fc4ef40299c260014007802101ca36045cb82b100360bf46f48bf902da29bc635830f05ae2a8c65c876118ae1f040038e551baa31fc5e9800b030a315406b803714e233344c8892d007a2ec40ef81a88043009400280a706ea009c0108d81181629ba010c01b18d60c3c010816d19720c343b08cf90a82003c0038005014e138c012837504a606dc013827b14e200f40058de91c2639546ea802905ba31fc01b8a1503be315c5de8991026e03845e98bf88053006c635830f004205b465c830d0ec233e42a0800f000e001405384e3004a1e4453c837504a606dc013827b007629c4666803d038e05ac4dc82bb1bd2384c72a8dd503b606fc0388a6300ee0cac2e6802900a600fc0f686c517ea05f40a8805d1b32018c635830f02da32e41868a6f177a06144da803714720502031c931014500a6002825302da0f6c007801b0406054436286c90526089c01f80df0efe00a43c082490a260d1c3cd828f0e4101760e9878280a7006c635830f19720c343b08541000a029c1ed8e13000e003c72a8dd500c2038c281810703be079c62b8ce3177a2d540e8403f8c16186a01dc005014e0f6c53982b3146209f40154021800a0f6c0108a73056628c417480a714e200f4015ca73000a0f6c1338a3d00822ddc12e4021800a029c010802784a6096a010ca790f2226e435881d9004a0dd415082bb01fa09ec00283db000e05b41298a6d00560014053801b02da094c045816b14f226e4358802506ea0a8413d84e307b6001c0a881e7029a13cc362886300c2037c3a6807f018600a401382b505620b14518810316ee03dc01d83b30a0a008201dcb1b049600ec2638a6e80770c2c2a688430add00ae561823b04722b140ff8a71043216ac58d88170056277453d402b82aa084c0b781a6804b00141b9819e800f14440028089000e094c1ed80a709c6096c01d8a6f000a2484129800f0a22001c053825b003631ac1878cb9061a138c04483db1c2633e472a8dd500d2312c5388ccd038e00942cb8a6d17f20d1c16b8c5710da2ef47318465007e001449080890a22312c0128597068e01a453881c703ca006c0b589b909c6029c1ed8253032205843c88a590dce0e34463885701ca067c53a82b70b321d2c2a880930056213c2ab80df0e46183430f81cf032d00fe01f801b18d60c3c65c830d17f20b5c62b8bbd199a21b443b8a6d14e2071c0f2800502d626e412980a704b60f6c005851f0fde31fc5e980db0c56014c5c482d914f208cc10281f70109014e0f28dd518f2014c53c81e903d600140078e1314f202c42328e631caa37540be8de90171014e0238a78807f29d46cc81a304f62e2401e81d705b201746f486e11b02077c4968b5d01722d540bf403b94e60acc072826704aa034c5198041071604b43c88a3d007e091c07484a500d6037407a8b77029a0244057820109b229c41078a8501de042c5368c6503dd00960028253014e096c0c280d91499003e00d8c6b000a37545378c7f047e075465c807514ea366404180250a222484044806919f2384c0f281e303c2002c0078a71199a09ec5c48a6d17f2315c0d1803d10da0b640c2805d14f237a45e98bbd1b02205c0ef80db128230640fb8c33119e018c57e841b1cc60272012c08300ea001453781d5014e066c4d984e300a608dc4d0826305ba1acc03c802514de0014053807509c6098c21b8086804b0e341c5879114f200ec0568aaf048229c45318827059227d41d98024810f075410180b3007501e61ed800480a729c400280830fee1ff403a8a75038e06fc0438053086e01e2043c00501060f6c3fb87fd0336071c0df88e91021020e5378a7300ea29d400282d904cd01d6537819b136600141158a7100ea16a4288808900d2078404380050456066c4d980750b520224537806903c214445388a79012a252c4f18082812b29e403a801f033626cc2d4822b000a05ac3f783db14de01a40f2819102c2))) (q (q (ReplayFast.packedGroup 6 0x143412681c714f2173c028800d0022005c4848047060a00945378005000604ec02882bf14e20034008801700a629e4536850d049a07a40ab81c70b9e2424182818f002600841ed8b3903ae2c6c09e86a302b2057c0398575059212fc0c581630b16070453980f101f226e400283db02da029c009825314e2071c13084e3109a1b844de8c3109b100961ed8a6d14e229e42e78013038e075c58d853680430c140c7850d108e29cc538800d0022005c5368a790b9e14341268013038e159c0108599040e059401288f6804329cc2b38a71001a004400b830514da29e42e7850d049a004c0e3826d00ae14341828a7304da159c538800d0022005c53c8a6d0026071c4a48a75098201b424b834511ee116443a802080af081c0b2802111ed014e0028a7914da29c4286824d038e0334037811c80a300145368a7114f214341268013038e014408c80cd127a04d40f28a2b14dd01460288a7900a629bc00284bd05f629b453885cf0a1a09340e3818718961d2c624842906e60b1c17c8653184a10c422b4053800a01445368a7114f21434126801314ea057453781870e9631241b980c680a329e45368a710a1a093400981c709f2088c0288a7114da29e42e78a7109f229b4286824d0026071c1228c1d00ad014653a8949022a04d43af85fb0bee072c5314029800a00a41b9829e809f09cc150404b800a004c53881c7065620ac04d80508093001426f84a9021100c6002837305da2d9a015c00502da094c0154017800a079427c818c8027005c0098006802f0014286804907b61e44025843301e6196c097801705e61664537800514f204e4539850d14ea029c1ed825314e2071c0c3875314da13e43c389190b9e00d43298bc9097e00c4027800502da094c53885750926082a027c13d0a8a04ec268404b841229e2024c049041229e2024c00514b214340098006802f001400880170606278a022c92102aa14e2020c13114e500fe487874e807b29d46cc8a731b061faa019cbe7066500b608d853a80472d141868c57136a066400e401f805a29e200ac0eb0695003e01b8921000e2b340078a7505d200cc27c8bf1011e138c0de81550c2a1a740b78a6d04320052007c22b1242008c00f87ff0656003c30a84e2803f00dc01184e10456001c566892114e22fc400f40238006001c538822114da29c40e384f9123204ca007c03709c2003a00fca7309c61854007c921006e1ac415a80cb003e248401b86b1056a032c0808007159a008c007814102a2052401e8005014e0f7c35880cf01a20944178804104ae28f436284f304a6020201ec44714e210ac45181c909ea17343b782bb09860a8200fca6d000e1bec53981bd159a008c3578b3f01fa0862007c00f14e20834536400f806e011401e8155037a0cac0a786b11242007c01f84ad034a0a5c5398413001e054c0a0403f806e0114270803d0656053c49080070882139c53c8acd085629c2007c1c3038229e4536834700e6003a011c1c714e1007e01b804509c200f4195814f0d62001c0028195032610fc15b8023003e26e4209804904be0f7c154803e809301240b982bd102a1dbc1f086388047064c0ca8a731786008a024c2a5018a09bc15a4045807a053c002825f008a012401e86b1124207e43b58a71043e29b2024c04914da05540de80050bee1abc3b78a7104be1e1c2e485d1014e039a024ca7300b612b41ef8049007f09cc0b9403d9242001c10e8a71038e14e2011ca730096016c0a7825f02e6052c54d84e1056a2d6421180228077001c53c8de90d0e032201bc03714d900e60038b190f8e2dba01bc00714f22b340b689210d620b0453884f9038e023c2ca8a77123200d40aa822d04361d943a187470a2a0df201aca710f0e011a019c0071242066c57f8058804f2f7c013402f97a22e3a016c6871731003e4a486af001d00ae2178211014100a63df8c0a804f250405b401b82e229b440b8a7103ca29e42e781f700360444103816502be009644c8021913a1c5200dc599129229d40b3827b02720dcc1e1400f824229b2003cccd003600ac538816d1972001405380211b2e31fc0078025001e006c635802b18fe175c6668503000e29c40b68cb910da001405381c70042365c53a8cf9006a1ac4005825314e636045d889b90fde1be40ec854d12822f54195815508261e2c53683db02d6338c6728c81147215b41168b9f00c21d0424984e108fe1db416d85750fc21992012c029128236040138a431685003e010801b18d60c3c66680ff0a062a8c4b5800702da32e44368c7f0bae02f40168d9714ea003c72a802519f200d45398d810cda04645ae802e804b0014053802b04a6009c019802501a62912019cccd0036001c538816d197231ac0158c7f0bae002c5d8800504a63754010830f0a062a8c4b5886d017a00a463c80ff005a365c5ef8097001e138c05381c714ea3954539866d175600cc0a38e1307fe0f6c05f806114f202341048a6d0f1e24b43708bf2806b0014053802700560394521844e805f384c019402b807229c4017801b18d60c3c66680ff004229d40038005014e002c0158a71006d00ae01a83eb01ca1e44133802b14dd00d600d8c6b061e0c340108d9714ea001c0078e5514e63604336854118fe1f4450a8c57177a2d740198e1314f2013c536402b80820aec53c802b0069) (ReplayFast.packedGroup 6 0x2453a8a790006001c53881c70026000447b84e717f2003c67c80150f5a055401482bd02862d6c6358d8305ae003200ac00514e2000c0078018802329cc6c080110ffa190c06a807d06562f94263801b19f200dc3c38035048a05d460e85a51142116416480991876005200dc00502da32e46668bf914da008c6cc8a75001a2ef400e8b5d10b217140174017800a002453a8a79000629c400b800f0032005c00580091b3229d4001800714f21a1c6f48a71038e004c00088f715fe395428887ad1cc605542328029057a2bd45ad8e130372032200ccc4b0051005e0028003000e007c00580091b3229d453c868714da29c42e78de9038e004c00088f715fe39540dd8595199a2fe45a280ff02da32e45398d810ffa1fe47098afd002e14443d6807d017e260c5f283f108d2008c61987c10fa236b46d787e3175e21bc021874f0e41005e0028003001629cc3fc8e130fee1ff46c0800914f2001c53881c70026000447b84e7002e00640a181e1003500660028a71038e004c00088f709ce29b40b68a2b14c209640558174802f000c003801f15fa366453a8a790d0e37a453881c70026000447b8aff1caa06ec2ca816d19722fe45a2830d199a03fc5368c6b05ae25ac3e0801719f21e1c01a86b1008a096411681dd1cc607f44a68465175e1f4405c401797f231ac16b8003000e29e43438de914e2071c009800111ee2bfc72a816d19722d1418681a318662b040ad400b800a002453a8a71038e000c009800111ee001c0b68cb917f22d14186825300161444044892103f6312c67c81e1002e006c0088c6b00320b5c0d14019800229e4001800714e2071c00988f715fe002c0448e131caa37a43438c331582144400f8afd02b5005e002803118150046002800304a607ec0f0892119f214446258089001229c40e38013000223dc0038bf91b02006c4a9800c8017002453c8003000e29c40e38013000223dc57f8e55199a2fe45a280ff14da190c73181bd02aa11940058021080a24c40128a79001229d40108003000e29c40e3801300023664536803d137200445368a7114f2173c0e380030026000447b80070f1a25340fb86a50222227444c815f02ca2072008c011004e005c6c082c919f22d7451682190031009e53c800914ea00840008013098e29c40e3864306563664536803d002e004467c8d81043202645ae8463185d009601d8e1300aa274444c88a6804300145388001001629b40b68cb9199a2ef467c8219041a2f9463f8064801705b465c8bf9168a0c340058c5718fe285200bc00914ea2fe45a2800b007a00446c0800d18fe2852008c0050006001c53881c70026000447b8aff14f226e42638643037a0cac53685cf0376139c0b6825307be003c02480290c2a0ba415e81e30136312c1e98203129e142c0f9850100560a1409584ae801329e453881c70006004c00088f7000e29b42e781c9114500060028003000e29b4009825314e2071c0f281b3035e29e42e78001022a09e44a484ff039206fc46e88d514de07ec1e98bd50012001415d8067014e0f6c44f8011151a0102004c0091c2606744e88145007e2832004c00514e229b40008115037e0aec00180071cc629e43438de909f233e40f28ccd002605b465c8253001607ec5138e5508ca00240028a7109f233e46668bf9168a03fc0b68cb914da00040d981af14f2173c00181c7000e004c12981e503f6289c01c8be500462ef41ad84ff022a0f4c5ea8e5504f208cc3438de9107a017423489a314e6360c4db80291322196455583d5026d00261278c6b00960022000c00514f229b453a800114e60f7c1748a6f05b2005c2cc893d0796004200bc0050006001c53c8a6d14e2173c0e380130d4a237453a800114e629bc16c87bf04a100460028253014e096c2274001800a29d40008a6f098e0b64002816d000629c400380130002012453a82e914f229b42e784f903ca094c0e38a2b00521efc285809b0416084425788dd04a100065378005000229d417b4001800600040de8a7914da001c53881b3036a1ba4709819b08ca06bc3b782bb1caa398c6c08b5b1b3237a427c8cf903ca05b465c8bf9168a0c340098253038e333451587bf0a0a142c15083d31372158404d85d3040a082c008886d12d62ef40d18017000a05b41298a711506060c2808ac2802f2d54013860100f600b2008cbf9168a002c63f8a14801b366453a816d19722fe45a2830d199a21b44b58032800300340008a6f000a29c40d781b300062d6c0f2825303f6277a006c00514e206bc0d9800316b629d453c84f903ca001c536801304a6071c00688b3011205a448686e9059208bc5378a2b098e1efc1dc83c1076226e41a086b900da0134027400d800a29c427c81e51c26005c002800d1b0229c40d781b300062d6c6cc8a7514da29e42e78de909f233e40f2800702da32e45fc8b45061a004c12981c70a2214142858b6509ce29bc63f84c7014a277c4dc81a30f5e07c44eb824904ca0084002816d19722fe45a2830d014a25ac5de8a71000e004c51384651cc63954129800b0136313c1058c6b013e2f4c0084021854209ec0368af9092e013435288990d71005e5158a6e80230384013400d8f7e29ba001c00514da29c4286824d0026071c53c8051001a0044182801700060f6c58d82450269000e0028a6d14e2)) (q (ReplayFast.packedGroup 3 0x71c009800111ee094c053825b114629b4537800d14ea003c53c85cf0d4a166400482d9016900260028a71038e004c0018007000223dc00488a314da29e42e786a50b3211640068a75001e002c17b8a6f098e144445780a71822139c1298a7300821e7c4dc80d50d720af425a806d036d003e001800714e2071c009800111ee228c02a8a6c801b000c0038a71038e004c00088f7114629b40098a71038e05dc53c400b800a000c0038a71038e004c00088f704a6029c12d88a307b629b45c482fd03ad002653780050006001c53881c70026000447b84e714da094c0b68a790b9e002453a800b05e6005c00880170016) (ReplayFast.packedGroup 0 0x14001800714e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000000000000600000000000000400a0086000000860000044000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000000000000600000000000000400a0086000000860000044000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000000000000600000000000000400a0086000000860000044000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 30, 53, 54, 59, 85, 86, 91, 101, 103, 114, 173, 174, 230, 235] 0x840000000000000600000000000000400a0086000000860000044000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

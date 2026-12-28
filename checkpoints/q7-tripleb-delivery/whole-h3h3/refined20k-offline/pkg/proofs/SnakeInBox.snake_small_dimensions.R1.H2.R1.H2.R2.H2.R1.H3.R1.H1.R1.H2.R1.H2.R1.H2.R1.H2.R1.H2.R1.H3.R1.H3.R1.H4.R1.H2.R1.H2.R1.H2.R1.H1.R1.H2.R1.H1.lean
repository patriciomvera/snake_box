import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc53897)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18624c41803) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3184b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1be36c678cb)) (leaf 0x1da2c4568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c22844e821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xee19c31827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x17627c4d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13b846))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11d80a)) (leaf 0x1622bc48831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1121ef)) (.fork (leaf 0x15a2744688b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19631c61883)) (.fork (leaf 0x1ca1b432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b22844c889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1942a835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb5563234)) (leaf 0x17e2bc4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2644a893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2bc53827) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21a433849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11f88e)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0dc17827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ca1d432863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3ec798db)) (.fork (leaf 0x13225c4a889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c698cb)) (.fork (leaf 0xea1cc2a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12689c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e638c698b3)) (.fork (leaf 0x16228448889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021c437831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11e88c)) (leaf 0x16e2d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e27c4888f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x4f01e)) (.fork (leaf 0x1762744d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb956b236)) (leaf 0x1822c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619c32863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1da394568a5)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2744a81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ca38c52865)) (.fork (leaf 0x2022043e879) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xea15422815) (leaf 0x120890)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee2e45b837)) (.fork (leaf 0xee17c2b853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d897) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c31843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1d439835) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742a81d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba3646a855)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e434839) (leaf 0x12964b276))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc05792f0)) (leaf 0x1822c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b21642b855) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4778e9)) (.fork (leaf 0x10e18d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0xe21b42682d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xca15422843) (leaf 0x20230440841)) (.fork (leaf 0x1822844f899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x85)) (.fork (leaf 0x13e2744d88b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x10c175) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11b806)) (leaf 0x3b8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1021842f851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14227c4e89b)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be344678c7)) (.fork (leaf 0xf21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc758730c)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1962ac45883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1e234467891)) (.fork (leaf 0xfa1b435865) (leaf 0x105603262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca1b434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1422644a889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf21d42a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x12e25449883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15222414809)) (.fork (leaf 0x13a26c4681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x116a2b)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc3d802fe)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b21642b819) (leaf 0x12581a))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1422744c821) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e324638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbc5712e0)) (leaf 0x1622bc54831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee2e45b897)) (.fork (leaf 0xbe1642b817) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61ac3184b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1422741081d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x112a23)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21e42c855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x10d18f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1aa34c62855)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20238440861)) (.fork (leaf 0x1c62ac51883) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1151c7)) (.fork (leaf 0xee1bc33827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021e43a869) (leaf 0x128649276))) (.fork (.fork (leaf 0xe214426849) (leaf 0xbf57723a)) (leaf 0x1822c4568a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1161ef)) (.fork (leaf 0x15a2744680d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722d41c835)) (.fork (leaf 0x1c22844f89d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1d432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12781e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2744a893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc39853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722a453889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1121cb)) (.fork (leaf 0x1d21c434867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021fc3d877) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc6d8623e)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 36 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19623445883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c234467891)) (.fork (leaf 0xe21b435865) (leaf 0x131832))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ca19431825) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722644b889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21d432855) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1742681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a22c448889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c434851) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b234464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744d895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc357f23c)) (leaf 0x1e62dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xf21642b819) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f821) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x5702e)) (.fork (leaf 0x1762744d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc33857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xba56d236)) (leaf 0x1e22c4578ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2d45689d)) (.fork (leaf 0xce19431823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2744a815) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1622bc568ab)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c6588f)) (.fork (leaf 0x1d21a432849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744681d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043c861) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x16e2cc53897)) (.fork (leaf 0x1ae17c2b853) (leaf 0x122894))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a472869)) (.fork (leaf 0x19226444809) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10210418821) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1141d9)) (.fork (leaf 0xea1cc32835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc728e3)) (leaf 0x1622b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63cc71873)) (.fork (leaf 0x14224446889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc157b2f4)) (leaf 0x1e22c456831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21642b819) (leaf 0x124898))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4778b1)) (.fork (leaf 0x19e2444788b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6354698c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca13424845) (leaf 0xda19426845)) (.fork (leaf 0x14227c4c821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x87)) (.fork (leaf 0x1b627c4e89b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb8569236)) (leaf 0x2f8580af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be36c4f89b)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da39471865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc8589310)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x123896))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2444688b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac3282d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0x1ca1a432825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x10ea1b)) (.fork (leaf 0x1b22644a889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1d432835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb4561234)) (leaf 0x15e2ac4782f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f62ec5583b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43d86d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b21842c855) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15e27c4780f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227448821) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1a433827) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x72064)) (.fork (leaf 0x17627c4d893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214427849) (leaf 0xbd5732e4)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe619431843) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1c23646a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1f63cc5d8b3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xf61b43584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ba36c6a8d3)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642a819) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f63dc79873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c629451883) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1111c7)) (.fork (leaf 0xce18c23827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021e43b839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d88a)) (leaf 0x1e22c457831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 91 [92, 83, 123] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xb215c2a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x114a27)) (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x107607262))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844f89d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x1ca1b432825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22e44c889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb5d64234)) (leaf 0x3b85f0af1542984702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622a453889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe21a433829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1422744681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc658523e)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13623445883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9611421803) (leaf 0xde19c17827)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xca18c22825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ea1d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x1a228448889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c436831) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e440879)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x18620c21803)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xde19c27847)) (.fork (leaf 0x14227c48821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x5602c)) (.fork (leaf 0x1b62744d893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb9d6c236)) (leaf 0x1622bc56891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822f45689d)) (.fork (leaf 0xce19431843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x17e2dc578a7)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x2022043c871) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe15c29817) (leaf 0x122814))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1101d9)) (.fork (leaf 0xea1cc32855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f63cc6d8d3)) (leaf 0x1da2c45688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc21742681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1a224447889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac33863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e42c839) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b849) (leaf 0x124818))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e2444788b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635469853)) (.fork (leaf 0xda1942682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1aa324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2a85302e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10218428821) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa25449815) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c4e89b)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de344678c7)) (.fork (leaf 0x1d21e434867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x420740c815)) (.fork (leaf 0x13a2544681d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239471865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16e29c4b837)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123816))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e234467851)) (.fork (leaf 0xda1ac3284d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x720dc1a833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1d434865) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1722644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b452825) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xd219c32849) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x19222424809)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846c8d1)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822e45b839)) (.fork (leaf 0xc21642a849) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f63d4798b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844e891) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1a433827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x6d05a)) (.fork (leaf 0x1b62744d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1dc33857) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc214427849) (leaf 0xbcd722e2)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619431823) (leaf 0x128820))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x10f195) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6388f)) (.fork (leaf 0xf61b435863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc4b837)) (.fork (leaf 0x1ae17c2c857) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1e23a472869)) (.fork (leaf 0x15224444809) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0x13783e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1be36c6b8d3)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a895)) (.fork (leaf 0xde19c2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd219c32863)) (.fork (leaf 0x1c62cc51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19231c62889)) (.fork (leaf 0xde19c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4d81b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021e43a839) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbfd782ee)) (leaf 0x1622b454831))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 91 [92, 75, 27] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xb215c2a819) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x2023c4778ed)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x5)) (.fork (leaf 0x13e2744d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a84702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1be17c2781f) (leaf 0x12789e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61ec39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee35c5b897)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2844e81d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc758723e)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x19623c45883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c234467851)) (.fork (leaf 0xe21b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21d432835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c434831) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21e42c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xae12423843) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1131c5)) (.fork (leaf 0xee1a433863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x6704e)) (.fork (leaf 0x1b62744d88b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc33837) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbbd702de)) (leaf 0x1622bc56831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13683c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x17a2ec568ab)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a432829) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043c841) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcad8e240)) (leaf 0x17e2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae15c29847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xea1941a825)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb0d5a2b2)) (leaf 0x17a2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0x12681c))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63cc69873)) (.fork (leaf 0x16224446889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c437869) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11e80c)) (leaf 0x1762dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21842c857) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768e9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ca354628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x4e01c)) (.fork (leaf 0x13e2744d81b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619c32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f636c5d89b)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba1540e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043f879) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x120810)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x15a2444688b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b435865) (leaf 0x106605262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d436865) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x110a1f)) (.fork (leaf 0x1722844c889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1d42a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xb4d62234)) (leaf 0x17e2bc5382f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xbe15c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13a2644a893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744a81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43a86d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11f80e)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642a849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e821) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xee1bc33863) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x79072)) (.fork (leaf 0x1b627c4d893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xee19c2b837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbdd742e6)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2644b893) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d439865) (leaf 0x11762744c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61bc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14624c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96e04d80ee84b326044c380ea84af09bc576827284ab0cf426d84d316261332129c9c1139a2b2a127c7c90f9a2b2a0f4c93f03d108467918f25042229d455c424d8a761432125c5a107f109266828d1a848f35341488d4e84872d7438d4241890208fe29e8506847b2ad40f38b13037d08ee2838b490a15041e78681071e1d08e673384291cd108de3478ab0846b38e472742339d460414752422f9e5e08ba118c4810ae1082e5c5820a8213042479c422f82123cda10bc217157108a62bd8b1f0ae1089e1638b1d0585086e36a86dd0e2d0866353865c842f0ff459783fe84273b7426f8ede84233c8c2d18f2482133ccc0848f34841f2ac43888b690e2508363f487e701c9079e0f38ab484172aec35689cf134d082653d8a7f1595081e2678b3509a1081655d8933138e26b20f4c93d01c907863f28abe83bf04242e6417d82fa1d6c55e41dd88de14320ecc36306be038a0ebcabd095612cc03784db01cd074e55a81910a7a04720d4c367035107465398a56839f2abc16c808f01e5073610a82cc838f109c21180e6837f078455a41b390e221dc56541b1957e29745c58a58835f1c0455741ad92da25c407541ab8e0a2aba0d1c1a1034606a61b280e2834f15c40d2c3dd07b6038a0d1caaf0342113c071832507110686557844f012203ba04fcaaf089e027c077419f87620edc073419d9eaa3d92091c1231b5d066e0918dac8333048c6d54197824636a20cac1231b4d04360868cc883270434663418f821a33120c5c10d198506260868cc08223044465d4181822232e20bfc111196d05ae0888cb482cf04446594113822632720b1c113193505860898c9882bf044c64b415d822632520a5c00b191905260928c34828f04946194145824a30c20a1c125185d05060608c12823f047c601413f823e3002090c12117e904a60908bf2822b2f94094811517ad04f60948bd2827726dc55d4139866a22cc55e4137957626945c089a8826b29cc33987f482672aec49989c7134504c63628a9710c104be557804301dd04b639787311595049e02b8ab48247368c0008da4823b077c55a411b81fa249c4a08ab90122021a08bcc0b181a028633a80a11571044e64880ff192504466578cb103262ad2087cc9f161a3282086ccbd020632fa061cc7d18f6313c5828c508017002c63b8c64801704b40618125186e046461481231832047c6048111021e044c08b811b021a002c7b18f611731002e0058ba6821b04345da411b82362efa08bc1171799044e0898bdc821f043c5f64111823a2fea061c1250232030408f81211896313461d8c35184a309c60e8c1518062fd4093811502222f545eb8bd1178a030c5e1412797ca2f84093412d824a04640608c6118c6313c628812b188e30d46138c1318162bc4606412b98a2313c61c8aff187504a60948bc101f62f0a094c1111789049e3858ab0824b30ac0808c2c823303040918c16818304940938119022a04445f38be917c22f545eb8bd1178a03045e1412782422fda092c11f1809048e0918121023a2fe2091c11f180d04865f7800317e1047e5fe80fd17fd0476087811917d5043e089810f17b5044e08b81131795045e08d81171779046e08d811d1ec23d7c5cb411d80162e9208dc10d17650466087811517b1043e089810f1791044e08b81131775045e08b81191ebe3d745ca411980162e8a08bc10d176104560878111178d043e089810f1771044e08981151eba3d6c5c9411580162e82089c10d175d04460878bb70222044c7ac8f57171d044e0058b9c822304345d5410f821e04447ad8f59172104460058b9e821f2eb4086caab1751002e5538b9a801300245ab800a821700245aa800a821300245a9800a820f00245a8800a820b00245a2800a800f0024594800a800b001456d80068207001456c80068203001456b80068007001456a800680030004569800281ff0004568800281fb0004567800281f70004566800281d72ab45548ac681cf2aac5538ac481cb2aa45568ac281c72a9c5558ac081bf2a1c00540dd91a6001a06dc8a5000503663b7800681a71d1c00140d18d42001a067c699000d033634b800681931a4c00340c78d22001a062c6590005030e30980028183184400140bf800e183c00240bd800e183400240bb800e182c00240b9800e182400240b7800e181c00240b5800e181400240b38006180400040b1800617f400040af800617ec00040ad8bd20022054c5df0011029e2e5800881471714004408d8aa60022045c35b000902161aa800481070d4c002408186a2001203fc34f000901f61a4800480f70c6c0004079861a002203bc30b001101d60d3800480e70694002407183460012037c1a1000901b60cf800480d70674002406983360012033c15d00010196064800480c7031c0024061818a001202fc0c300090176060800480b702fc0024059817a001202ac0bb0009014e05c8004809f02dc002404d80fa0002025c0770001011e0398004806b01c4002402f80de0012016c06d000900ae034800480530194002402780c60012012c02f0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x52679f814882133cc408442119e3e0842183cf1b060d041e77b810687833bd408342c99de60b22179cef10591066e74a819a83333a4c0cc42339d2208cc1798e9c846708cc75442fd9c060bde1758dec831f36fc0c7418b9b7a062a0bfcdbb02fd0bd66db816a85d7001c17a82f71b6a0bac6e242f785ee374a17ac2f51bc1048e6c2812282bf360c0af41439b02050a0cacd7d027d001e1de8195000e35ec17e8d8a800f001c6cc43bd9aca0eee6a883b59a760ece69383ad9a320eae68182fb99de06260ae8cda82cf3204094415d85de0bec0c48167194631fc0ae42fb99963332177cc69052b30f4629411797a2045a0cecbcf022d05260ce814905de3d2a0a4c1491ea506760ce829505de3d2214ac1491ea1041e0838f0b052a3c02083c1071e290b261648f09052a3bfa164c1071e25066e0cd82f31d41066e1198eac833306641798e9e833308cc7554197832e0bcc74d419784663a9a0c7c18f032e0bac6e6419785ee376a0c7c2f51bd1062e0c5818f05d6372a0c7c2f71bb1062e17a8de682ff05fc0c582eb1b91062e17b8dd682ff0bd46f2416b82d605fc1758dc682ff0bdc6ea416b85ea378a091c12302d60bf46c9416b800e36820afc19b02be0bf46c8415f800e367a0a1c19902860bf46c74143800e367209fc197027e0bf46c6413f800e366a09ec13d031e0484653817e827b332c66841298252062c0b5815f194904a66658cce822f050c1648117027e04a409e82fa875318940218aae874f3c0c29f8f04874b3a3474583a51d16114474643a582762ae21d1c9d71561069e55f85b5034d0e7e07e86630cb90e6e07e866b0cb9021e07e808f010d0e6607e809107ae021a0b2c0ff031a059210cc0fd0431086e10d8ab0839b0b640e64397957e29bc4f08a56872b106459a841a8727017c027841683572abc37f8b61035506e655d89a516da26b20dbcab3036e2c240dc40cb8202032a1c0c579157d0dfe2bd8abe86fb0fe455c431f93f22af2085c10b0bc503ce0798aae8003000418f437b92b62ae21bbc9ad15750dce4d28aba86df269c55d436b81fe05921b4c3f715710d7e1fd8ab886bb0ff455c435b88022ae2082c10508d90d661ff8ab886af03f404340ed81da2aba077c0ef155d03c60788aae81eb03d4557403181f600c20f1c1e315690d564d58aba86a700141ae435189662af21a7c4a915790d362578abc869712b455e434989622af20dec1bd15650d1e0db8ab2837706ec559434193462aea19fc9fd15790cee3c98ab2866f27fc55e433594b22afa194ca5d157d0c9e52a8abe864727d455e432194be2afa18eca5b157d0c6e52b8abe863315cc55f43178e2e2ac218ac0fd0cb90c4e38d8ab086231c44558430f8e322ac20b0c7131561051638a8ab0801300242f6412182c205146428c8701862ac46328c6b18aa0484186cc3918761b2455d4145828a31920dac1b515650c2e55d89b50d7204da088c5bf03220442114cabb0a1e143454d8228861311ec07142fb85f62f8a0a2c14518dd08461088f28860f08447934117822e303a164c2c9183d011e01f804707150c1670a83b91c2d0c0e6a688371a9d0bfe73389731cd102061c4808107150bf66c481191b0d0a0e6ad8d4d164e353a114c8e11345079619883f882fb18fc558417b890a052e29e8140828f079455a41418a1e2ce4283412b957a0cc42d084aa81ef2abc07b8adf01e5049616b82ca82332254558411384522afa088c5470505043e07d861a821b05ec0be8ab281c310942108ac881832aec4d38b831345002e08782fd021a044408f8cad0226051c0a0800b018204640928c8d191e04ac0a58c3b187231f463d8c0b181a03843688aae8297304c613814b187631f460e87091561052e61a8c231866312462e8c6518e505060a08c430296030c62c41478296030c0a38c5d18ea002c64742fd99963352087cce919ce0bf466b810f19b10bf608f8ca90302064c0b1cccb19a5047e0b182fd028a31d408f814718bd0bf6645814518de31920a2c11f18b631640958121822a30fa08fc1150282311208ac14505fa0bfc08f812105f6045217fc11718210bf61648c2085f72ac45ef863f17c1001e6ca80071b2d0bde6e780051ba10bd655d8ddd11c2377a179cab11d2e275c74c429585e60a5455e8ef9142e3bea179cab31df214b477d42959df2147c77d421184223c9413e8f2284232af41088f25052a3c8a108c211157d0bbe7a2810b1e8d05267a680091e9d051e0a08c4902920b2408c8c248283051c177811702810bbe1648c22822f302c08b8aaf013a3032175cdc3068e3702170cabb03d2039446e89a285a7061c0f581e48593306c11b8c1c857731ec63e873d0e7203aa159ce0f1c46389470a8e171c122cf46ff42b1957e297452f893d04190abe075810101cd0aa655f8a6f0faa2972153c66d0fe90a9676e84e51dbd034655e89fb16fe27f2066cab1019a0344389429b87a20f1c07342998156039a14bcabf14aa2e1452e42958b1e0a4613e8abc850b15dc55f4283868a1322140cab30a4a06da13fc92b157509f65388593157d09ee5588715019209e639080ea84e7145c2908ac884df1c0c557426b956605cc0f581ba84d3136c26e80e684cb035406b80e281932ac438a80c90e21098e4ab8ab884c327dc55e425f93522aea12ec28d01cd)) (q (ReplayFast.packedGroup 6 0xb822a0c03d01cd14466ff8e211bd60eea078c0ef00b603c213cc71f04f10c3e558814516c60c3a036c26d00da09c21c8c32b0721060e0b4818306d500061e98343000111b650b83610a150f262ed85d706350e3e0618c64870f0e1c59c838e86d32ae41e4836887f72ae404d85110b420f2659f837c874f273c3628340874b040c0754233874e11b20cec3a507f5065e0ce83a5032d06561d28232822f045c1e4404588e60652003c11708e601140038e0a82ff11cc0bf42ef822e01141778d6c831711cc0c543e788e60f9a09ec1170279048608b812082bb011408b815c823f045c08f413f822e11cc022813e875b045c02283ac855f045c02282ae82d7011408b847302d638c217bc045022e0bda29fc045022e0bbc6b34189822e01140c44167822e01140b340c3822e01140614295822e011414a8d4287bb002c1ee43c1874e0f02083c3a7020d0b261d382c885e70e9c17943ff833a0ffa1fec19d07f906661d2819883370e94744819a8a73067475a4537833a3ada29acabb0d7e24fc1a045319092211c075452f925a24bc072452d8a7a063408e40838106039a21fcab300820b8c21f42119c2a084470b451f806e03ba28acd4d0546353a289c3b7007a0e3a288cab9013616841b44501957e1f94541832689ff0b6416244fd98fa1c9c63d4129957238fc11c812889f3053c0a6827289ef0bc416544f59dce3b3476844f39dba12d476f44f1808a045c0c48cec89cf1494272c5091696142a26fc2e301dd137655780f115da03d226bc5250a1913365578041089e096a263cab505e213160c8814689870bc416644c199fe12543e48ab2897b0424183822f097d0f6e435809b155d002e08b83db098233ac1d484bd0015130609e800a8753125466b419d9d5e121c7584117993e04346504045808a045c1d4819c808b2acc0ce8045022d12fe7a18148897b048408f44bb8d7e1a1c18a40f380a6013c07944b9868a12de29d84c8896b284450780ea889311242298ac882eb07ac0ba44b39562273a258c6bf0d860392257c7230e4a2b2a13dcab101d618c413d404995621c7c3408316806700cc0248030895b14f428942198d0e0862255cab500ae2ad42a381910239114622889bd1571077e13482068113029404440cd8e561ca456540c7818e03320b0c5b103bd01ce26484d1067a01cc07340cf85e20b0a063c0cf018e0582100ccff04023402254c18709ba081a253cd4d107e353a252cced05d504a672381159cb639ba061c115018604a2251c097087912866f98e08893f33fc3e38d00893721d409a44999dba284476f449781e600ac077449599fe07cc68044399cce10e473444939d823b42248cd410917349469642599a9a21046a7422d9cce0964734422b845608b4071447d843a087c071446b89b211aa1bdc82f08f90336066837a891331f463d847f82a2055c073447d906a2b2a1abce5f1ce50226044835688e736c409c8db288db0f041798109060e058c117819288d7135c5644469906603aa233c2f9159111966968d4088c714f4283433f8a8a141a148c5a505210cce55e852515661d6450b833e827304e41998ab888c31494020838888bf08dc188415b95660d1c58581bc82b3056c0ac8ac888b708dc188445985e20b3a22ac77b0ef20392226c47508e6038a0fdc18d06d506be557866f0e3e06ba06ec33f01ba09820fac1f503f6071a225c48708de120455e8a6f063509f62af827c814302845574447956607bc01f81b684fb09f418d430988f20c2212dcaaf05c6096a1a7cabd02f214ac198812b168e0d3a000c325000105d60ba81ba888b2abc171808f01dd110e0f581ef038d1106245848901c510fe559852b02f206d221ec1eb03de039a21dc09b06f910d6198852b071109f613e85a3157910c655982e302da06d2216c037006110ae35e8314885327844f180e4883726dc2288ab8882339cc73a82391cb638f4723440f89b216c4269440d8a360d84286440b9d7e3b4a0cbceb31d1e065a204ce6b1cf90f367218e5c878f390c72b43bd9c3638c21ddcdef1c090bd66f78e0a832b065417a43b59aa6359a1d9cd531ad90eb614a8d3c875734a469e42fd9a52350a0c4c1891a3505760ae8cf685f7337467b42f782ba33c2175ccdd19e105ae09f82fd1c3904fe00382f71c0d001e175813f02d6001c6dc42eb85d637c209fc2fb027e0ef46bf42fb85de0eec6b442ef855e0ed46aa42af852a0ecc69f4295852a0eb4695429583120eac68e418982ce0bec683416782ba0624679415d82ce057466f421187a2244c48e83c7055d045608a83cc82530454635812905de320a0b3c11502ce0a546364107820e08421e0c3c10421101e76d8eea880b3b6477544039db63ba2200ced91dd10ffe75c8eca87fb3ae476443fb9d0e066a1fcce651cf10fde7318e7887eb399473b43f39cc639da1f8ce391ca10fbe7088e2687db384c71343eb9c2238a21f4ce131c510f9e0c78dfa824735cc09143e59aea048a1f1cd4b1abd0f866a48d5e87bf352c6b043dd9a4634d2005c00b1a250f6e0058d10879b31ac0b34115879a045462043cd987a315a0a4cf3d0291064e79d814883033cf47a041639e763d0208fc11f19f504f608f8cf88017047c0058cfc824304f4670411f879a058c0c981810242047c65543cd827a33921e4c13d19c5) (ReplayFast.packedGroup 6 0x3aa117c307045d0c3635689cb06a90a0e14184be85cb0edc18684f084670a0c119427f84fe0ef2003c3b7061a0b9400342ef861a0edc17743f184fe0fc211ac27f04690576186815c875b0c341db83ac855f0c341db82ae85ef0c3417b453f861a0edc29f4189861a0edc0c44167861a059a061c30d018509261db8248852b0edc186829487bb0edc1ee400b876e002c6918d3682130a0c084422f850608ba307c27f1c6918361db8d208c170edc68f460984fe38da303c243062d11a6418846882d705bc1b5413f876e09fc186813f077a0a8c0b544bd8506041c25e44b5848e34e2112c5df020212d20d2c2910c020da2089cabf022608940d24605808203b2301cd591a4a0eaa300ca6d01362ae22ffc5df09950a3e2df828e8b770edc18682f704920ea40c442558b7609521d9c3b3028517d61608ab50bea14f40a04579957e29bc2bc45fd82fa04722f0c1710bc10f661ec892706b1173618e8b8d0b9917ee1a184168bf3009c017823c88bb117400442758d0e0f1a038c07104e917de03d82648beb1214241826487c72afc493857e854737fc20442839e56170479641f79a8e0a0a0fac1f503ee038214fc2a3053e039a1dcc22107c50ede68a82231a2d0d4670a83b91c2d0d361a88b0f0699079601f83b703c917ce2ac8ed4878f237446f80e48713113c1c4428988ae0a221dac3b50089065e1e381968bd7113c2f545278a4e142a2f8c30d1562319427e8166871f0e3c186c30d156117be2ca8e0c8bdb1494285444188820d142a545eb95720cc41fd43a5886626041d2432f865e071c073826906a50a6e70a829b1c2d17a60a18d571ad5161e70a85871c2d179e1e980e28bcb04a40ca4263957219cc131414385ca050a022c2e50089057e172815e87cb0b941f2412385ca048a09fc2e5027d05ae172816a84c72ae453982628a3b2ae407381c706560d621d2c3a501cd128e2278ab886b70d6c1ae832b09450f661ec892b1571036606e80d901d51356237851d0a19104e0c884d480b3107402c84128bc716d42e0832883a32afc49381d085ff0bfc729448b9ab60a0c181848a8bc3168413645df89da13bc07345dd89ee2bf406745d999fe1f2c68045d39c2a247470b45cf8a4e146c191433789de0cda2a9c00501d50cde2768336896f016c04a4069896e14ec03484d2851f06442a94289851e0a2456445cd957e16b4193426f956a0bc40e941af955e09bc5ac81ae85cb35e41728d76823f047c6768cf484ff38b471583d904fe2ae22e5c72d0e6603aa2e4c1191112089a2e3caaf05b203c20f6c1f103da2b222e2ce4b1dca397c76a8e730ade15622e1ccd905f62acc6848d0b092a33ac17545b995760ba40f4834088b3085422c45b782320bc441345b38d5621822d8ce6f1ce20bfc72983c68b5f0b6413282c48b5b0f6455c85a3924e2aea137caaf0cde1c7c13741ff924e168a0fbc1f703fe071a2d5cd4d053e353a2d4cab906b22bcc1ad45a78b3e042a2d2cabd0b4729b429b43e3957e16341c043df87c60f7c6a68d4f1a8a2c9c69c4261957a29bc1304537957e0c6c5bd832088e7176c54b82c487ff05c40b2419b9562319418680c282ff066c1ff4143828605fa09ec13d1a19047e08f8d0e87ff14dc1ff418f8a6e3b1a0c5c18b08e6063c6fe4597831637e22cac18b1bed066674281988b271abc55842e98d922ac2172c2e515660ba443d8aae8b1f1b1c558443b9572168421d431f85220c7a2c4cabf0fb60e5a1d3c3a7157505d60ba8ab28667146c199442b8fb219a4215442d86ce10b2000c365090600022c3c913053624741d2455b9dba3b7c152855a83f712140fd44c18982340217dc11705f5161655d89b50d5a097a2c1c5db0639160655e8a6d01b915fe539831c8afb2a0c18e457b8906121407145798fb60c6a2bbca6d157d15d621483348ae706a42b8c51b0a1115be74181988adb015c01843fd85b209c207ac0f515fa03b20cec19d07f90f3e6f58df287970f2c1e78ac880ab26d412f404f809e01541384095955e025407b45399cde065629c8e7f0329093e5038ede840733fc1278d0080c333fc1018d0080bf017c032827080b7016c03082708ad7222443045698042007c2448aaf09fa2ac225fcebb1d823b5c20383c1021212fc117830709eb13d41794567939e0d021cec39d1bfd0f3e70a83cf1c2d0f2e70b83cb1c29102670a8b3d1c2d065e20481968ac724ac1ea8ab887032afc18c8b43070106f655889cf062106ee55981bd15c606ea235c46b029e055413445619a720c0c268cd411aad133e29e84cf166a1542169c2d3156908162688aba82672aec0998b6b040913461bb8b6b06810976145825c899316442be407f899201fc268455d801a0d9c01b855c871300dc1c442839aba0a0c69c8d4085870b2c57e82c28abb038c1328030894f129c12c80ea8ab713ac56443739576249c4da83728a6335342988d4e8a932acc16e8346871b2aec2a4834083cb0e34595838a8103106c4da81e51571011e040804701cd156629b8ec4863f29b418f455796560d722aac5450819154e29e84c88aa314f4268454f8d9a1b2c072432f865e039a18fcab9089e026c1ae40a1863e2af204ec09d014106d6559852503690cde25a800301cd0c7e18f8b71066d1536001843301cd06d602081b48a970634264454991be))) (q (q (ReplayFast.packedGroup 6 0x33d425245559a5a351c2454533955e0b7430244bd80ca01741af44b58bae160a20fc5bf083d0a861508aba895f0e3c08b8cf5076234bc14a810302850d0e1a18483051d123e772820185e6080222fcabf152e249c18d445d8a66142a20ac2af0c990ece237853d0a1d080608384bd045e174c0b141f999fe340455a820103f10ebe3f283268707087c27f4283844613fa124c13706ee23742a741a79d9a0a0a0a1c38f022e33d41d882eb0492107469282af028612d41d940f38d8a03ca007c361001e11bc00785450a3614320cfcabf14da10a418d40f391121712007c00f156101a650284ae80c722243f285b2801f018c0078abd08ba2aec55f892711121f9431786530ef616ca031cab1157a11740078063090e07fc55d406388ba2afc55d89270d8a2abc55e8a6d001e0e0c2a288890fca07fc2be831d13c60cfc16c82c1068a17042698069091e144c0318abb074603040d3408b88be0e62031c06301ce067c04583af139e08dc337406381e602540318414891f04ec09b445d8bae120422e4467846a0fca22ec5450a0d069e47c81a6881b123c334436d893e1764075400f95762a5c55f8481001d044e1768466801f2aec54b85d30a8a044c1b6800e8227174c2a28506801f2afc007811287070d843358383090e10342378abc881b2aec55f8a9703fd0e6e2de845c870715141c185070a1a1de43bd86170cd62ac455f852f05820ab42068abb0d8a2afc3f286530c5e1a1c1cd89cf1576097c20d866c881b155455e4149957e29b40a44383956219d42a2840d0cd62afc3f288890c2e16cc55785f5068a151455e8a6d063a143423185c10572134c034808507060e142e384dd01ce17e233ac66b157e249c55d45b390d616ca30bc66b157e2a5c55d457d957e1f942be45518322154202bc0e300ae074a0fcc1f901cd15fe55f87db0afd0fe60ca86251cdd0ace6f982b31c1e18341f48e5f07e20fe430b42a1939e0f1c060429d85420a740734673830a0a1a252c4a507520ec2338ceed05e5093e1278edc8cdf05f418844d189a21872336c38501dd129617d84a50c1519ae24085d70a8a0d84283400f8b6a003a334c5450a0d174e54d8aba87d737fc1f783eb1c2a385c2e98e0d1226165425386679aae057a332c833054d198e27782108cc32afc54b83e28cbf388c1f8465d876a0c0c022465b808a0eb418183b48cb3072c161463d8c7a2aca2d1c5d70b462afa32bcab305c606d2183c90f060d195631c84e68ca72afc21481fe8ca311f42d74149885214da001c4a700060a7a084c1090291193e4da81928c9b0c0c1d94233833a08ca1aac5971c1909d601d81b683271ab41aa416382c6064a0d3cab104ea06f2089c5b50226069a2b0c5610c39185663e85cb18f50c665a683188c13030c175455d9c461832298cc7d02b231ea19cc63f0c1e174c1dd85310769022e0458339082910766928d2d05fa1072220cab305c6099c0da43ff9cc239ca022cd25055e0ed425a8044866f3b7419b8ede8507063c1418ed504263b94203861486b72ae4227835a801f004c0078440817702ec55843e588ea08741ff40118022003c2ae418b87ca062a091c12303150f9e1f283e68303048c1f34109821206020b1c10902c50fc630483f08c971824726460d8c12392a09ec13d0c19047e08f860c82bf35c40af460b9a16182a121c243156106ae0d58aae861b0c3455d45cd8b9a2afa31ac4870bb6143a0ffc1ff157d09f6243827c8a7f24a431a44bf8cca12fa296c52d15690dee1bd8128800b31f463d80050911011629f80448c2f067473986168b8b1f3c43042ef9aae0eca119c4011c4608cc30485c482870bbc0a1435384920bf20ccc1c706a5045608a81988c9308dc18b45c38b86182a307ce210c1d040e1818d56819331f463d81030911031e0638995019110ae343842a800b00142e54647831e3b52322ce15122e385a1dece151c2e174c1de463b8c620c3a288ccd9156610de55a8ced092a18ea204c60f0812144220ec41d048e355a217ce671cd210bc21b8ac887730ee455f415382a611aa321cd6f02bd09e676e85df1dbd090e13d827904850ec6684860a87230ec41c8464181560a1a31ac6690c6918fe70f860e8c7b01042a441038206172a1cfc67f073d18ce6ab86328c770bac124463991c22aea31ac7d3097518ce7048d6b028637ca317c7e3043118b61248d2e8c572ac463284fd052918a612483aa8533071c14c43a59cce39a421c83a481771a0405d46279bea38221d2c9870749189672d86239c3e183c723462195660b5c0dd461f853e0014253441d9a5e1072301c0050575107669c85611a82180a20cce5b0a710a6620e841906720a6230ecd6b02850d4e073819f06a5186e1248d2f1a8118666278aaf1562319427e83ac8c2f15bc20085591daa3b9430ac2f3097916c676e82251dbd0dee7248e5b0b620dec737410f8c6e043a018c037006109fe1dd827e8c27353441b8d4e86d705c41b541ab8c461c840d5434d869a2af2168c2ed05a20b2a1aac9cf06a9153610a84f68867399c2198e6884f7012413d40b9817209ea189ce671cd210e42a6822c8433199c10c40bb817a02ec13c831316ba012214fcd4d053e353a308c16d06d513c608080ea897f1f4c10c43bd922603aa1dbc2ed058d0dee11c8e3c860f20cc418837b1222) (ReplayFast.packedGroup 6 0x155463280c3094913c606181168993319406184a4897b2ae4227832b06d1122e55f8abb10ce222436289cf01e61de43bd82e10d0e0c440be81d288db2aec16c85d708b22ac44e7802488c334cc69781f68887105c1c784a4883b34e41818232882f002c69983de855f34cc6a2848a84af0abc32e407580ea095a004c54300110af65578041057a03ba20ac53d0bd90e2e243848103fd09ce139838a88133b7476f8a0f09da037c55983ed892a2ad21f5c4090c7d0fa62b183db8b5a2afa1e8ca97153215321ddc63f0c1e0a8c1dd4389876a0e0600e85d90c3d09a655c844f04d100e60718039097908663f4821884972ae4049824a86e7029420b4371955e026c22782d90a3d068602081a083d712042eb822103d50d6e541820d064d0ce60b185db021107ae1ea81ea865b2afc491857e864b1564196420b88fa021a0c9cabb0416064a18dc5550c85036606c80d08617168c18542eb939e14d20c2c18515690b7e1f483ed05463832169c38f05d50ade292850c856733d41d8428186ce0e220a3c5c10b5a15942e64073823a01cc0a3425f889e069210dc2f5043508ce6a28d5a84371a4419c41ef95762a5c1b941c5956200944e78aba834b29b40d241758b5a0f542e6416f8d0e086a081c45500c5037e2ec84f081732ae41ea859106bd00fe55981ef007e0a0202ac5870c7d012e05a80b88093035413281a9064a1182012cab11bd605d42fa8c4f071e045c08f84a51a66037c2888d2f03ee33645578ced156a2acc24a81c5090a18ac081815f0b2a163c4448049056e2d2c16984811e2e3bb400583df07ce0b7c55d8a9700aa2ae411c8e3f1cf63b3472980171d762af416084e7055618e434580251bfe0fac1b7804b0172383411a845109e60fcc1b8823281bf05d42c782df0bea2abc55d8a9700aa39ec44484fd0fca313c1c78117023e002c2528d3307be33b476681c5090e394c00b8ebb157a0b0403187790ef63bb40f485b90902112c12f831b0c723c5c1d78d25137226c406f8deb15023194024816f0aaa080c273841d07ce335c0af84150b2a0acc27980b885bf07142408abe857b2aec2278ab90836249c12f40b9816e02e203dcced156a2acc66c807a855715141b085ec84630d842f640559576249c02a41f38b0a2aea0f5c5b50991079e1188abe838b071455a4185830a07ac0f341c5858214f40a0417582ea0b0455a853d028106ee0f987c7156505d62408abf02ea2a5c55d41759576005c55e8501157d05be6328ab106b50266011801f156605cc21e862080bb2ae402f809900ba032a0a1c54508d901ee24a8142804b01ec01280e282b72acc295815b156505ae55c81c706bd005e2378ab115760e041e886390b1e2a5c4e7866d074e0dbc2d6841b002e06a4025852282b705d422181c7007e056a00bc9cf0b1e0f4431c8381152e0e9c49e802505820af415580170cda2ae41ed853508aa0b7a00bcab5002e004c559816b02de06ec0e2814087030b0415e83810b1a2afa1edc86707b617822b8c17d0a5915262b4849f0c0607e2256c51b095910d622780410869014655a81ef00a10f46160857086b733b455a8aaf189e13f42dd41a78ade06540bf81a683cb14941b081e48077039c21e803b0a910d1e1ad834686e3385470b837107a2071c1ec46798bae19e2348c2a30c7d1a3e49f893d08a91a2e31c83a68d132acc29281eb036d0cb676a8403091d077628d81dc81572ad40c8853d01560cb2126c48704990ace55c8e3f04720aca235c45308d517ae2f58ab8886310c455942318b6a08c2342c18d040d15b64938aba8337047c08b819a8ad7035c01b856c83cf2ad40a38ae903cd13c624f84f103f10b7e3f2856a82170b7c0854683885215e2340c3d5063519fe55f892d033d19f655886c5157505ae071830902d5077e23781de8cf719d4108426184c22af223bc2d908fa0b3219dc195047239ba18cc9f113c227b419d4285957e0c6414243b9957e11dc2eb83b886772acc22a833a8cf314f4240850e8cef121428344c5956a14f426244af83d22afa09ec13d19fe047c0908cd919ae2c5c6804415882a050a02bc057156906260c484ae8493092455d419383262aea2fcc93f0bf1007600e801903f119d6011801f03f110c6020843088472ae419584230b51010e02180ee82f32af40bc852b025519ce28d850c8cdf0c6c11fc487047d06fe0df8ab8875f0ebc55f45a7971a0c9a291cab90662092a284c6390a361422235c5230b4d10ee3ed8a6f065109a655c8331087506fe192837c80a301440df415388d6054c0a68268823b051c014811c8cdb2aec362866b939e030231ecab30a4a18f206ecabd0eb229bc06e457d957e2a5c280c9330afa2e34280466988522afa329ca6f0669117e536845e80cb019455d464d8b5a249c2d44065952e0192317cab9089e00f428e4617957618e40c943d395720f4c19283588c0b0a442c883288bf31fa425d432d83a6051c014807283af2af4073832d03ad040e081841c895f12bc30e45c795760f1c1d3428b851619ca2c2c9270b0909d613a80e684c31d6413040659576249c185405d80ba01921adc44306b5135e2a2836109ad137e35c82e909be2aba2e2c53d09ad05660ac830e8aaf2abc22780f0897b038c0ec856c86bf2ae42ab835e80cb2ae403285570979129608b8ab519da)) (q (ReplayFast.packedGroup 6 0x219c55880f30ef61de421d81e90b821a2c2f3850d01fa10ac2fc84bf1572027404f8aaf000203dc0748037070a038c1b4818d040e01cc05184f8802f175c55f81790a7a2aec2ed8ab30a4a2ac403f8ab30a4a175c55f81790fb62aec15685db007616d40a3801708820d1a00bc179055a2ac4559867d047234e41818cd90242002c1f08495007e37ac00b8ebb1ca60bec17e841d07ce068203fcab90b461a2c1c5403b84722ac469c830319b2048400583e11566149433e8495055a00fc0bc853d1bd62aec16082b9002e3aec7298c6501860bf420e83e70076175c55f800115622acc29282ad007e1f6c55d82c1057e0ae42ed8187031a01fc31e8041089e070c216860d139e038c0d181f30112024203fcab10bae2afc55981791a720c0c66c812100160f846f58c6501860bf420e83e70472125429e8e7b15763c5c2ed80171d76394c17b8d410d02199c71f8501046a0fcc03f84d7156501fe776812f025100ee03f89cf0342150c020844f0076155c04b80f90d0a17f20d0cabb139e22242eb8ecd060639ec78b8aaf05ee0c2c0258d411c7e16c43338eed025e0c92048c0910a3904be1778ced0c31005e29e8141002e2ae40bc85db0bae168c55f8abb0af216244f1853d0a9e146c11489cf1561005e29e81410f9e07bc00b81790bb6175c15682bf157e2aec29e84a9074e092c097824b02f20afc29e83a7055a07bc00b81a1086904be55988670136146c2278331000204bc24b8281038e1734071821701fa0c640e8424b83de0c2c2f541ef955e2aec35c81790f9e092c55c81ef157226d42ed85d70b462afc0e889ef04c507be28481ef0771092e125851b0765092e28d8179057e14f41d3850d155e175c55f8abb0d7218e40f78367066206a42e68ab10326106c12543a788ea12740b2410b8a32166c229810a82f32aec0bc86c5156105e62748a970a7a05e44338ab101e61de43bd81e9074e146c55e43a78452273a0bccab3074e05e455c43a795762af429e83a70c72146c28643a789d22a5c49383a7156113a61dc8abc829b156c0a68336825b12242748530819b093c226812d019916d62e085b50cc11a063ed89270d16112c15b41958d020652305c17d03a510d60d484348b7b149c06c40098b7a00221c5c38b0a19154e24f85d90aa5104672984108a3f18fc2f2441188220a8c72f448f9ca60fdc1f98e5f047238f430e42a38a3e0a8c291432585be19ec11a8324880f00cc0b541a79bfe182a094c19d1bfe38fc7668e530cf637cc72f8e091ce6069c2b781290ab218fc76a8019016a101c2d8848e8d0b1c9c18746819c1218fc094447588ea1a12301c6030d0110ae497842a8d0737d470483ea868f2ae45598041068d19fe31f80190b610ef66a7883f1a99008e0118021053502d605a80b7077902fe05e80bf0779006600c801b053519ee6f5861c8aa7154c0fc437b86f606520cbcab91c7e08e40cb40cd9dba3b7c12784f3141a0332088c1111a7119ce33a800486a30d4431f45bb9566335c24f85ba84370ed410d45658776391a234ccf50ac90a9e23482a68c97030c632462b8606199a153c2a701d5188631f85228577127c15d461d9be618722a4c62d0a920e3a238c62d06a50dfe2da847106fd1876288852a8c1f15ec2e2414b8902052a306c3d5157e180c1eb844b0a5a06a42e2443b957e10ec18e893f08510dde20d83768c170eac1da8deb04fe19ec09f42f798ca2abc6278ab50c1613f424a85650c5a0bdc67644919a721f54248460b955e313c27e815c848f091c2f443259cbe0fd4739819d0ade0c92303cd250b09180e1f48aba8bcf1a0c55f41df8a7a077a0abc72702ae2aba2f0c41d1a4a1552264cdf30991174e6fa82f48b9b0f5c2f345c3890e14f40a044138a7a104a223cab30a4a111a226cedd141a3b7a1bdce5306f505c632f82a307e104ae55e80e3089a05c409545bb8c1218a2295c55d0a560a8e1518e088b730d8c07145978c8617ba2cac46f0a760d8433944c7898e00a41374591957a11bc1a642fb85f6182c67682d28b1f2ac407780f90d561c9c236458d876a07e4314458586a617a4256857f848e0d2a2b5cab118ca13f417b456587620ea406145638c520ea41d545438c7a01ac0da4307860e11a21a5cd390c510d261a48b2d0695134631684d08187030c3058ced0c110fb61c7862d07da335a157c3dd055d0c6e00582fd07be107418d415d89e20572295ce250c19148e712864a87e338941f8451f9c46192a16fc59705bd14462cb8e0e8a03165416f44c98b2a383a0afcd5902bd12b66ac861c894b35146ae413d827a34c208fc11f1a610bf608f8d328017047c00542e585ca0bf21d5c2e507550e3e1728d2e85f70e3c17d4117871e045a061c0c305f50e2e54b838a86b70d6c55f448b88de12b2185c5d306150bae1758aba88bf117c55f443b88762afa235c0b30cfd0b9e173846a86c70d8c2b540f581ea2aba236c607156111860be8119028908664978218888700944e78aba886f121c23144179bd6066a157c3df055d0c6e3218122855f0c6c091419b83360abc1f38ab319b2048408f8c650186170c2308436855f066c66c8121023e105c2e180c318c9066e0cd800b094a110c1f382af1a4a110c0c08d6305b22ad41788abb08da2afc1e8848b15610abe69c84c9055d129669883df07ce) (ReplayFast.packedGroup 6 0x45c55a8ced05660bf40d08d630302140471f823507e614f47768ecd003a131c0c48d391be6187432d82d105ea02341a885e4841f358c6278117156a33b415982fd18ca0f545578ab109fa0fb40fb86431dda06846f5818105b6273c2b082f1103e205c305820e830b2ad47768deb1ac63b340f28279012218742b082f104de061414c83a086ff0d3c55c42db957208e47298e3f0a0208d41f98dff1d9a37cc30e838b1c120b4476e8edf0932023427782110a3d0b2653786030b51056e19882d702b616a2117c56f02fe0edc1e6822e817b127c05e418f8816063c16442d19ca608e41ab4289964212ac115405195623b7476f84990b62283c13d811900a10a1e6768ab5155e2ac427e8440840f181c24a80f2832f394c0cb40e1957e116419340cf957e24cc54185db0b4e0e9a046c56f045e05fc1098ebb1d82081c10b815d1d9a0dfa02bc57b08c501362ed82d1068a14ec17881910b7e12ac26283d1019e015c1cd85cd011a0b6c02680e1050e0a2420f435b95060d6c1068459971a0c72229c61d0aba181c01180bf01bd097600c80b50b6108be2b7817f0c8e08bc2ed825c88932ae471f855d089111360748d4088933b34109809088771ab45584435886a2ac2153c3450a8e132a05ec8750bb2154c05e82a6822b394c11c8114883b164c35580ce879b084c75d433b879a0cea1ffc23907fd0c0611c83f4804b009422c424f8a2a1072121cedd1dbe11341278499141e0c0412143899a4a335c69c83ab15660e2402243b988760ee455e443b955e2ac421d8ab507662af2220cc4f18ca0f542b143b3957626d449386170766122a21dcab1155e2ad4049cab915762af4237853d0a361684286843b0c7202061eb80930102064a21dcabd0a360004095853d08de0d9c28642639bea1a0c13142bb989e03cc2b48d2519ae0bec6968ab30b0a0aec05e8552857734946278cd705f634b45598aaf01e60aec2c244358e4218ea146c5bf042a0bc40c8828d0c8103ce6928cd705f634b455980f302ce10ae2f485151a4a16142f4841d84b2154a201c63f07d6008c05f80df00890fde72d80190c450d4e692835302bd0bce179856e87c3016c07343df800e0faa13fcdeb05e904fe692827f0046006414d829f027d0f7614f85e88753313c5578ab118ca0ea209fc569027d0f56627856b155d0d3e55e85a1069d0ef611c83bd15710f3e692843908660ef42c643cb860a197a1dec3bd0b560c4a131c263077d0f0676e8edf0932198c31f415f8cce15fc0af43bf9ca610440e1824a84332aec49382190c9d0ede7608207042e05740b184f5028d0ece2ed8abb139e07ca10cc219078d0ea627e813e83d7391c16041298ade05fc1d4812903d50ec6341863f076a02d405f84a684bb063c12e42179d9a10120f5cec1040e3b340f584051da2057477382168593041c77082c8858308e416043a98ade05fc0c7864702ba3b9410bc21706710e2e71f8ab9052a0e2a196c32d01cd0e5e55f893d072d0e9e55f89331506160a1c7c0e30b9a17ea1c5c67b046a02421bfced102123b9c10b40919ca608e404843499572025c213835884530d541144105889204121a3c2370b6d0b26164832f828e0ce2196c33d065d0b5616a83b681230fcc04840f185d203c20e5c1cb028109ee4e786ad04f50c9628b845c8633137404a8540862b14f424085d702810a4e1e5829b05261902082c0e108ae0efc082430b82a20c3a159c2b305f50c06441889315950bde127844d019a2b2c441846c82ab09e40aa855a85e70e941ab42e58bae052a131c3cf054508a61e781708253084c75d4091833a098a01dc03b157a04a400b851b157619e455f8a97012104a601d8abd08de04a4558803b157a146c29e8abb002e272c3628933045109760ae825c85830fd41ff824a85670ea41594129957e04a41ea8ab8825300ec55e8abf1572162c2eb8128855b396c05a86228147030c1d480a2825304a455e422f880a08ba131c35704c507be76081ee852b37ac2804263880215bc0ae85f304bb04247728216849706742b784010be608be0ae8ee502c6085e1798146831f063c2014207831e3b5a100c559080507be2ac8ed68387397c1fb41a39cbe39d2005c00b07c1068600583de82f30f741ef415d9e2e0f02083cf17020d051e78b822e813b027418a4131952e2afa097c685156101762e085fe809f013c02d805c80130c04004412d81861522094c37f157d042e2e8810a81fb0d2455e40f381d20b92058c0b108d503a617d838e8157022407140a382ba0ec204fc23507e9015602a8e4681232afc541832c80ff04b4271848880772aec00b857d0bae052a00bcab1002e00ec4448abb10ce120455f87db152e04c4347844a80772aec559803b05ba005c2408abf0fb6121c54b81d1089616b42928441068d00ee55d801708de3aec2408abf0fb6121c54b81d1157208e47298e3f19b2048462782fb05fa2ac455784fd18ca0e3c0fb800b07be2acc24a867d19da0a54315818b1bd6140411a83f31cf6067455e8a6f03623c5c18188891d9a3bb44e7804b017613cc20082011dca3b542ac856f1ce6397c30e82ef075a34e4178881f0c1606f200bc0170a7a050200bc2b9057e005c2df828f015614f40c8833d050e131c12e401782f2175c55f8a6f0fb62aec16085d505720ab42ed853d002e)))) (q (q (q (ReplayFast.packedGroup 6 0x155432182af1a5a31941ea8aaf156213f410382df1c7e08d47298ab904720fcc73d83b91d9a37ac1558df30c3a335c1688129049617942048045024d001e5588abf000e2acc55d808d1ac6313c08b8ab519da0acc17e80391a4a15543218d2d18ca0f545578ab109fa081c0038ab3092a085469c828719b219746fa8511024e104415782df02e2394c15181c31cf63b342f28eed045d001e5578ab109fa33b41ea8c651ac6313c08b8ab505660bf401c8d250aaa190c1578d2d042a087410f8d391a8210ac16f800700e607641e5851109ce0e246fa4007956a02f400340739bfe08a2003cd63189e045c55a8ced05660bf401c8d250aaa190c1ea8d2d042a34e46a0842b18ca2abc55884fd02220e246fa8511024e0a8c55d86ad1cf6335c75d83b91d9a3bb403989b5035e273c00384f30869049e13f83ea80e72abc55886ad1bea144427e8c651ca6313c55c8e3f047214ac1f98357000e01cc117840904b20f7c2f240079ca6070c12583bf06ae0fac21c8433077a07e400341119d762ac455f8abb011a39ec01c8ced07aa2ad408b82b31a4a34b46b182151a723504215828705fa15543218e53157238fc11c83f3033a04441558ab4822337fc33d82d11bd615bc6f98e090762179477683b6811b249c0494039956a00e42ed808d157a02f629e846f0281023655f8039011a2ac42ed80bd155e2ad429e814108de170c53788750eb215b43ea8665026a2aec4da843b0c2e06ac2de40bd9566024c5c58aba81272abc2738abb136a185a046caaf0072176c55a809315662aec21d8e7b19da313c66b82d3157208e471f853d028211bc75d8eed1ac6045c15982fd0342394c5588c65025a07dc3218123011a358c6278117156a33b415982fd0342024c66b82d315662abc632812d03ee190c0918abf0072176c55d843b1cf614f40a0846f0b863bb4766814301ba2abc55884fd18ca2acc3ac887519ae2ae411c8e3f1d762afc5378e53189e1f54332836d03120b7c11a83f300e637ac6f9408d9bfe0a544e782351bd610d41f985ef011901ce5588e3f157201cc5574093957208e471f8ab50a7a00e42ed814108de3aec7768d63189e045c67682b305fa06847298ecd155e12541188abb1cf637fc5588c6507aa10ec27e89cf0c5a37ac21a81f70302190c14a85ef046a0fcc0468cd9031219ec6f982d11c1208bc12583c10bc9023655f87d51c7e2ae45378d631d9a2abc43a87590cca13cc12582d10c3a15742b0828d0b0d01ce288852b05a2092c27989cf086900e655f87d50071016655a85bf03220a340394039957e2abc5588abb007207cc4e74039956a14f401c8487028217542e88e7b189e045c67682b305fa06846b18deb030231941ea8aaf156213f41f681f70c8614047768ecd157238fc000823501262ae46278117156a33b415982fd0342358c6f5818118ca0f545578ab109fa0fb40fb86430072121c55d86ad1cf614f455f8127157208e47298c4f022e2ad467682b305fa06846b18deb030231941ea8aaf156213f41f681f70c86140471f823507e600e42438abb0d5a39ec29e8eed1d9a2afc02c8ebb0b2a146c19884a91bfe14344e785ef0c720dbc10284510b5a06542d440598eb22afc5378039090e39ec6b18c4f022e2ad467682b305fa31941ea8aaf156213f41f681f70c863bb40d08deb0302016466b808d0ac20a3405e408d957208e47298c4f022e2ad467682b305fa06840c08c6507aa2abc55884fd07da07dc32185011c7e08d41f98ecd1be618741688091011a3b7476f84090bca283c181821b05b6044430c412795660adc02c86391d76273c1b7820508a216b40ad4093957a3af410985950a3612a41c58dff0a1a15842f783670b7e064417885510456112426c829280b32ad429e8eed1ac6135c16d85610b7e0644178828d00e500e655d81d100722acc1bf8abb03a22ae46b18c4f156a33b46328aaf156213f401c8cd9156612540c486ad1cf614f455f8a6f0c06273c02c8ebb09aa18e41b7845102b501665588deb1572313c08b8ab519da0acc17e81a11ac6060463283d5155e13f41f681f70c86140471f82351d9a187477689cf0d5a0b6c04881e5086a16c201ccab5155e2ac455d81d1157e024c55d81d1157208e47298c4f022e2ad467682b305fa06846b18deb030231941ea8aaf156213f41f681f70c86140471f823507e61ab473d853d1dda3b3455f8a6f0652178c30180391d761654237851b066237fc28684a9139e17bc31c836f08a206541644039957208e47298c4f022e2ad467682b305fa06846b18deb030231941ea8aaf156213f41f681f70c86140471f823507e639ec55d8eed1d9a0bd46278117156a33b415982fd0342358c6f5818118ca0f545578ab109fa0fb40fb86430a0238fc11a8ab9000214f410783450462135c1b081e5030a0e4c2e885d5090a007c213805902d60dcc22b85990c1e00e40f68127056a08f217accd705ea184c1468d390ac237cc30e82d10122023476e8edf0812179450783ad0435065621381c70536131c2ae856105a237cc0ca808c85eb1d6455f8a6f189e045c55a8ced05660bf40d08d631bd6060463283d5155e2ac427e83ed03ee190c2808e3f046a2ae473d8abb1dda3b3405e861d012209e414c820e817b31946278ced155e2ac427e80bd03110a6655c82391ca6) (ReplayFast.packedGroup 6 0x8c00c829e826715bc1ab81a3079e04ca0aecdff014637ac25040939bfe189c049415b889a17a209fc5d30ac9026604c82ff01d104ce2e985651cb5024e6f5809280072ad4099853d000612040a041338bae000a096c11705662ad2094cab509e211a2093cee70ce1041e7728106824b3b9433841119dda0572075c65f038503a61f881c281a308d40e140cd8cbe0fca051c3f107e502661f883f481270eec291404380862aba046c2f71561018e031820680f709ec55840738c9e2aea034c5631569018e02883ec809b062c14a40078c860abc14a4003800e2aec1dc857d0005011629284e480072afc04685db000e2ac40018ab3008a248c0494045989e045c6328aaf156213f402882fd0006336407481f70342358c321818b009a0a5471f823515722acc031807b0cf60c0455a849505ae02646ff8abf011a176c7668ced008a1a0c72383ff157639ec1e88eed1bd634e4117813f0675018e0018007011a176c5598525156a02f429e8abd0c6a018a001c08d0bb6000c55e80bd1569000e051808d0bb6000c55e80bd1569000e55a8eed1c7e000c10a8c4f022e31945578ab109fa014417e81a1009a37fc55f808d0bb6358c17880bd083a04943058ebb0b86335c2f880e9157639ec0fb8a8d152237ac32181810a0217bc11a806900c6001a034c0f308a637cc0268dff1c1238fc55c80071562274c55784fd18ca02342ed8d631d9a313c1878ced019a100c0f54003956a02342ed8003014602f455e400380e6335c6278c65155e2ac427e8051022e0bf42f081a11ac6190c0c5804d052a001c6768ab51a7237fc04685db1d9a2ae471f82351dda02f455e8ebb0b86018c6928069071219ec34183011c8e0ffc73d824b045e000c19d40a3800e2afc4918aaf156a2a0c558808d0bb629b42e183350fce0862031cabf1506018c04840039dba3b7c24c8a0f09da000c0d3407395622afc04685db000e01cc491809280e7358c6278c65155e2ac427e8051022e0bf42f08643009a06840c58295000e028c03480731a72349414383b9156a1a346ff8abf011a176c7668ab91c7e19ec55d8e7b12662a3432a86ad1dda02f46f5830d1d7637cc4d88e0904860ec40f540a395622afc04685db000e028c491809281472afc00387d5156a2a0c04685db15720d3c2e18a6f03622aea026c0a3009a2aea051c595157901a66928ab5189e045c67682b31a5a31941ea8206809b02342ed836109ce14ec557804d156616544da8ab5086e2ac429386ad035e01a2026c04d0b2a2af2026caaf157e38fc6b18c4f022e02342ed8abb06c2139c66b82fb05fa2ac427e8c650be20fb40fb8643000e2a0c4998ab5086e024415d867b157206840c582df046a0c0469284e5067e120c67686ad139614ec33b85951d763bb473d8ecd086a37ac6f9804d1a720e240938e4707fe0b04117840909e60cec12c83a8809b2ad4144804c81232afc3ea8652811b2abc55f8007011a11bc28d81330c72143429e8ab4811b001c55f8abb12662af4557813311be23741ad8abe80c724cc55d405181462ad201cc48308c5005e00f801b030e077a003c007002e2afc5578064802f001c55f8017152e2aea00bcab1157e005c55a8038802f2ad429e8eed1d7638fc55c8aaf000e2ac435584fd19da0f546328c4f022e0acc17e80171a4a155469683b903423b3455d8e7b00a22abc0038abb15622afc031877b0ef207a40464051956601ec24a835303160b7c4e782351bd610d416d861d00a20242046cab111122aec35585c7139e04dc0b785f8810312140c6821d0c21001e0038ab1156a2afc55783b31562001c55f8ab500732abc55c85a115760f9429e851b08de143431c80810351001e75d8abf000e176c6b18c4f022e2ad467682b305fa00e469285550c860abc6968c6507aa2abc55884fd040e0ee40468abb1cf6273c6f581f31dda0b6a046cabf000e176c5578ab115761ab40468927136a04da046cd63189e045c55a8ced05660bf401c8d250aaa190c1578d2d18ca0f545578ab109fa081c16f8e3f046a2ae455d86ad1cf6151c00385db07723b344e78deb086a3bb430e80910b62014466b8298800f2ad400380bd1d75001e6b18c4f022e2ad467682b305fa00e469285550c8634b463283d5155e2ac427e8207011a33645598495008a37d42888abf024e104415782df02e2394c15181c31cf615bc0bf800705ae13dc69c82cb0232026455d86ad07723b342f980d1156a02341558ab281a337fc4e78655017637ac21a8193027e13cc4da837b032e3b94760818e811b2ad405e8ebb155e2ac455d86ad1cf6358c6278117156a33b415982fd007234942aa8643055e34b463283d509fa081c16f83b91d9a2afc0688ebb011a2ad45578ab115761ab41dc89b5035e050c2e18068811b3bb404640d19bfe01cc4e78355086a03ac49389b51dda024c0d780d109e6098a075ce7b1ac6313c08b8ab519da0acc17e80391a4a15543218d2d18ca0f545578ab109fa081c15782df00e637ac2478dff1be6382455d86ad139e10d41dc8ecd157238fc33d82d11dda394c117824b0cfe1792068ccd71a4a33b455a825707120a342a94069957e2aec0ff8a91151a249c5368ab10d5a086432789cf0fce1d3c47c8435066a03442c0830f14fa01a4075408d9ac6313c08b8ab519da0acc17e80391a4a)) (q (ReplayFast.packedGroup 6 0x6405a804c810f38f430e84a11c7a2ae41ab81a3055a08b203dc60902e1017672985ef047212840518ebb157a061412e80e880330264729804d00760064179404d9ca61884075803b0ade0b440d18e3d0c4901167298239083100ee0ce810680470c540118ab90076021c02e8ab080770c5455f802315722aec49380870a7a02447298ecd1cf60b641818a731c7a00ec6b1854d0b8602f40a0817b1562319469c81ff1d76120c13285af09e20b5411383830b92091423e800b05f206a402285b9036a0044272852719ae03740be84b3039214840618deb018e33b467f82fd0bc21824321804d0c3617a402a8499066e156c03d814f0129021e18a8abf00462ae455d892700e72af428d8abb05b214f405e83e503ba176c2ea85d10c7206a403f808f156201cc0dc80f70836054c07783790b21017655d8abf0faa017203fcabb05d219ac55840239576008c178803b068601fc2428265039901fe01182f10a7a0162011c02300762ac44e7804880bb14fc044404980820b74000844f1562026c04081c300921ab407c8727061e05f421680e30b9a11f423b8189010d008e0958315157e1f5455880231c7e14fc04480bd1d760c5455f80231c7e249c01d8d6318ca13c466b80c305fa17843218deb00ba37fc2f78ab1139e105c280812b15661d6404880010472394c53787d51a7239ec29e8141017a170c22581b1151a2a4453e809702f6099418a8abf0faa00ec70a8e17016a191448d8307036604d403f4097819a067404b8c510d5a10d443a8665093601cc06c86390a4d025e0bd800106063194558803b1ac6025c132844d09fa01fa04bc633062a0244000817b04ca3b34558803b0c420b442b781071dba3b7c24c8a0f0b5e172423e807b06e1022655f892714de176c1e4839713c6065203fc5af06e211f2011c03b1ac631942788cd701860bf42f086431bd601746ff85ef1562273c18a8abf082e140409580910472394c22783031a7239ec29e8ecd08ce008c75d810b08de0cc405e81dd0952176c044809701d212842f4844d18a20ecc1fd4023862a04ac04882391bd62afc20b803b1ac631942788cd701860bf42f086430a02394c233805d1bfe17bc55889cf15661d6453787d5060634e473d8ecd033a01fc62886ad086a21d433284f3030a041c2f4856f05a2157401180bf01be186c3048cec812f18e42278e1500320a6c1ba81c705b2025c1ec820501e20d02044c4a9022612241e281ae80ff08e4729846709e2030c17e85e10c8634e40d58023003202d405f80c90b62065a02ec31502562afc3ea8091156601742ed8397156201fc71f89270a7e067c057819480ff2ac44e78315157e1f540958091156601742e885d50bb6165475d836306c20d146f584170076358c63284f119ae030c17e85e10c8614043ac8001047229bc22783031a7239ec76680cf090e12142bd84fb0c06178c1328391039e07e403f8c510d5a10d443a8ced0cca1824279815480ff08e47668d6308ee022408282a7030a01fc0ad40cf862a2afc3ea812b01222acc02e85d10baa165475d83631bd6105c01d8d6318ca13c466b80c305fa1784321850100020c0c69c8e7b1d9a033c2e084b9031a02242dc40cf8a7a0d8428685171562273c18a812b157e1f540488ab300ba176c1cb85d10baa165475d83631bd6105c01d8d6318ca13c466b80c305fa17843218501000208e4537844f060634e473d8ecd0b060f8c1548175127e278c21484b1078e18dc1b7830f0dd2314404d847d0846050c22681670bd2033c0c280e31dba3b7c24c818302ca283c2e5826701ea00f40b54089831a1734061808919da1822044c2391ac6003400a80d5043e11dc04481050382061467f84d0828731ec298807f02ae166414e842502c101761b183610b2a0d1418a8abf14de113c29e84630cee10dc28581430af617340d882610666170409c8513039e01742ef81870331073e213837282572ac455e853d03ba0d9405e85d50a360cc4140846f02160c5455f8abd0662113c1fd83e5069a04ac1d9826502a6073a0e1c08104ca096a0d5cd3909e2030c0d582fd0bc2165a0d7cc7d18f615a40ab832c835706742ae80e905a212842b785e9020e113476e8edf0932283c30a411389521224089833d081d069e2f48184819f00ec6b18c6509e20bf42f086430636140411c8315157e1f541818d391d9a004c00a80d5043e033c23b8089106604142a98154832f056c0c2415589a20612082c2ed1dba3b7c152815504f213ac082406998ca335c30485bb00d1061672984670c3a0612089c48904aa14c2082c2ed020a044a08dc6390681033e132847d01c611dc1a3811a80d3319455886290ce601a2048cabf0faa2a0c49980cf0b8602420cac4b10541041e2f98201020d03a611c8e530c420b442b7817f0c4603a2099c61d01a2067420081110212051c09281330be5064e4da8927026d06160ce840105a204442b78185067103a672d8539031e176c0744107824a041c19740e98c8e101408880e9021106460928146831f191c202811102c603a60a38125024e0f3424940559bfe17bc250867b01d20674200811102c6051c09285f300aa15ba0c2c185028d062e2f4838102e1062608c8648830b17cc092405586ae068c7338e690872396c4c38054830308441fc417188e2091c1a584ac82df) (ReplayFast.packedGroup 6 0x2afc3f28019124e2a5c070404780d601c201fc023000500ee07284b1021d00ce1b8849708fa12dc073401f957608141bb80ee803711f4055401980060b6400c8543156a000c00c8abb015e006c10f8ab3010214f421f81a9157a17b415b85db057e121c0ff84b300922ae200dc01915662aec00180af16f62ac44e7803315762ac44e780030032007c01d85f5152e19f400d844f0006026c55982d9007e010429285c500a2039c07c80c700a60e6201dc01900062aec55889cf00922aca019cab9124e10fc55e80330006020429e82d90bb611cc0a085f709cd00ce05f81ff016217144f186390a6a065200fc00300322acc0198abb1562273c00f804880671744173401f80062ac400c8ab30102120c1328abb05b211cc33e8889139e00cc167865505f20d041b785ad08360104292801f00ea031a019c2650baa13ec282801f9566008c16c809b089e18f4020804701f201e40a7805b0b32028a00dc01915662aec49380bf032604dc09d80d88033006455c8001156a2aec0018ab1139e024c028803b0036035406b82650af6024200dcdeb0006008c6928c6509e2047c0198c5100322ae42668cd705f61554541800106e211f455d8ab51562273c04980510076006c2f5801f04f216ac75d82391c7e39ec16c80af1d9a17040cd80550d8a222402c82f10c16116c14540599a7211943338501030a0bbc0348cec80ab08e46b184c30c8634e42808465034d00ce55d8019156a2ac44e78ab90002024c028805d1bd600ca028c0030bd62af455c8001089e14f404d82d9015e2dec2e0833d08460cac02a807b0b5a0f5c12f83690b9a09f40d4866f0b3e1664008803706e2134c2ea817d01f21ab42708158807700ec55d801915722ad454180011562273c0498003089e026c16c85c10bea1b1402e837101ee125c23e81c701ce014c0a88399071e0c3c0bd82b90ae100ee6f58003033612240118d2518ca13c408f8abb1562273c00c8a830bd63aec55e8ab90002113c55a809b047238fc73d82d9015e3b342e08d63011a17542e8803318a201442aa86430a02016400180231a4a13c408f80510aaa190c766826500aa02041a280f30075016626680f7092e03cc0738059030901764448abb0d8a273c0018b7b0b661dec3bc81e905c2092437884ba80b304040a7814c80672aec00c8ab9156a2a0c0008ab1139e02346b180030336008c6928c6509e2047c2f5853d1c7e39ec0578ecd0b821ab40248ced086a335c30481290aaa190c280803301aa035c1328055056a15ec0c6852d00b204741ce8d3900b900ce0cd8d630046349463284f1023e155432185011d762af416c8095043a066c28080231a4a087c10a847d0b7206a469c8dff0066017204acd6318ca13c408f85550c8608e426182cd1a72046423280bb031613cc0c2405d88ca0f7402e408d9562000c227809b05b20232049cab10006113c04d82d90bb62a5c046c17b0b5e099423e85c9002200dc1b8817d01f21ab4393814480f714f4242854a80ab14f400180d501ae09942bd854a80970854261403b9bfe017200ccabb00060b6400c8ab5007634e410a881f102e0bc430584c305d206f201dcab50a7a00646b180030046349401d804b00762aec06680cf00322ad45588d63124e000c0118d25015e2a0453e8b7b0bb60f2405880bf13c6065425882eb026e18e44d789b30b8a080c66b82fb02e20b4c676404b82f6050463284830b5e099423e822706ce004420a81c919ae33b467f864b00f500ee6328abb019e006455a8ab1139e14f46b18e7b0006008c69280af1506394c76684f1023e00ec05e817b02823aec24185af04ca087c23e82270b920b540d485b90066004417c841509ca0c946ff81c919ae14842178ced19fe030c304855508ca0324314800706aa05740ce80550d5a012c30f8093013101561b88054807703340678019156a2ac429e8d631576249c73d8003015e2a0c7298ecd15022dec2ed83c9016202fc4f18195096237ac25d868705d604dc0cd8955128e18e44d789b31c7a39a42e281dd19ae3aec05b84a50c86140430e846706ae15bc01d808c80cb2ac4632821918a20e2200ccab115762a5c49380cf015e2dec22f89e313c2153c09b89b3150229f44d78203000637ac0cd80231a4a019408b811f012a2a0c2fa8e7b05b23b3433689cf1112171c2fc80c5073e02744aa8497057a0c4466b817d0c6223e447382fb04de2ad4676861f09e637fc70b85551a72034416983ef08ca18a475d80c90031036600180410102171422281a880330bbc00c40d18a3611bc29e850d0d162ac2067cabb124e000c0398ab4819b2aec493800314da01cc55a40c99a4a199c127815e818f10c40d440bf815e121c23785a4816f0bec23280231a4902661d285b10131002e00581a10606349408f40af956a175c0a5407585b20034105808f00e9028e5598ac903da14a40db4075846e163a037c06f00e9021e168808681330d5c200856f022217cc0c8809782c6176c08440878942394c0434095827604da02ace531c7a37ac04a8054812311f40c14087810e02dc0484093876a024a04ac4991bfe128471e867b1572394c02a808701a23b7476f856f02fe13bc0c78313030100666ff85ef1c7a2ae433d84a1003102467298e3d15720d5c0d183f7074902260938ecd0925008e0118ab48033))) (q (q (ReplayFast.packedGroup 6 0x1402d8087094215bc02f80be8063000c04c8019014e025455e80bd009202ec0588069012e2ae404d844f000200c401d8ab080632acc32b8081088e0224292804109be05cc12882910c0a16642cf8031036e170c0e3804d03e22ac407d80e3014a273c31b8395019602b40ac403b8006029c00c8099012a2af405e806b00d200fc16c804915720004227809b016201cc0e28371008611f402e860500c200ea04ac099012a006405380ab090e146c29e850d012a0264031868b156100ee22a803a812f000c03184a30162018c211408d812e0232024c0970091013604b804c80a3025c0284007812e001a00cc097003102fe04b80e8817b025c0704073812e01ca05dc0970af902e604b864d157d02de04b814880e3025c03840b5812e14da058c09707b502be04b86688157025c14b40a9812e12ba037c09700dd01ae04b806a8037025c00d4069812e01a2032c09700c9029e04b81e080c7025c0314061812e0182051c0970aed028604b8334813f025c193409d812e2e2c55f40998262025e1728ab4812b17ac001405f816a17cc2d8805e802b00540714031956610f401840899566000c55c809b00821a24223816a80af07bc10b808900ad024e10a85db09ed024630e809e811f026c22780f880bf100402f408d87b60d22002c2ef000a18a2041c03508c1020655982e302da06d203ac47f0dd203b202fc12500ad017602e837c802b035400a820a8027017c557400d8026003202bc07500ae044203dc50f0bb6046c2864033804600ca018c0311565013600c804d157d00ee1e3803a80b30164001407980460ff203ac075012d008e011800280eb051c02b4007800e2afa00cc019157d01ce0818abe80e3180455f406f841a2afa035c93d157d01a649f8abe80cb1f9c55f4063924e2afa030c9e3157d017e16c808f01aa03ba02ec06d00b9015e2eb814b1569015626d8153063100d607c872701dd00c6171826b04e9009610f821d1572026c16c844f035206fc23e826500620dc401b8ab102fa12cc35680f90e4e0c3a004c2150baa00241d18024805b00b401a80f880a704644448476800b00142ed805302f62ad2029c0051576017c55f8a9700aa176c0d48ab500a6015a02ac003000a176c009800c80a7000c00285db19fe035c01881c9044d00861108021157d013621482b0800b001455a402184460064070401d9572166413880a706b9006e4998abe801f0ba436282c6800b00740028ab90cea071c001809b092a2acc2ec8d01089e2aec2f583d301722af455f800f009a003c0028ab90006026c00e8675038e02e42f58abd089e0f4c55d82d919fe340424a8ab30f9a130400d8abb07d22afc07f801901c21fa41e38ab1139e0e3417486c30852008200dc01b04ca0dc401b801115621ab407c817d096604ba026c31f06b204e429e804d01fe08740c6848503f6133c08682250b9e0c8c050850d0f161e0455889e10c720bac01d404d9576113c04d82d9003609941b8803700222ac435680f902fa12cc185400f800a2ae4001809b003a19d40e380b9157e17ac55e844f1576340467f81fd00c207e428e832b07d20da40d285990b3e003c2ea8ac90786013407f80190a6e03844f087e9000e2ac41e386c30acd013622785cd006e0e1a007c5c30a6d00160018abb15620134002805f157e0fa40298a6d157e00640074053957e014a007c4b50642034c55f800e809b001402f83e9009a121c02a81ff01ae03541848abc809b14f40a04005800a018c02685d70295018e55f85d704420a12026c04d14da014e4938072809b249c00c8537063a1f9c558800f80a627840394007803201ba002c291000a088c1108abf124e01e2002c005052233fc6808495156617640dd800f000e247c0d6804d05d213fc2eb83a7156214dc3468abf0fce2db400c84b101b625a2026c3611562272c0608071157e2ac434689cb003225a4479400780d20a4424a8ab3001e1514493836100d6001c1b0854503b9001e55e84091d760d147668e531cf6358c2ec8ced007e349409e8cd700c2007430f80190a6e0384243824d13c6141c14780a90baa34e46f58233060a066c3218501025a0b4c24885e9099204cc0268e3d0ba616642988064800b001403d8abf0bae2ac43368639048100166ff803f19da349409e8d63156231940948555000e017c55f8927000a1afc361814900e500166b1803f1a4a33b409e8c65025215543218ab1139e03046f585ef0c72125466b86091a0233fc0dd8675000a0a444938193026e31444d789b300c6128403a85d70cb201aa03dc2d919fe01ec2eb855f01022ac203dc927052201ea040c44303960b3a03dc7e500f3006418e4075924e39ec03a853d124e19d46808cff0376084446e88df0c72125455987cd0982143428d8abd1d76102403c8209041a0c7203ccecd009901d6243853680e315142eb840d0a0e12342d7406f841a0c72035c5d70abe141a034cabf0bae079a02acabf00320c9c02a828280432afc001844f007e026c16c8abb004201a41488a6914c600cc129820480d32afc00c8320803709942e6801a801b003400a8650804b0b6401285dc80bf2ad42eb814a80bb0d7424b805f0105016e30e855d02de0bba02ccabd00de05dc07e4055957e00641d74053957e006455d8927063a1fa40ca4051957e29b429785748093) (ReplayFast.packedGroup 5 0x8c0058ab115761ab416c82e9096e000455a8031058a176c01081b908361b0c00d800707ca14f4237851b001e01640eb803d0025008655a86390a7a077200dc00300462ae42d0809b00162ac455d86ad05d20b6422780f70036125c01f400b956a000410e821f0016008455e853d001f06a40ee400b8006087c10e822315622aec35686c30d7e0ba455a800105b200642ed800f035210dc0508291003a2af40058ab9004a0dc42e6401d8006087410f81a9156a08ec2b981db00220c2200dc4bd000500560008019014608fc05040078146000405b80b3000d002e00080190146014403080a0800b01bc05e4001956a2aec0318ab9000a00040054005800a0054111816903f5002e0018abb00d60054037806304462ac431b89cf0d8601240058ab8802b000c00280491576018c0118ab90136027403482d90032010423e806d1562010c30286c3139e18dc2438183001709940718053011500160018abb0062358c69c8063000a3194278800b0046349408f8097002a0a7c119864302462ae4227801b013601ac0328ab1096201bc24480451d7608e471f809d1cf6273c46f863706de0c3c374847f18a214cc0798cd71bd60b7c1d580910c3a00ea00ac003157601ac002806500c62ac4258806f012e2ae4227809b013a0b6401e89cf11be015a002c0031576018c55c844f0136027403480b105b200640208ab1002a010c361802700062aec031804900460064058809d008211f455c80150a7a1814243804500d2010c76680050a1a170c2ea82d90136113c00e808d09f20e14047805a804f18bc02d89cf0c6e00d4187400580062aec55886c318ca008c04b848900c62ae42278ebb157a026c71f809d003639ec69282d91a7218e41b08dff139e18dc1b7830f0dd211fc03a8c510a6600f466b829f1bd6001200ac0031576018c018804908fa2ac416c80b100462ae404d844f003a025c1af804f02d609b44e784210c5e016c047805300660b1401a802d004e00bc35683170a06078c11b8067002900b6001809b08fa01e455d8031089e0b640478477005a01dc17c827280b7000c55d8ab1139e025c0318ab9089e026c04e806905b20ba413280ff01520f1c02bc63706de01d4187404980062aec03180231572026c04e806900d602c416c801901f6035c0378043009201b41b384068093000c55d80fb003202740348063157201ac037804301620092022c0031576018c05882688087168430280af157900ee1da819d007501060008ab8806300c455a403f80da0f8201dc13f05a204540228056800b048408f80c30aaa119433385ef1ca608e40bc83e70a02119c0ce81670756)) (q (ReplayFast.packedGroup 4 0x35c2df8003000200c401182d9156a15342e8800905e2026c10a857b098a074c14681f5008e00a405c80e700fa021420940078002000c01882d900962ad2002c00300020064018800500c62ae404d806900d6085416c88df078e01bc07f8043008201e4132827705990016002853d1569001646f88dd000e001455e40078c72146c237850c800b00640024001800e2ad455d8ab10002006400589cf068218e446f88dd00de02f404f8abd090e146c29e850c8017000c2ed8ab5157600c4006800f0352002c55e80130446005400085c30032028414880251572113c038800715620b644e785cd01ae00dc0088083044d004e0018abb00622ad42ed800d001e06a401c85ae801f2ad42ed817a8017000c55d85db156a001c0188ab10002146c4e7800b043a11ec1b582c303aa01ea005c003157600c42ed800d0ae611e413285af003a089a003c003157600c417482d900160b142ed8ab10d861afc0038abd009a01c43568001001e03dc011829101462db400f802b097a00fa007c00305b22ac40058abb000e2af4000803105d20b142ed8019017a1afc03283c6800f000c55a8abb00620ba416c800b058a176c55886c30036001c1f286ad000200840dc841b004e0a442ce80b5090e175429e851b002e003c02a81dd069a0de400940278006) (q (ReplayFast.packedGroup 1 0x4001803105b200140498ab4800b2ad400180010062001c55c800505b2012c03f4007800a2ac400382e900120d044e7400980060004003844f01aa) (ReplayFast.packedGroup 0 0x1576))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000009000008040000000000000000880048020000820040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000009000008040000000000000000880048020000820040040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000009000008040000000000000000880048020000820040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 53, 59, 77, 87, 90, 103, 107, 174, 183, 204, 207, 230, 234] 0x44000009000008040000000000000000880048020000820040040000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j6.mp hpred)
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

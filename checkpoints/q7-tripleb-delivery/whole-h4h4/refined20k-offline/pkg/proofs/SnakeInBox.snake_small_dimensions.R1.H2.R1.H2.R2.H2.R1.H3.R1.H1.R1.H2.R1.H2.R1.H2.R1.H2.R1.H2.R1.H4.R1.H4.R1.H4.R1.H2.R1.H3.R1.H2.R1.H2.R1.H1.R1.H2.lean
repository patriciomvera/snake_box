import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b849) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023c4768d1)) (.fork (leaf 0xf61cc2d83b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda1ac3182b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda1ac32863)) (leaf 0x1161a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233c6588f)) (.fork (leaf 0xe61ac32863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2644b893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31853) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc0d7a2f2)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xfa1742681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13623c45883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1151dd)) (.fork (leaf 0xe21bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1de3ac738e3)) (leaf 0x1da2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xde19c17827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1dc39857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122814)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1b616c2984b) (leaf 0x128820))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043c841) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b435865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1622bc568ab)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xea1b434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b22e44c889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ea1d439865) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc7d8830e)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1151c7)) (.fork (leaf 0xfe17c2781f) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1a224447889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021c434851) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1021e42c839) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd7da8248)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021fc3783f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646a899)) (.fork (leaf 0x1d61bc3582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f88f)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31843) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x18620c21803)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19e2bc4888f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc35867) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11a804)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba35462895)) (.fork (leaf 0xde19c23827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ee1dc33857) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1742d84d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13224444809) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1de39c678c7)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635469893)) (.fork (leaf 0xea1b432825) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1021842c821) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x87)) (.fork (leaf 0x1a626c49883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de3ac678af)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdbdb035e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1021f43a83d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23646b899)) (.fork (leaf 0x1d61bc35863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e440879)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619431823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc2d7e23c)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2444788b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba35469855)) (.fork (leaf 0xde1a433847) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1dc33857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2dc5783f)) (.fork (leaf 0xc21742d84d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x18622c41803) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xea1a432825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a232462889)) (.fork (leaf 0x1021842f821) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023fc60881)) (.fork (leaf 0x12e25449883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61d439853) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb9d6c236)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xd219c32849) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd9dac248)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2022043f861) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a233c64851)) (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x19222424809)) (.fork (leaf 0x1b22644b889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc658523e)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb5d64234)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c48821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1021e43a869) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd5da4246)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a631461883)) (.fork (leaf 0xc21742681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b43282d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1da2f4588ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4781f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf21dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcdd94242)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d633c6584b)) (.fork (leaf 0xe619c32863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x5b036)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11d88a)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfe1ec3583b) (leaf 0x144681286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdcdb2362)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b21842c857) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x104a07) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be33c4784f)) (.fork (leaf 0xd619431823) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae27c4c897) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11e80c)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xc217c2d81f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xb0d5a2b2)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e636c69893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21b43582d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3ac578ab)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1b434865) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x420740c815)) (.fork (leaf 0x17627c4d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b232463889)) (.fork (leaf 0x1021842f859) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a228448889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb8d6a236)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xe21a433865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca13422843) (leaf 0xda19426845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3986b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd8daa248)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b61742d853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e638c59873)) (.fork (leaf 0x2022043f87d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61ec35863) (leaf 0x114621440))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee35c5b897)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1c61cc33863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1322240c809)) (.fork (leaf 0x1422644b889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11f80e)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb4d62234)) (leaf 0x1622bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce19c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822844f891) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd4da2246)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x18e31461883)) (.fork (leaf 0xfa1742d81d) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac678cb)) (leaf 0x1da2c4568a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6354698c3)) (.fork (leaf 0xea19422825) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4b88f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21dc39867) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b633c6588b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x4f01e)) (.fork (leaf 0x16a2644a893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbdd742e6)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1ec3983b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdc5b1360)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b21e42c857) (leaf 0x12781e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23646a859)) (.fork (leaf 0xde1ac2582b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc4087f)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce324638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e27c4888f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb2d5e2ba)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ce1bc34867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xba16c2a84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18624c41803) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca1a432845) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d432835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b234464889)) (.fork (leaf 0x1021842e851) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x85)) (.fork (leaf 0x1a625c49883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc29833) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xbbd702de)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d21a433865) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2b452825) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdb5af24a)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1b617c2d84b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043e879) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de39c578a7)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e234467851)) (.fork (leaf 0xea19431845) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xea1cc32855) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc758723e)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x10d1c7)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x14224447889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb6d66234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1161ed)) (.fork (leaf 0x1021e43a839) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x124818)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ba1742a84d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1da1b43284d) (leaf 0x138840))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da3ac728e3)) (leaf 0x1da2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1941a825)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21dc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xced96242)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d636c6588b)) (.fork (leaf 0xce19431823) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x79072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbfd782ee)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a432829) (leaf 0x110619430))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc53827) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023c4778d1)) (.fork (leaf 0xf61cc3585b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12689c)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21642b819) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61ac2d83b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61b435863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xea1cc32863)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619431843) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc157b2f4)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca354648c5)) (.fork (leaf 0xc217c2d857) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15626c45883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee3cc738e3)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e636c698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d638c5586b)) (.fork (leaf 0xee1cc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122894)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4798d5)) (.fork (leaf 0x20220438841) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b43584d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac568ab)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1101d1)) (.fork (leaf 0xda1a432845) (leaf 0x130830))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc2a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc8589310)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a232463889)) (.fork (leaf 0x10aa13) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16228448889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021c434831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba15426845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc758af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd85a9248)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e638c69873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23646a859)) (.fork (leaf 0xf61ac3184b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de33c5788f)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe619c31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12222408809)) (.fork (leaf 0x13225c4a889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc4d82302)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12b826))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb4561234)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ce1bc33827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9611421803) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4c821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd45a1246)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xba16c2681d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15224444809) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe21b43284d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be36c678cb)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635469853)) (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f89b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x1ee2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d636c678cb)) (.fork (leaf 0x10218428821) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x4e01c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61dc39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbd5732e4)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdc5b124a)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xf21642b819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f44087d)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae324638c3)) (.fork (leaf 0xc217c2781f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2444788b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1bc35867) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1a433827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61ac1d82b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xc21742d81d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14624c41803) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca1d434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b232462889)) (.fork (leaf 0x1021842e859) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x5)) (.fork (leaf 0x13625c49883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c63857)) (.fork (leaf 0xd219c32829) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3ac738af)) (.fork (leaf 0xfa1ec3585b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12581a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b617c2d853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2022043f841) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2dc578a7)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c234467851)) (.fork (leaf 0xda19431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422644a889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1d439835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc6d8623e)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xbe15c2781f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb6565234)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1021e43a859) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd65a5348)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c631c61883)) (.fork (leaf 0xba1542681d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1942682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x15a29416825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf21dc33857) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xce595242)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d636c658c3)) (.fork (leaf 0xce19431843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbf57723a)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21a432849) (leaf 0x110619268))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xf21642b849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021f43d875) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1d61b43582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c440871)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11e88c)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10f1c5)) (.fork (leaf 0xc217c2b84f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15a2444688b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e636c69853)) (.fork (leaf 0xee1bc34867) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14622c41803) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1b435865) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1a432845) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d232463889)) (.fork (leaf 0x1021842f851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21a433865) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd95ab248)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b61742d84b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2022043f879) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c4f89b)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e2344678c9)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x15222414809)) (.fork (leaf 0x1722644b889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21d439835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11f88e)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb5563234)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea3544a855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021e43b859) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd55a3246)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19631461883)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43284d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635469893)) (.fork (leaf 0x1ca19422825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7a0d416825)) (.fork (leaf 0x17e27c4d897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf21dc39857) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xcd593242)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0xd619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5602c)) (.fork (leaf 0x1aa2644a893) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d6394718a3)) (.fork (leaf 0xf61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11d80a)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1de39c678af)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdcdb224a)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b21642b819) (leaf 0x12789e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021fc3b85f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b235464859)) (.fork (leaf 0x1d61bc3584b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17e2bc4f88f)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc3d802fe)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfe17c2d857) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e27c4888f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xd219c23827) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xee19c2b837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xba16c2a81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1b43582d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1be35c678c7)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1a432825) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e23a4738a9)) (.fork (leaf 0xea1942a835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1021842c851) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7)) (.fork (leaf 0x16626c49883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbc5712e0)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca15426845) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdbdb024a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043c861) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c5b8a7)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca19431825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xda1341680d)) (.fork (leaf 0x1b22844c889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ce38c638a7)) (.fork (leaf 0xea1cc32835) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xc758730c)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1101c7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x110a1f)) (.fork (leaf 0x16224447889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x116a2b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x125643274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11b806)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x133836))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1021e434839) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124898)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13623445883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10e1dd)) (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ea3cc728e3)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2fc4f897) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf21dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcf597242)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d636c6584b)) (.fork (leaf 0x1c619c32863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e2644b893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc05792f0)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd219c32863)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023c4778b1)) (.fork (leaf 0xf61cc3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdedb624c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bb426f456791762524499456391860c5a2b0c79f14f9156e1b185e28a8f0aec1454093812619f453d453f8976130c08684e9063112ce19684b28a6b0d543cd86e30dc114be53e879b0a4b28bc50c450d826608da284c6f70ebd14061aa86e30e3a1b8227cc1d3051513561fe83f90631134e00489f3148a299a267ca7d144a28ec26544cd91162cc444744cb943a29f2264ca73011e0a5c06844c79306261418b44b591fe12d225bc939126e2a2225ac903063512ce192831489631bdc4c286e0895b1da458e8762895703c40798318895308dc561823289430e7c1cd8314893f29cc21d8499810a033224bc37706fa0c6224aceed1df90ed61da8d5689270ed46aa4491876a354a245c3b51aa10da61b48c6c89130da4635448786d231a2240c36918cd11e61b48c6487470e8c62f447387463172238c3a318b511be1d18c5888db0e8c62b43ad875a3102235c3ad187d11a61d68c3c88cf0eb461d4465875a30e21dcc3b917cd11861dc8be488970ee45f1443987722f8212fc25f17910ec61d88bb888370ec45db43b387662eaa1d0c3b317510e565cd839507422e3220ac39517110f9e538885a87cb29c437f405794de015a1f1c92d166624c21f0ca750146116c07243df9176252449543dd8ed22c4c3b343d78d5a1fea1eac3a906290f4e378876687a31db4374874e879f1b5436b8a88879b0d0433c88b10ce50f2e0738a74876b352c0008d4c80a729d4072805301d10ebe4c38989062d06260c4875080c70d240318350875b30d41aa8c368747314c62a8140873b310c55d8c4486df31bc638816b82d61c6453b436998c20d64631400b97d6002c1d383b9183a0da45ec8be717ee002c60f8bfd180d0da66078c0d179e2ac45e8400b87960f341dc8be9074e2f6c1da8bcd07622efc1d7836f073a0e8c1d6836900163bec77c8b4e8017002c5ae436986d22daa1d6c3ad16e90e8e1d18b82873b0e745c9436f86de2e8a1d7c3af17610f365f58bfa87972ff46054395872a2ddc19f8b78872b0e545bd43b997ba0d5c5ef43a784be0ed45e5425f87720f2c1d383a1072a2e745cf8b9717162e345c38b7b04be2de21e5c3b317590ee61d88bba876b0ed41d983af175d0ed61d88bbc87672e940018ba687632ecc1a08bb4875f0dbc1d38ba086df0e741b78b90873b0e8c1ce8b8087470eb41d18b72875b0eb41d78ef91dee2d321d7c00b16b50eb61b48b68874f0dbc1d08b8e86df0e741b78b7e873b0e8c1ce8b7087470e8c1d38ef71dea2d2a1d3c00b16b10e8e1b48b6687430dbc1ca8b7c86df0e741b78b6e873b0e741d08ef51de62d221d0c00b16ad0e761b48b64872b0dbc5b68395073a3bc47778b44873b002c5a9439586d22d821b7c36f072a3bcc7788b46872b002c5aa436f96c60da65378b5e801729ac5a8400980122c34005436580122c2c005436380122c24005435d80122c1c005435b80122bf4005400780122b840054005800a2a640034359800a2a5c0034357800a2a540034003800a2a4c003400180022a44001435580022a3c001434180022a34001433f80022a2c001431b94e229b4542431994de29ac541431794da29c4540431594d629bc53f431394c6002a188ca6100150c3e500800a861b27f4005430b92ca002a184c96300150c1e4b0800a860b21b400342fd90d2001a17ac865000d0b7e431800685bb20ec00142db906a000a16cc83100150b5e386800685ab1c2c00342d38e12001a168c707000d0b3e3828006859b1a7c00342cb8d3a001a164c69b000d0b0634c8006854f1a5c003429f8d2a001a148c693000d0a3e3378002851319a4001427f8cce001a13cc665000d09ae331800684d3198400342658cbe001a131c65d000d097e31e800284ab001c31d80048457001c31c8004842f001c31b80048417001c31a8004840f001c3198004840b001c318800483fb000c317800083ef000c316800083eb000c315800083e7000c314800083e3000c313800083df000c312800083db0024311800a83d70024310800a83cb002430f800a83c7002430e800a83bf002430b800a83b3182400441cf8bba00220e6c5db001107162ec80088387158400441af88e600220d4c46f00110686234800883370c5c0024187862a00120bbc31300090586188800482ab0c3c0024153861a00120a8c30b0009053e1848004829b0c1c002414b860a00120a4c2df0001051e16e8000828b0b5c000414385aa0002096c2cf00110456165800882270554002411182a60012087c151000904360a7800481ff053400240c982960012062c149000903060a380048177051400240b98286001205bc115000102d608980008167044400040b1821e0002057c10d000102b605d8004815702e400240a9816e0012052c0b5000901e6059800480ef02c40024075815e0012039c0ad000901c6055800480db02a4002406b80ea0002034c06d0009019e035800480cb01a4002406380ce0012030c0650009017e031800480bb0184002405380be0012025c05d000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xefe1df8a7a8c17000441e436386c6296a1b2c3650c1503460688a728d470d5c351477d91ba29ea269c94f09a51de600082e08eef237c53d435b86b625a23b5c355022d0ef61de8a7a87830f0453d43c3878629ea1e3c3c714f511d61ad8474878b0f1453d4769868201ea06ac0d514e51d760668a728eb7033c53940d381a629ca016c33f005915961ac815686bb0d742b24195832a29da3acc18f14ed01be001806e8317062c53b4193832629da370c3550dc11d363a68a768eaf0d945324755943a29f23a9c00914cd1d3e50b8a7c8e97287c53e4749943629f2364ca1914f903960728a748d8f1b2453a46c5868219ca361c6c314e913ce3628a7489df1b1c53a44698012184a225c4ef09e62a1a1d9c469089630ac6168c2318422ff453980f9181a304c6008beb0765112e2258bfd18022fac1d9474783a61cce15a828c831b063453b433386660ce418a473194fa29343cf86368e47173c09f83a68e3329d4161804d01c91c3e651877519491c3624283148e1700242fc8612836b01a402f81b481d303a453a470994e603dc06743d38eda0f4a383c4ad059e1dc418d470592162444544470380ce0c6234bc697173115fe2bf8ec08e0315fc75f444b8896306233ec67d1789199e3338bd28dff00ec034834a8c3b08fc11e831905d618741a8432b864e0cac4f889c48dfb028c161822c8de7088455e82248ddb36ec1bf8dbc8dd733d43ed8cf68dcf382c4828e0c8dcb19644f2875e8dbf014c18c46d78692054c1a546d58f06074418d86cb800a0c62360cd31057234ba35fcd031a0a33d467b8ce915ba338235ec90d15111aee0668a728d7324ec18f83488d6f0d4454e834c8d6b0bbc53d46b394522894544457794fa15dc5448a2514351a864f8861913891a7e17785af09751a7617584e9097d1a6e53980d5153a034234cc0a30c8b173c116462f943622a453d43fb8e3a1c8c18b43f785320a0a1e5c6fb0ebd0eb60958222874f157431743a3867e19121cec72d0e4e0c5a076ca7507962abc076436987f60fdc543425f925e2cdc495400b873a1a641b483a3076231441d6800b17d6097c5f98bfd1809002e5fe83a7180e306c0058c328d330dbc63d439d991e323434c8c7d073a31fa34cc3b1189a11cc244846b86de31e21d8c46b0d32112c60d83b1074e302234ccc310896305c6068c0f185e308c55a8c2088970ec45fe8c0487670e545f743b1872a097c5fa439588961a6434d83b107661a5c1ca469b8cfa2f1a34cc66717a91a5e5ca865b172d1a5669e80071a7d1a4e6bb80051af11a466c2887f1b0d1a363468a751c7a117c71d468d9c76257471e46879d2614f474a457f8afe29f2230cedd06ca3b7a1dccee500123b9a1d3c25f17f20ee433383a717b1097e23086870cfa097a343c66717ad19f65e08a7301222f0a338cd6b060635a2337c23f044219b60448a728cd7158c18b886f125519a62b18a168ccf2f3c0538bd08ccb021c03d466386360d5c18c466185f60ccc170465f8de21d9232ec00106460b94170464f939a2cd44e3464b8e02257c430427f8ec60b3c13f831a859b29ec3218b3911c10b0653a82c1059a1b12321c8d914f50b3e3af82cf0ec519061c78385063118f62e7863d0c7f183c04d83188c7b04dc308463b9c1638341ff891314f518e60e8818a8c6f29f450b8b3914390f561d283d4843f02b4052821e8c6b271c59289ce8c6729f4525897d142d18c61f4814f07dd18be18084d68c5b1d2c53b461d847608f4120831907021874543462b83aa075c18a462586a2018c26184bb030e1892314c4ab0072033a313ca2b12da287a312c10d063105360a683188a5b148c2968a868c4720044028a7314ee00f40674621847a048c11245a98b520904110461f827a08b230ec52307060d4230dc1d700f518664388877062d0c4e295848309750c2e27484eb06310b6618582d906262a2214fca750d8e0a7c3614617892e0d2a30ac8db14f5184611e82348c1f08b411980c10c1b08fc18c4609811e0332303c90f122a0c6a23fc47f1389088e10f8aa704451806092856a8bff13ac09284be8bfb13ac09284c08beb1cfc0c88ac7031517ce17c84e90be3138456084da8bd30d6427581250396055a2f3c945129e2a222f2c2f908120faa2f1c0bb0631158e4628562805f00bc539457f9d763af42bf8a3114f517863b38b0f0ec9177e2d783be8bbb26044bf83168b73254c2dc45db995232fa2ecccf5048633da2ebc7110a11171e4a889348b8b2c4436540eb81d629d22e1c8e314f515de51f85768b83169c11145b9905e299a2dbcea506ba3a9a2dacad70505168e53a82b501d90ffe70583ff1c1916860768a7481cf29d455680e68b3f377c6f9459d9c8e0d6c724459b93e227422cbcec70b2d1666428831a8afb15f476845978afa3b3a2c6c58d14f5165638886f70a69164e5228a3b151116461428ad30501163e39089cc8b1b0f0c57383c48b1727c44e445898e26203c2c3c76f0ecd161638b89f11391160e3b78773151116061ae858089db39e42768e7a8b03148427285410ac915fe75d85b11d7915f676583631d9915ee3d387a5062d15e62638a168ae723042b9457794922a222bac71713a115ce45f83168ae31d7c59087608adf28f45238a888adb214c443456b897e2b9c26041b5827e153c0da456989ba) (ReplayFast.packedGroup 6 0x27bc3a9490b89ca2a1a3ebc7d706350af615e8a8692130ad453a47118e221c5418b49078ca227c44454903909e0c6a2a4c4e50a92137a480c281158e0a1a47fc68b0d89150e2a1851e91fb1c5c39783f714ed23ee14982a9050d23c62e7813f0df9239653a82b501c9227644e889b1511238e054807901a52386298803d0691237e1188abf04650c36184830d1511237618188f507d10c36186830f1391236e40088d98e261fea0caca770eb22ae40ca48d794f60bb41fc83c68aa315442a6888691a705ec0be83d491a308f4099886a919b1ca439283169197059418a48c9814e028c36148c788a2109a460c9e50ee61d8a455c2b30519229e443888b05be09fa38fc71f0e360c5a2c9c4ad0ee61dbc2c948a388fa11ec18a48a1931629f23d7c3a90f5d225e395889593e22712442c34b15ca0d3a441c23f013608c243cc8010e421fea386c96f0e1917562ea874e822f079c08b4871852e074c146486d945a1b22435c235156608da2d8c5b10d9121a639089d513a11c3642086768c13120c38642c594e60a8430442af855e0b145434867825214ec177869f15fe12e2171c2e30ef1219617f877890c729cc15080830eb9218601a883a90bf0b9c3bc485b836e06ec26a484d82721daa424ca770a7604a4423c18b158a0632422c1b703760c62421c08f077d20f6228842690770bbc29d834890730acc14c815b05191ebe05080830f5d20de53b82a1023a063241aca7d145625cc3644179806605e401648338d4a1b12418c33b067a0c52416c97912f60c5a415c97910a6182a414c87d125510f649d843d14f5208e49d8a730a6200f41a545bb89ce16ec270481d94e60354554875a9023173c09e84d6900b022c06848039bce38023f7cde71bf51fa66e08dd68fcb365c6d5446f9b2e36c221cc43908dd1f8e67d8d0e8fc333ec68a46878b6e339233ecccf19c919c66678cea88f311e465f436f86de326a333cc831935198e1b78c948c97320c64a462f8c521a1c68846298c0a19f467e46058b6e19c467345b78b6e199c66845b788f2192c660447988da11e4655446d86de11b464b436f88ca0dbc6424495803a006c3148a7280f70d0404281e900f50e3e1c78899113e0e14331446392be250220aca5d127d016e231805a80b3181402c4395872a304c20a862f185111961ca8465092a30522bfc5b70afd1a46348857e8fbf39dc74147dd9cea3a0a3edce5d1cd11f6671584908fa7381c70e47cf9c12386a3e6ce071c351f2e6ef8df48f9336dc6e647c79b7237323e2cdb91b9d1c062438da2876b346c1da46c19a3a0ed235eccf31a0d1a5e6788d06891333cc684400b801632da239c00b19690e56239839517e111ce5f68c0287733b541dc446b9daa3b621d8c3b1193d106e1d88c9c80170ec40058ca08767106c64343b18d2e11ac244847307660ec462746978836322a34ac41b19110ee676b83b88afb3b242be457f9d6e15fa349ceb30e0116de74885b68d233a3c2db44939d1a124a346ce8b0925124671c8490891738dc245459d9c6a16743468e408b3b167472644879ace121a240cd65090111c66b1847088df357c23743b59a5a0ed2233cd2b08cd117e694845e8873349421c468799f219f66718671999a199e65e864b994e11e6649846d86de3202232cc2708290dbe317836f08f211b46238c2508c90dbe1b78c728c5f304424acbed17fd0e865c383a088c32e141d043b9892a0ee42308ee287730ee47754495892a18bc2308ee08c5f0ee477445b78b6e3a8c3438e9a8b6f16dc756449389263a843438e98892716dc755449189221a3472244918b3a3942245c48b0d1a390a245c59d1c9d121e243848b0ce235d2245c6931b05121e3488d908903120424386711ae5121e3498d8089031a446c7447188e212043388d7089031a4c6bf44718d223632237c46f08e219c46b744718d2635f2237c6911b150ed61da846f0d8234ea237c6951a91119e24984670d8234e2233c6951a8d117e248845f0d8234da22fc6951a8910e624584390d8234d221cc6951a85106e20d84870766312c238441b86de31da20ac415090211bc2338c48882b0dbc63a43a18872199c33e841b0742105434b42e1807e29ca0a6ce311c5e0534717843d1c61053649d8a7a819f257422f8a7480c700041a88063029a0b82066ca73007a033c0668347154a19021f2c141134e0c0c1f2864b07cd186e2d985af0c5d05c61a0809d0c35045e1aa81710272045a31dce0b1c1a18ec35e4677800221bc42a883c8ce70d0433b86728cbf1db432f46b5945a28cc51786b50985198600086608f830d5423e811f022d18e61a0809d00f500ee53b803b0c711ee61a080a100f51ebe1a0861a8c0313ac30046278c4e29f2308c1330c211eb600082e508f60b823d5c341010a0e5c03d47a386aa05bc09d81168013002453345b9801216e21e8c3d114ed0cbe193832f07bd1e6614b84f88f0b29f45168979143112c61aa84b08dab1dec0e58c2318421b4c36a810514e50fc61f78aed07e119961a0809f072e077433246138d5e1e541e644538aa6002422985f70c250fb603880ab07d91e061f98aaf07d91dfe4968b17126506461418ac9050d054e0a98187097d055e1ac84eb026a06dc0928156831f29dc0c78ab70321039e07380ea8b2b26142ca40bd86ae02f23a8c75114ed))) (q (ReplayFast.packedGroup 6 0x2d3e0be800d065a00cc5a44b4d80660d22225c0f501ee112c25542cb8a4e0b2a5a5c2fb0726217a5a4c02d06292d1e067895100a5187e2e7861e8fcf33d43f38cf6968b29dc14c87588cd719ac4954ae3869a2b8c1a546178a52185a30ec5290c392ce604f87688dff1b5c37f831888d311a47324b3594ee059458e4b318a9e135a597c54f09bd2cae35886af062d2c9e53d82ed07812aa64378662878329ec1e38aa907812c9653d843b011e0f0a590c04901cd02460488a72963b29dc2988b1c8c3b221401c861c963f000c2048318963b00f40c64617863e185a58cc4ab01d92c5e01c8a5885a30b443b24b1594f6210451585c2962705540bb86b696230bbc312485790ae182a586c3df129219ae43a866a955b08d4556823096170a8410e4b0988762b9a582c2b910322c12583c03906312c16051822c960703544b3c6ad12ce29ca57ec6b10ac52bee57b80530c620c6257ccda71b8e364c3f248ff8d4e23fa57bca7501e2026407449af8eba01dc3ad4543902e26ba290c5210a852bc61c8844d14052bb66518ca50396074418c4aeb88b62ba605183e895cf0bbc294834895c30634064875895bf087407f822095b7050437d84da95b319642774ad581ea03dc5434119823204c6098876a85c70e4c17f82e295a7066c18c4ac7903e236a562c8730cc51eae05087aa958313a417584b8957f02a403b821a957729dc0948035806a29460b3818c8af329f4526857888cb0e542328a0518190d3e1a38af1069d1f6653d87d90779290653d808f14da16bc3eccaf5077d198e4a886ad1255104e21e80cf082624ca23cc35906350e865288c9114e60e845fe86630bb628a423c414d829a1f622cec14d0b391a5652886948873250c21c4471928611c2314ca51148218a468a448192861202380c9430e01106e528841a876729441d9436f948229441b743b194a20ec2343ca5114821a1a302ca5114821812529ca4114a2198a317ca51148218ba521ca51148211e2236ca51148211b2232ca51148211921caca5114820e522dbca51148216dc675469194861a422bfca430afd124e52184928d1b290c34647db94a61f6a245c14d091512460a68e2d092117de5298e5888d3294c72d44578b96152c22b82c70bee11a255bca7301e600dc06a4ab5827a1daa559c2b50f312ac6283853d13912abe35388c512552a960b7817306292a7e539843313292a7618c830b05d612f254dc13f04692a660bd817d06292a5e39786a08fd7176468147e78fd61f9c18d4a9594ee0a640b4818c9527207c39587fa9523034c54d80d0951f22d445b8316951b29dc01e82a110912a2e6dd838f1b792a165398433150700cc3ae4a818066221253fc65913ee221a53cc2b9104a08ca538c40308162a1a537c32306520c52536ca7b011e16bc1de4a6b94fa1e7c527874e83230a5c0c84a6982c60fda533c5cf027e08ba532c2b5050d298e5208a5108da1c3c2ed4a61853205a41454a5f869629761bc837b150d296e04780910c292966539875b154e034a324c6490c8e0e8a52bc089047e089251cc12914710b16539803d08760b124b4c5af12d128e601e853b032d28d6159828a88e715f434985971471002e528847314ae324452a8a350015295e20d800a94ab06fc63e4a539ca6228472a4a51988604ac6224a4393e23a72520c3a114e528e676d83b8946b0ecc1d846898d4e1a2436249ff82ce27fa519c1691463153428f4a298e1e31fa510c3010a9a135a50eca77006214ac50dc1290319285e0b389f8808b0114017802c8abf157c2a789c88887110c2134a15887a10bc3bf4a138b1a235c18c4a11949a25f45104a0f862e0e74505c6ab0ca60e8a503c2f907f21e02502cc2301f23082501c42f084d2806180844d07e5177635386ab062d140618b85dd0df214024ffc04f13f127f64f8888693f300c4016426584ca09ac27949f394fa293c3a449e7860a0bf43be49e593e219641ce88a6808700bc021802c93bf153c28f49dd93e219644434761806a00b2378c76d0de21d82489c30b0ad11b4604a89128d9f1b443678a88924b0a44492411189ae137c17c8111063127663b686ef07b9272e04e807a8597148454342a7854e0b2c27942c98b9e0b224d8c76d063526be3b78762935b0ca4191895c92ff20fc305446388c627724b4c08f12d10b26181897e85230b2414884f2935739bc73e49a9826a13ac2b449a7921626762d2855a872b2ff41ca499b86162462230c3290646256a1d0c461007e0e824cccd9b1b5d1e1e651878719490fb6068875d07da018418c499793861b224cac0d100c21d722c6ca7b01160ff42c641bf994606fc65249939c16103c706498f94ee0c644228037032926362e987489317136c57584de93033984737497f9216136a4bbca75014603924bac08904a61bca486c90d0e9925c62e8874892df332c6694969825208724b3c0f314e9181e70586071c1925964d986c892c704a4260496185fe135a4afc2ad057e242a4aec1e703d20c524adc1db03ba0c524aac0970179252e4458b2f1119251e1738314928735641788d5a9217139c485494185360a4c543493f8cb229d2492c2c10eed024e049875c9243308c610810b820a042c18c491985fe17c248bce031c2d244e03e87688417082c102826904fd24464e989d71511243658c862c8ea7) (q (ReplayFast.packedGroup 6 0x36ca4b1c52b12c51e5618a80a107d11e4e3c98795062d2cde24b825314b9190e53d8643166e1df2455c1751155294653d82ef148110c6175869d157a130a214c4290861243e53b803114a111e6204890f08f130fe53b803700ba062a61ec31905da14fa603ca7301e6301a574c5cf15d12bae18085cf15d500ee01d831898770b9417f8349028e0fa261ccdbb0c8236f261bc0a315e930d622f8cff1a2530be6dd86611b7918d64f88b23138a1cbc31a853d185d30ce1c98314816b02d41164b658bba2d9257ac3e915ea0faa27cc29509f130c60548318983f307c3a74c2f94ee0a54539803d02520632503c4d5140e0fbc04c8318985b074c1454c2b80ce03aa614c11f0975167609e87c088bf167422f44398b3a10e2233c59d08cd1b062ce86c0876b16741da4c2794f628bc30a4c25883e108c1f44c1f96521d2a60eca7b0632135417483c48c3f187c0f34c1b862a047c60d447988f20c6260dc8a3061615aa60cc43d10e61dfc53988af182f10ec53d4c158c1214a428f4c13809a00b2608c951114d302e53a8c0981462d62603ca73006e2072084c9f1021122ce1cc88b314f5138e09f84e2980b0fcc03a83e8980710b41c8842698030a544554bff8ac60d545a5452594fa22bc2924bfb94ee00f454a4bb383fa07d432c8bb297f3049c27584c097ef1b9c6fb496f9a061afc375896e97eb16bc10e4bf3887a10cc21d892d115e29ea51bc651146d1e26651878919492fc632c881f059d2fbe6dd889f1b792fb62ec8cfe97d321d432b8886900f1ffc4038a888ee319443b8876297cf10f44704b0d83e207bc3588b0c97cb1e5c5634b6d96da2dda5f1c08901ad030615a8233018208b25f0c10d09851a2e34586c296cf02245b34ba78ca62e9a5efc2b504592dae04b8b6a966304fc598423b848208ec5434809825620243b7818897bb025c5514aab90fa2aaa1e6c79d07992f6e11e813715592f663cd879d062d2f5e539829717ab29cc0788b768df31be43704a118f2228422b3c8730acd2aae3558aaa97a729f45d5874e97a316cc3aa4bcf814611441f44ba594fa25cc5d2459d9a420a9468f43b18b3a0ec45678c9887630ec46584acf994632945678c90979b374c6e88399116629ea5e5c29502d21d1a5e4c5b314560f0a36cc6d30db20c6a5e3c5b30ea92f160ea848f15692f0e568821a97830ae414681d2977f29cc14b89ae893329cc24c831496df14a41728348837b29cc21d803d0d7506e60de81b9150d01ce5b68b6f00e602f2591c9cf1646271257fc60302ea0a322aeca7508a2014a1d3c3a70aba0c0457f84d8837f31fc3338a77195a32bc0df8c910c952ef614c85b497770ae415a893f0ec516d62da8284977329ec49d8776976f0a545dac95b05052ece1ce875e9157074c4554bb19c2638543738df70fdd2ebe4f88574975b27ac2b84bab873222bc53d443188622a1a5d4c29705052e9e41283ca974b22bc35e4aab9176253449543c794f60f1455583c695bb27ac2ba46bd945628d2244c6bd091233d467b8ced19c22b722ebc9f70bad28d653e86c9165a1d2a4a1c17514691aa635286a9075d1f6e27484eb061612ac5bb46df82421e8a248ca7507aa114431886de88e312443ed445f88be11c220dc41b196116761d88cb2890f16747078e24890312044a184871b492e8e2408da08bef12046cf459d8b3a17da245ce29091506261708188854b0a945394b5583e607bc43e8b5492ab00844aa4ba1852e256c1434b4b86660c543048b4a973f180c14b8175115523fe452867911fd2c9621e80d2908729ec2d78842801327bc0044a9b8b662c922e9ca4f0ba62a6a51cc2a1147123f639588fc91bb174446e4b9d8a5214ec29e8a770e42193a415c8bf105520ce3ca86791065286653e8a2b12da28620bcc32d02f12e6e23d82ff10bd14060fe850082bb01340ae42e3864a123417146619132190444f84788907120c1c982e70cc12e660f483a90f712e5e23d83a505fe1972456c7930dc61c6c370470d915a1c32333c6950ccd2e5653980f1099120164028a72972729d404b80e897231e743cd8b8f90fa21ec18b4b8d94961d2a299c5370a662a1a5c5ca2f0e912e26246848f06292e1e3cb86c8970b28ac53e4b839c4e122a5c0c5d30e9514be53e89890a5d2dfe32c875e80a3014401640d394e600cc0694b7d875e1d3a4f9ca7d115228bc3c889f296f725f453e4aa194ba0d424f2c9dd10a6279251bc7710ec91e3615a84a88eaf28dc3ab445594ea0ad422a80e88a0307d40f8878d0a0127e653a80e9154203aa0a6c14d0fb505760ae89f896f311b452185db037e3242551ca7501d22a8c2d0407380da01cc1104b7794e6022434d4b7592d627a44344b739c262dc62fb8e230b392dbe05280ad04412db603b80a904412dae0108019056a183a4d8c77113612da640d87fa96cf008400f80190c1a2552490c021003e24845394b6590e62544495438d9b760e346de4b639b7a0e246dd4af39b762bcc6de4b6192a22d7e32c888a96bb29d44a886c296b713ac09b898a96b329d415a80e896af058c0b3831495232a445394b5593d604261ce89c48207242c08181090615089e2d7808f044d11965398bfd08c92d4e05583f096a300dc0dd8196801320bc004495589562552306c23d0c19054626b815109bd22e645c88bd062d) (ReplayFast.packedGroup 6 0xd9c1b580e49a7f176c33847e38d0e17643f14d3d8ca61d7a0dfc1bf0fad324e6e38c929a7729cc01e82990eb534e653e83af170d34de4508b869a6b2d5c3994d33819e097a63aca770532058c63a4d179b36345a4b5c72b12d534c66918cfe839b07345434d2f962612aa1f3c30307cd0d4e24b83529a5b29bc3b04d2b85f20c62694c95113b91036412840c81c3114407083e88dab176c36a8ca49573130c55c84bc928b24dc4a289329a4f0aec146484d82b22132692c6c9145e29f2691c6eb19c11b5663f86d514ed2fbe5f78438997b32f453a4d2181460b0c0724d1f90e62cf25f7cce70fc51a4e6dd8dbd17de1a4a68ec85514fd2be653b829913fd2bce6498af315f1346e0188a729a2f36bc67e4d1592b60a32689c53d139114e609485390b5a12ea639c04d07a92ece2ec8cfe881b1bd45d94405880a103454349ff94ee00f46394107820e040a19bc33713fd344629e8c5e8dab176c5bc86d5194500d653b853b0069343e68b84669a1b29c41f54c3f91421b1c25c4479881e11e23edc03d1951063653b89fb052a29cc01e8d0d10e629f40c6872f02ce058c59e89c5114204a42ff8c5f03161a743ed843319520f541a3846114de01a468747db94ee0a54094898713122d9453a84ab056a03b461f87da831b343453b8a73007a0a54094818c9a1f1b44185463590e625cc31a4d0d8a7629da656ccad0fad2cf64e48b3d138917d60e585f48f2b0f543ca4d09856a0a2a683c95b04d51af653e89730d791e3e33c878e9a0b071c52e4cfd9b8a324a67dca7d145e1e743644b45807a2d12340c089092d19ce3408672931f29d44c784ab197d0db61b0836d0d6d0e061c0823a99f3192c2ed478f8f1e1a22679cad1045d33c62ed8cd48c6318c43064ceb903e2dfa673c5db0cf933967058e0d132611e23f4c7e5185e1fa2671cd9d1b5d11e648a8478846332041184cdf9b8a324c6f542d599463294576835705a92aee53b8295157500d601a8a7699bb37fc5b94cdb9a26117a668c5db19aa33a2569c3f3180a2b4a667c0a30181333629e89cc999329f45ec85248e33028c38c4cc790e618d2662c5ad150d330e511874a8ef30bec3bc4429863a10a2317c62f08712c1640c89d8920f0ae440c8b0515a2028c117489f913e241a660c30315b507fe0ff8203097532fe04c89f882f301340bc46558caa0e8a508ca2f142132f605180e4997700cc0164cb9965624b265bc94910e624ca65ac2970e8d32ce2558aa28d1712dc49a404194ea010432c89570d1532c621a836499571f943f44ca988660d225c3ca7d145e2e1a3c1c4b70f05093e67a824f19ed329e0f082b50501328604b8318947728ec3a545d78cb2175a64fc1210ed5327615a828081fb026407e84030179326e5118748952715ec54947078dea1b82326c3d3063619343834c9790a2226444446e994ee1db4374875092d720643fd48279026209c488486992d621a258fcc91163d082e1058906963f294c58f4c958cae0e8a239c49308e531964c983190813382c2048e0c963f176c5148b788f07179c49a477b9c1638344c98b1f0c0d05de0bb83ea85ab1dec3c1831a85a30b541684bc5823a2f12415c8411055096667a825919ed010630c804084d704743b5426384c609ac3b14c6386ae0c6a5f5c1370ac927960948bcc808319644ab829f13c900be0178040832704ac0c9469391320c6a2cbc6930b2d2f362d98a2b0975015e32d805696f3318c5f58b7887432fac63183a094c7318c5f58a628fd32f343f4462997d6318c31447cb979a1f2a2cfcbcd0b3d0dbe5f5836e8d0f2fac63186868c0b2fac631860494a72fac529462f97d6318c3174a4397d6318c521439597d60e522edcc630bb516de6318beb0b6d002e631800b198e33722becc650af9165e632859699272f346ed4aa198c633123ebcc63198502565e68ddc80ff025403f87688d8f16cc36445c58b8a1b1a020c041005910a62148aa08fab1f543eb411f823e1daa07dc2b101f62e4a647c95713b912fe097876a838b12ec0e284be88e731942bf8472991b16cc3ec8c8b9456023c53d4c8994fa22bc41a4b318b9e2cc2643c659053e229a642c9fb0a9e27123c9c793158d320e32c89f10ec51f863f0845e990305043af4c7594ee00f463a4c7b94fa28b45c34c7995de0d1a63bc0cf129a0faa63aca77023e31ce29d818c97eb04845fa48b3916622bc1e24c7194ea254456c487990361e2c43c4c6f892e2212112c10f044931b614f8c1098d714ec1a34c6994fa22bc5c54c6795e6369a632cec30ba23b1235fccef0d7d262e0a085d1134a262a2d8ca7d12fa1d5212eca7d0b6616c45a1874884b3097412c8318909b047c4264c639972078465d47eb99c233b43f54c6183e2195c6234c5f89862af425f4c5d828221aa62dc60d0de53166032831898af11a47384c5590de21d418b4c5385c20d225a6c43b1699313621d8c4c919705b44654c518fc610e230bc3190072185a03dc0a1072e01ea627c2ef06a1313601c8352849733d41258cf698970ad44804c4994e6022c21d8a9092a704a44a94a51856a29824a9c2a114ad1b7621d8a508db7308c61086dd0db62a223a9c9530ea511b65f58a75181e281423648b9862e22e43054c478c32252a622c60d046d11965f58464988733546748bec97bf028c5ef4c418bee)))) (q (q (ReplayFast.packedGroup 6 0x404185480581e220126c6c4770c060cd46c64def856a37a64ae828080eb02b403a82389bb725f46ed4de78956092456a4de58d5a254412f49c7938e2722046c08d07fa0f0a6f1c9d5007a29da3d6c08516711b3617f87ac8d871b0c07c86cc968b29dc2988b449bbf2a1418a4ddd905a29f2627ca2b1b590c162948c4e85eb0bd418288889bb727a44398b229bb332b438781be99f3324453b8c7d0e1e33e26ebc5410a962b52265ca7d0f2229342654dd594ea03dc22480e88d031c6c3404d859b0a0c6205cc60d0632088c05c8aac89631e942584dd386320bac29f4dd194e600e4079875a9b9f16dc66d4dcd819e25241f74d6b86320c2c6b5456d929215b25b8ce1516e1372605188de9adb08f46b64dc7887a0f8a6e2c02f06313666539843b00661aea2f1c8af14f60bb46cc438b94ea0c5402680ec870701a42f14381847a08fc1c0838307160c626e1c13f058608e2677c4c7062e158c33b40eb94ea03c40754955813e1da2126c955048e09345434b4182821d92189c1290625271e5a089c699a729cc21d89ae80a32a94028496f99a61fac677896e9b83050437d822c90b325244398859110d1e061c982ff0f0102f61fe809901e202f26dfc2ef079136f632c8b5c9b73173c1fa4ae987aa2ba26dbc30b17d70c643068bea988711341808c0480ef329c03b8d548b6f119434a8c99195a33542db8c43169d36c617f848d166136b653e88af0d9118164ea89c688bf181422f4cbf94ea03c465f4dab81062c2a6d4ca75181e28145294da588ee0c2c4b14437886e29ca6d1ca7d0ac61b226d0c0870ed12bb6576870f14ed031608980c5045d31663cf874e832b06545708c588c6729f445d86329b3f07843cb83f69b332eac1fc83c09b2f07740c8410f8176043c1174a1b943629da50eca7705422872109c2b512ba2402100c21304020a0a12dc6b304b5365614b81d314c93646539808f054206f26c7c3e3126621bc595438797fa29cc53a8c0f140a0e1a5a7c4650d2a3264656864b0bb62d3c66586050bb21f82519c531146536362958a329b172a6465a4d8982820c0c26b4d878d5a3502271c31f09c5361618582f709c119be09384eb0979155e53e8a2b1b09138e23b84e281ab020c06a44e394e619bc29486b706fa0ddc2ab87231b0e1834271830b01360acc5334d8794fa25f439846d5827e19122f5cd6300e50a8e29385eb05461b52585c1291615361641686c89b0704841114d8189ee13ec56a4be197c212ea37cc4c70df11a064c286e084a31adc12882230de6049c3404d419036350243cc6ad10f1174e53e86c90e9607842e94d7f8af61b22198c3a50661148e53982a1194d0af62cf87cc8557148c1bd86b684a30ddc1be825084af0aac15e425184ae09426bec941051935ee52e852d06a119be23b866e9acb29f43cb85248cdf35943378a729af329f43cb8d77945e357a337cd770d5a29f433787a50f4e26aa337cd7714fa22bc3918d5f0b6628bc175829703a61ab433783e280e71834039831889c7173c2714d77905e29ca271c30109c52cbe09f8b2e9aeb05d4301851e829705840a584d8971729f43cb8b8a84432a1c11d829d044135ce086821a9ae3274c4e84d6f848a29724d5c95118aa097a1b1ce6d09da26aa12dc3631511095e12d8257063135b609982389acb29d402a82c31ac911d607b84749ad704d45974073811201ca324c649062d2dd64398b748cdf10f43378d630c2d35a6333870f1959215e263885697bb29d40788bdc9ac708f46b14d6789561a6a6b2ca7508b632f26b1c1270445358622684269abf1d245a186c89abb29d40788b929ab7114457d4d5994fa25b43984cff99fe119a6abc8a11389355601e84330eb511b65398bfd08d9354e6e48094968b2d1453b4779915e29f2198c3310ef110ae215890a952b29dc29581291529354610286069a9f0ae44804d4d90a6323a4e7c9cf13921cb41d74a1b8542286a6a5c29512b60a0a49fc93f16b932c632d8bb28da71b4c35146d58b5a32c2235ca75181a1b521dcc46b077103ae04c80ea9a4721644ab8a7e88bf1f84691845e9a7b196414f4bcf860621645e745c78d5a171a636ce1309150dae159836a978b29d440f895118d909ae40f8d3c82cb059413541cd82ca2f120d4c1a903992ece5d98a749a932b8418c4c238d5a2f5453a426384c60c6a610cc230db230826a3c65b0ec9349e14c815b1a4d34661ca864a995f37245504ca7807a10cc3ae4bb3813e03aa5a7cccb19a619c45d94b379c0a385a3e5c04706151c0605189f8870f332c3028c510bb10e0611d83870701094659b825114b91b7e23e81db0dbd1b06008800f169d120636084808afb1b0438043b5876a1c02235c57d08d5025604a87ca98c302546f84aa1812a37ba20dc41b15410ec61d88aa088cf346423347d7995e1f5a507cb8f141d2f963cb8ca6979707bc6304bbb8c062f2a5cfc6ad17c92e6e1598bba92ab007c4aa48b188ee057c29589de905f074c5cf478f91621e3a3a9c82f0ea5062609581888fc70e4c5cd44398fc610e26a2ca7515aa03a2590ca7501e62c8269ac2991a6918e6041863882e3021c0b84c0182b630026a1c8191a831e2c3fd4d3199fe1f8207dc0fb14e9310e6988c4287030e043064c2d94ea207c020462986b212d222fc62908bd0dae14a8c2c86cf) (q (ReplayFast.packedGroup 6 0x23220c6c18d09c113be4398de4897f046c25f444b889613c427a8ad484c72fc4131429f814e028c53a881f0d5a24fa13cc29f09de09e418d47078e221c1a5b4c2bb02ea0a6c1464b5994f616cc17787d8883304dc26f400380063142127c419087a1dfa001c24f000528664578a18964f0b941894ab98a82139426e456d90de15b236ec6dd14f5258e53b853b032a0bac1bb83468e331c6453b490d94ea1ab44a8829e858329d432c82c084d30c6c4d882690ec91f9e09d85688497256c5d440038fce000c125831891a316cc2d78a7b115e357a028c03300a1216e054822e8f0f1e1c6318aec8f5b29d432c8957104a1a3c27947ab8f3e2da2381c87b10fa332231bc9af0e0622121b2c29b06c9156e0b38bbc878325cc1e041d994e603c462441cf94ee1c5c4d8890c825b04b40e781d9150d14d615a8cbc8a270ae440c828489f329f445a8556805f0cf401743c1945a1d521ccc60115710e4e1d78a7c837311dc2a789a914ea17cc6b584ab036f011c07641b5864e35d2063c45d0e1501be0e980c7027e0acc2a781690d5a29d4539806f0f8206e406381b504de29cc0db86b10d5e29f41d78d64836f05a40db41b994f6244c6d8807b01e20e2a0dac83914e501be0dd804701e600dc0da806e836f11dc295854f12a604a45a8855b108a36da0c9c5450aaa2a1a08fc3150c12047a063c0c71801054e0db8125032d031e29586030fee1abc53e86b1098e29cc3568a7504fa09dc2fc85ed04de1fe40b483c1018e1abc53e86b1098e359453d8a730d5a29d429a80ed01e203dc0a988450372216c0c983990b4a2c9a0c9ca7b14fa131c6af8c7b0b6604ec3d582ed164e13ec1c984c3062a144c0ae41538d5e29f435884c71aca29ec0a08a730d5a29d40c98b2b000204ec3d581790629031e063896914e5031e53d88af0aae18dc39885d111a204a40518b510c7e031c094852b0a2629f46af85b312c62f32063c16909f236f45398169052a074c49d83e30d5e1fe435887f3194e155c063841310fe14ac094803d05d60d340a98187187d031e2958129028205a414a80e516b2031c54a8d7b032d0f065398a7d098e29d46fe877914f6301c4b48a7b14fa158c0b483c1036e1bdc0c943c189aa29f42b1835514ea29ec1cc87ad14fa2f442f183c109563802703ca7d115e155a6feca7d098e15e46fe874e9c030b9c1c54bd18b662f442658dfd8ba22f7a29ac1410d5e29f435884c714e61ab453a804d033a064c595800102761eac18a41938dc214d40c94dcf90fe36f6298803d0dad35ee0ce877507b9258e0b08962922711dc4894cb394ea0ad46594d698efa02443ae459b90e6166a679c9eb07a52ca65ab83f6938f14f429489c6912725f44f489c4874729ec1c8808c86ff33cc116434b910e224c1d1837f0695292e52588c916521d3a1b9c9fb110d0dc61b983709aab1eac5a5437186e20392653c7f7051532960e98d62994736545658ab295730c641858ab88ec3196c3b047958b9e1e52284c65913ee14222adc13f0b9e0542120c2410ab5314e2ea856314f9156e27d855a92d30a844b4467f8b66368a021c043062919d633a867f0d8930c6180881096f3057c4ef4b1f88ca2c7a52bc1d3052e295a531ca6316f229da5dcc301106d2e865fc8ae50cdd2e362a5890a96772ee417883488c37186c53e4acd863e314a484c65b0cb22424072441b8836328c1d883b318fe31f45668ca482ff05ac0bf493d94f629cc21d893c93b714f44ed4a43863e35ea22fc45f169d16de52185b680a3004402846f983e21be256dca431b9d215e0fb8856811b023453d46818f4a1a02155c31f05552a4e6aa8a72943f329c539475594fa1d5459d86c8935b287c53e44b18e4a12c205ec08b017918e60eb863891cb35a40df4861885a2182464cb8d14f920de2e783ea834f05040d387648e3300f441b43c794f60ba41fc83c6829314f44e34145828a052426b47018e3229d2361c70114e918c601f875c8843173c2f942e18c6208e20c0c5d118d10166193805881df0be426d40b185f204dc255405994fa26b418e89f106460ca420e842510fe37f4450897312fa173c0778a7501460ad44728b590aba196c02c80a30b9e06cc210405980ae01640c086c313920b8429e80b11032030425480a906160c641758c5e81631b0c15a80a30b9e25cc4508def120205fc09e80b104721a7430642e18146173c4f882e10ebe050411c80a906162b6c17c860c8d871cbc3958dee884317cc6e189a918610b864788c810d3103be6fe8989130e26b418e89f106460ca420e8417084a108443f85dd14e623f44e480ef0572207c5d040ef94e634a418189510cb2173c46483e911ee36f436182b501de365453988fd196a29cc13681ad0eb6355464182e114ee1ce45058a929bfb26b4212832b11fa29ca6fdc7171391157653a80a30ab933e60948cf89bf325cc63d4cf98a761a7a423c84714ed02de1788a5a816b02dc05a4c5998b229f25d8c5830bc1122e5d8848a963f2c7c67c4df585d618926bfcd7f14f9357e6af8a7c878729ec04783bf07862b7c0aa80729be729cc4ca85ea9be316bc173831288e739f4757847289bb138456184dc95730bb455c4157847a055a2edc5db19461dd46524843909e222444c835086970b841a5410794f60bbc421410392ba1cca080c103020e) (ReplayFast.packedGroup 6 0xec47218465037d054e0a983b108ca1a520a9c00b02a6332c2ed8ccb0a8e0ed4685820d0afa08e453e864b14ea1a5c0ba8cb50bda17e414b81d30f16083c53e8a2f0db9083e6af8a350e9222842e880a3165e370c225820f0d35176e72283b50afa342c2ed8cd910f229f20a9ccd709120ed42be896f02a62482472c03302e60ca4609415388ca1a544728d1b18fa10cc01e8299135e218c0ad8299007a10cc29d86df1472054c53786fe9243342c2ed8a7d1c7a29f414b892114fa0a5c6078c0d0d5a254449884650d2a239468d8c7d1c8205a453d8de517aa373c4228a3892430e5434a88e51bb2346c63e8175007a14c40378bfd1c760dbc4a8892112620b1453d8de51b9e04a46c34e3d88ca1c843cf88e518fa30fc6ba898713121d0c595896a9b0f21140cb4ced872a1a5246cca7b0942041a43cc4650d2a37645cf8bfd1c751a961d288c68d2f22bc71681068c9720043898d86847329f43258b9f19b208e2108ccd9042108366658547076a342c34b8547076a342c2be8a7d0e42332c400820d19da27c46a18cd90d7e33541d0840d0d521a94350469790f229d211cc3a10423335435f420d856a074c665829717aa028c36e85cf027e35b411c8211041a083c34d80f309561a5c45786bc8d2f2a7418582eb11422e7425c4547852e332c72181d30d2e236471e871719da151c63e846511c938f60e98297181a0e5434a88e51a3631f4159815b051533b668d89f107661a5463e8395181e2094641873f10e6272246cc1d3052e328c60683950d2a250c68d46978dd621e460783950d2a37641d8800b09121a5c66b8ce1199620643c58bfd1c7a236a325c78b1002192c23288e518fa01bc46c464b9a36119434a45db99c21764676446b981a0e545fe88e50c9633542ed846a8e3704fc1d346f981e2022c06b46e38f1607d438d86e30df13926400878b11b2165457e879f149a2cac4c1874e9c8f0bac35b4e4599c2002c2ec86969c87002c66c84889c830b1463e4e3f8a76054a71ec6ad1c7729d46078a0506dd1c1e1d7870685ef11dc17b4e398b6626b2392cb8f13a1126619484988a131c9440f85088f8304ec3e04499885e0c8c01e849882e30e7c0b84b01960238dc3044df58a5237d271bc2ef1699088e0898222823f232c08f4d69885e35a257dca7501460ad46678afa82c3058425d4e35856a028c1194e33915e29f247fca73129a22ec4c489870bba23fc1d78b8f141e2aac49a803f086e2efa47fc79d11fe1b72718c02100320a5c306808903a61bca717cbd911fd2f7653a82b517b93526707828a8ea7274c53e856f0e961d4c511891090af2704381457383fa15cc42b47fd94ee0ba42988d4881a729cc255808b01a5089e093860d044d1e263c587fd0f112bce53e83af0a49060e5798cfc80bf017c03380e680b7016c0c14e2d975629f265bca750956168a383c3170dc61c1a649c8a5196d1f9667e8c9318ce1f92083ca7b0876041a3dcc2e50975148e53980830a45177e41880850f71021e53d80870bbd2a0e539808f08760a5c5414621854218825a1ca7d1aca2d0c6344e2b826e13ac26d4e2992ba167418a4e278c062ea22d4c08f0b5138963018af08ee31dc458d8a369c470a944008286997326244c389c119712e4e107823890b729d45c9809710b5388653e88a9171538761818d289a9b18646a64c9b8f5e2d5a5f1c3150682020c1d786c716151dde53d82cd0eee0bc44f2454782b6151a505ca3f193521f60788be28e5b1cb443e8a0a9c2f05a42da4d2990e634a26d9c8731c2d346e648870f18b931264008d1b14ed0b5e2e8874e85a70b5c16987648f9729d427484eb095611440768af70f9530ae2a0854b150d17fe23b85fe8cd325445574501949a1e444be85010cd12c7e067895101c919d646286748cfb2c7c33e4aeb8ba231221bacc2b06e92b4e56984e08743303c53a8a73140a0e8217bc2f709d21372548c8bb17562baa3e3c41315211f163e287c718ce36ca56ccad914e921564a8885518aa221a70dc4650c95336e255844b05f217c2666c9eb0e5633325f6cbed19b5385e69489f105be2d8262ecc9919590f2e2b883cb18b9205e40b85869c2b16bc6b14e1188fa046a6b4c059118d236640c88d891bf0cb45a6484794f6170c49d8d688c6f1d6c36b8636839729dc423818b0396320a118c8df0461383e15482b7150d382621d880c885710d42154e01965e137426d81411bf935160e98297050d302653a845118110ac61588d44832b1d6c4d781949bfb27ec5bf47bb8ec61eec3b24de3886218326bdca7b114a170a6bac9f110e62722098c31f0261340e4f88d1e99db33b46814c8d93e22dfa406ca2b19191e2640687fa8f0f1e243c34c7b90fa368a317cccb0bb218ba631c939126e160a498c43b14f610f44578930877f16cc64583be8b1f27542c74c49949a2f7a1a4cde30a7a0d22525ca4b14f90d2663c853d1bc60d2261fc873112d1f8634385d90fc10f061e08a7c8a1b08f428640bb8176065a5e3c5d1178d3006439889297a329dc09489fe944b289451e8748979b1cac4f589c4978b19645e24a31811e2fd2098c5291461046e08d813093bf14a44ef414985de0d44182814891af10ec01e883a882329ec2d28411077921964978931118a2e3a27aca7b0722235a253c865094e2462278ca7d12fa))) (q (ReplayFast.packedGroup 6 0x1c061801103c2079c56b81e9066629f45a18a7b1696013c5cf820914ed013e53a804f07c1082646b8a728023030c53e8797000e09d4061801104d605ec0038a7d05362e7c7248a750e8e08242e78e3485370b1453b427594f62d0a135ca7d0f2e001c5a18a7b038a2d2a008c26b018629f40088a7284d705f450e8a72802300440068d8b173e29d2061ca7301861b72128ca7508b62c82061ca73052e29f40e98007063e14a40618529063e01f453e88af14e638c400386ad04a229cc14b88ab000e29f43568529063e074c3d387a50f3e0a6c0bd817d04ea09ac539829703a60bac1728a990106316c4ca8b8f17e509ae35b837d06ee183462d886b0106050418a80010af627ac135429b8a520c7c14b81d3051a0aa415b829b0a520c7c2d385ad14ba1adc24e8130853731845c78bf284a3234465284970d6e0bac30b843d07c5030e53a845b01460ad45908aa301ea01cc2d385ad11a21e7c0e7860f18b6173406180bf14bd073e1bb8e4680e738c414b81d3194a01cc24b8e46838b02841cb8da08103092427e899c80fb29cc219807d066a180c3f082970b6901f6294847700fa29ec53e8603066a001c45781c50fc235844be851f0a42074c2a98b8714e60204151887118c238c41ea82a90b4e12fc21482eb0c2d07162198a7281530ddc175834c81032a041af86c080fb24c45394049903e1c4c32640458572207c14040078602153418f8477117a001c185804914fa020430185cf1442050438d807d13e2323467582b90152141c2518331008a37a2054c3010a9a11dc45e800706160c7c0248a7d0102180c28f81d30602153423b88bd000e0c2c18f804914fa02043f083010a9a11dc45e800706160c7c0248a7d0102173c51081410e3601f464682b908a627c4675860314e623ec215404994ea116c02480a306e902061808477000e173c2a682f71c5629cc60c8616808b05f4022407d8e2e363453b4007800e11dc3018131000e113404d854d08ee30c418088d302fa36e40528b990cba0c52003c08106ae173c23b8a2102821c6c2a6807d14e629f45ee8e3111fe2294294831f15562534297885719f633242be893319aa23d449b8939117225fc178800717ce2b343978a77039e27c440b8752800f0c7c29486b706f20aac28f86030bf217b43bc8a7d1556001c42b887b13820a5c0e982510b66169c6bf8d48800f180c4a68a7d15561de42f685f90efe2abc1278939126e2f9c35c83af159a29dc38b80a90e2e0d243a980070ede2a1c0e2818910120a940e985a704a102a62ba89ef13c602a453b80070ede2a1c485874d0256169c26240a98ade330c25b407d80fa2f74539407d94fa01f405280ab0806153423b85cf010222bc18085bb157229cc718885719aa0a6c068407d8102026c2e784771442050438d854d060216ec6188ab9177231dc223845914e625045398e31115e026c2e7852f10ae104c49585dd135e00040e9803d006629dc18a871700fa1a6c0548a7919190a6e14d89411c1e1164385408194f611dc241854d1862020418a83330a5238dc5394081813629ec040839703d21da24dec9bf137a26d42cd4cd5927610cc3bf40d594e60a5c06a4cc5875e225a30ec3810c392b4611f830b1bc52b3e2d38cc4836f29d407981b694cf11dc62f47d7946a1b240f088f088cb028c4788ad114cd08662328cad0fae2b3c70d4215842a08643ae45fd8bfa374a118ca790461329e01c888498c338c414b8365194a094424b82eb110a2d1601c85ea963b32b452a8394917b153426e4729968a032458e405580aa1d7a135c72904d51c1638289b08b83252445e892a89832a1c11d85c0897b130457284bc989f33842ec8ce919fd27f643989fc8a8f29d43568546872b0e5465687d7159e346260fcced19321f5c68d8c7f1a31304e3338cf10e1e31fa1b7cced06dd2a866e58aa09747372c63040959b9602523e2cba30f892f165d18db48bef17dc3e24b598bee36d2233cd0108cd106e20d8cd694c7106c66c400b8836002a1d8c3b119ad28661d88cd88ce3298c338466794c63352232c4650ccd1a562328694872b0e54333470797b21c1a2efc3910bbd1f8630188d31ac116de2db87e094172d5c714485583fa21524efc0c5083125ae23b89de8ec30ca43b0445f8b6e117a3ffc713101e1ffc3fd4931866a3892490c8af14211e36051878c90f3282c53e411b890a05ec08d46758d4e19d2402c54f1bf91ff61c88d688f83313c53e43bf94560efa3d5ca2f16b11e2e21989308d2f2014539458f92e6163a063c2bf018d09062d3824089f307dc27c45358a6a29d2190c1e1194d014619080508c97286453e46238ba237222edcdf914f905660ac87c08b8b171453a457383e615ca2becc1f14f9151e5e28a7488d71aa43d543b588a234821d0c5b313190d4e6c98152847327c45b04211935e01943fe8352841b0a6470b41bf914225cc34e415382a631fc1d983b10472054c63f83b3076208342be854702a606fc53b803d152906fe0a9820d076a15f4685878b14ee0a6463f83b3076200f453e8873103227c43958c3f0a7611fc68f84651312261c0df8b2b151a04a434e8cd9042225ac5f98c910742072c35f8623095611aa2a3cccb19ae25bc23281be847339142be87eb18fe0ecc1d88cd908ca06fa107c72b1a0508360a98c7f0766) (q (ReplayFast.packedGroup 6 0x11746994081809a29d406382b3014629cc6ea81b708fe09140268a7308fe10fc53a87fd10e601ec15980a31baa06dc53e8797168610ec17781790102357404583fd019e22cc495408180c602042aa8132810329cc53a804d08fe29f421f8179087614a43cb8b4300f60acc0518dd5036e05d40318733052604cc2a2819306d216fc04085a50632178c20e4245887e0932063c555018d04ce294807b02ea147c4be84b3027212fc57584d50b622f4c54d406385de14a4159817503ce2574259833912fa305458880630b66169409984cb048a064a21fc5270b5610fc1b2447f94fa130c461847f118a1c7c5d58a73009a29d415981b7014637542fc85ed049a1e5c5a1827d04de14a421d82ef0d2e11d42d984df02662bac2d844df8632317c28d8873030e0522261c04d14fa1e5c53a8a73056606dc0518dd50bf217b4126827d04de180c03d817507c6097421e8697083a1414026441d8986107458844c394ea1c0436184c309562f8425f894689870bb46c084c288ff29cc026827d00f629dc4268396849b10842e7813f1ad6152404583fd049909165f08245178e08ba23acbe1142511ae2e4870a836b14a40da425784ae35f2232c39100b2280a22eca7505861f2a1edc4d50f010ed618c82f915a5030e0618c50873329c423a43978966235a1b9c2c308c909ee6b7849684db0c043ca41d9889a0c74601404d809a29f20d9c72b0b1504261918108825b14ec0ec8398821300f429d82e519510136026872b1801013602687231142331a026c873009a25f45e6406b91462462026c04d173e01aa05ec173154a025e451896080d72a34539404d90e609b4390806b021227c423f8a73009a06cc04b404d94e610ec53a82c3014637540db85cf027e152426f89a9012e0c2c26a804d0d2e357405e808b08ba09ec0968dbe84f70e5c19c83db11462042136c06b1b2229da035ca7b115e09ec53d846b14e609ec53d810900d60ed453a804d172e0b0c09f895d04da1a62035ca7514f634dc539810910e6025c026837300d511ae5c384ef172e1c84400846b0fce029c0508833154a0ebc19f895d0c211f9e15985cf027e0dfa035ca75058629cc0db88730b9e04fc12f806b019e23c442d899b12b91e26439894486e71e5c35786b115e5025e53a82c3036e108405185cf012e2c7c18c8e2b13520c0c1b945f188fa1f9a2bbc72b1a85157e71686c884f729cc53b8299007a21220c1cd9d1b5e060a136ca2f0e4229d415d87cb036e114465f879710e622bc69b89710be617c418c8303135227ec64288871312261c4a7855f10f101ae5398a75057606dc3cb8a2f115e25c42bb826d04f623fc69b81ab034a17cc4d48961063212ac552869b00d61b422bbc873115e25143cb8a2f12e234dc2f989310e4217344b58989130e2cac1f1825f0f1224e44a7857692d71c843cb8a2f115e25c469b85f314e629d415d81b7190a26a45eb8318926329cc53b8af9053200f429d8125032a104c4c741098cb204223c1c2f909d21362084c93110e6231446181090cae0eba2afc72110e62cac2af85cd0f12275c3c1424399ee090c67a46938046008461c4205840a081c349422b84560954349494d8032006c61c49319262196c1da4931958a196c53986dd11ff29d44398797145e36b4297898716560aec495874c917b364c30746138c262e3a452c6790f6121c601e843b05de235c5778c6a90db0b8c18a48598d5e17021dac3b514e9205e69f84e290131f946f5478799322c7227ecce109f91d4e18e837d04e91d36067895112ed1d1e0a086fc8dd71c6c3758cfe8e3733c462746b999fa2e8a34fc5a5098519363908d708c1f366c307407d9b26310403e84e31b3513f667884fc8c7f33c469f461191460c5409e81210ed5183e5e2807c8b9b27844e989c88b970c9c216883c8b4312cc28f409794ea025c07885a08b3b10f4217893280eb01d45b345038ba2184431f40619142140c29e864e8097012c03080e68adf29dc18a88cb1439154e40f8ad88a430c2c53340bb824602ea283cce10bb22fba27ecce909c7176461a44c194ea114465e44a38dce37dc6ff448597f230f21fac4d507220fd2237c54f122511664f48858883b21fc067841d1255114e43f843d082e24b2223cd9b16b1015632d805482bf057c5a844298e262c121f0cd9d08dd0dd6259896a869b12cc30e434988761eaa19cc3971865044e0898d72866721b453e433185162b2c14340c78b9a031a17bcca118890a6e18c849704e909ae275826a84ef086468d8c7e84eb10cc653426b826e1362128c3010b9e116c61b41c9862a228c090869e825f0724097420994e60a8401e853b0c6d07166488c1e825f172c26040c38f0e339a03eccaf1542319c6d7405180a20c52008c011003a006c00c80c314f61de403e8a7304a2185c356843d07c501ce53a80a300a500465398007002229f40618a7b0ef235e418f852904fa09dc1378acb039e38c45e880730c1a0c6462d84e311a2020c3f8879f10d605040978bad0cb60f843608653062a00042bd40c3802209f413b80c3009e07140618a750146004413e8acb090a12fc18f852914e6073c65941c5838a2d2a061c0c3002209f4565820904d6004453e826f04fa030c1048a7314621e5c3568ac684d7167453b42099aaa29ca061ca7306721b040128b088023) (ReplayFast.packedGroup 6 0x1ee609b89068f47239c47488868f43187c18a4795944a29f23c5ca7d117e25e44d6448d8a6212345bc42f793e219644ab884f108621fc4ee401980320bda3c2ca990261124e53e8a2f0f22124a3becb3b0ef91e0666783188ee30ca4430476f90de20aa21fc9d5087d08be15a804f045d1dae3ba87ba8eaf37ac56d8d168e0b1dbc3b9870488df22dc67d422f88a2028c15a861f15d1045e08b827681ff0c7c51940c5826e031407f822e82cb007c00d813508dd04ee247813b03b60592391c60d0e451d1e6fb83ff122d1c2e53e870b0e9d1c8e05185cf1b851c2e59f874885ab32bc307869304560b5427e46118d2a086450c81930d7e343c3078caf0c222b6a380c19319d11bf627e89988df739b427687dd06c51bc61ff8b368dc729dc14a8129006a2e5c2e483d500fe0c52021c6df154a29bc02146e19bd6091468b46d582820dfa216c4a1085a109a368c12103b61daa043ca7b05de021a362c6f50dc11b0e53a809916a627e235ac5cf11051a5e011877517d513d62948520848b332c63e8245186a1762046ca7b072216bc04684f506311a466ff894d19bd09b613680130b7d09b62268b9704d91a365d08dd286ef14a418f82eb06ee0d420fac1f50f4215e2043c42d010d19d60c38c5e8c772084407863a8ce3288c51d42f7856a074c00f802116d62b0c17b466783ba256c45187b88c9316bc43345c994ee14ec2e445e9847a17a2308c69304560b52284c5091355090e68788bd186a090a302ccff0bb1060e0c18dea8bfb2e5c18a45f193e21c5c3b845e3814624242e5c7c30f7a15c22e4c1db03ba2e5c55d83148b8b27dc37842d7889e0b5a2cbc9730b2d170639f89c88abb29d415a855c8b7f2e5c50543639cbe13b41b144739cfe11ca2d8c3910c06172a2d5c58307b915d64f8897310e627542ba45a589c6205c51482448b2f275438b89cc8b1b321c53a458b9856147a1cfcb7316e2264c3f487ee810f29ec1cf80868aff1bec4fb8659104a15c213bc69504ed15ae53e88c30f09124e53e8a4f09250dae53187ea817b38bc27c4097812e0c52026c04d017a056c1b5449391521d22239c46908e50ff663a8a6e878b29ec04583fd07890bb61768a40817b29dc05e88a108ee21cc4f88b2288bb023c4ca443f87f6193a05ec0bd009a0acc3cc437d86fa31321dcc9730c090d8e7308e7f06c61174249843f077115563018b228aa729d42288cbe834b256c18a83d50da100265238008817b29f436e8173159222bc29780bd12fa261c2e784210aa62d940d28a75036e2a944ae809f0c1a370a2a9c17315922e5c2a98aa4834b17cc5648b65034902f636e8a7d115e28bc0ba8a770a4a1c0c51a857d03c22c8c2e889fb13d62b2436a813f014202f22a9c0a11732173c09f895d1725152e4b983c1172218122a4ca7d117625f452540ff81fe15aa2a2c43f077113de412893e879b1a9c1e6435d89ee0d72293ca5916ee2c1a280c8f51171105620a893c879f0f3c18d42d985b2171213dce870d190926124827a89f71aac41444f995560eba273c6a70b81137e2ee864889ab0c0c4ee41ab9272202c3ab41a594ea0bfc48c81a509d62c620d2c1a50356135a265c53b0bf9118e23189da8987228453544af80720df41a344a59bfe081466f4117872a295408b44999b2617da243ce13090d11a623487de8913381470c447f9c061f4a23ace031c31002e005848888d73abc348445d9d5e15fa21fceaf0b2d0c1e49583071259107604886c483bf077c4d342278036089a1cbc00f1a0d0e260068d2c86df126453943498a0229f216bc54b08d509f62a98a7484df07dc42a42578bda2da2098c477026109362f6843e848b064c33841e78f3a19d20dac1f309f1064e10c866683030e7c4e5413988ee153c0da41338da20c5208bc36f1959031e2cf87ce810300fc507406387121ada026c04d08ee018a03cc2ef11bd01be4448b331119018e0378a7b00c61de42ed406f94e6018c026817500f601bc2e7807900c62dd453e879700de29cc0998a7680f32cbc2a784a5095e147c08b84b280df018c0268a7300f60acc137827d0bf217b42e7806f14fa1e5c5398b430db901be6d88b2f0a9e01e425284af020201bc1c5881d062a1ab4624890f0e26350203cc29f0da901be2f884af0f45018e159804d01021ab453a8a730146031c0db8dd502f201e40408a730d5a29d402681790a520acc0518dd5036e01bc53b86b10d5e29f43cb84c7168629ec03d843b05de04e421f819317562bf42c684750dc622b40318180832701340408a7314fa1e5c5a18a7b027210fc177843b00f61ab453a81790a520acc0518dd5036e031c0ba8d5f04ba1ad41a48be101160c6403184f709f6095a03ccdb10842173c09f895d1ad62cbc2a48dc301e2139c03c89410d3504e653e879701022d0c53d82ef14e610ec03d86af0d62131c02685290d5a0acc0db806f14ee29d4137827d0d2e04e45d58afd08ea1b8c0c088ac82730bbc263852904ba15e416b862502721bf20c0cbc70e8d04e609c84b281030134008808112a221cc0c08b310cb20c0c4de8886830329f43cb818114fa1e5c040895114e60bbc5a1878b1481060653d8b428267013441c81e9168629ec41c81e7072d020653e82b30f2e0134539808114f60604439813314fa1e5c0408a7b168504ce0dc8b2f1aba))))) (q (q (q (ReplayFast.packedGroup 6 0x29d415a810f17ba000c14c8a750a92159c21e8dd106160c042e780a306e21382133ca7d061e29ec05e8a75056a099c0018299117614bc23781d3152e0a2a05ec30f14f629f45558321130e02f2190ca7d061e000c14c803d04ce29ec08788bb0e0633543ad89af06421c5c1e0432192c61cbc1e04267821e000c29d803d053229f41878a7b117628bc2a4885704ce11dc18f88bb19aa173c5ad863684cf29d45ee8a51066607844c6410f8a9213b4001803d053229f41878a7b092633843738a2f1bc239b445d8d0b06a6387c0268c911b4e099c439856707be29d413b843d17fa26bc6c98a05056a0dac6e88093101e343c5f6824309322664063810f087a29ec4a488730a7600f414c84a3104618dc3be889f0c51043e1908e5f029a09ec5c18b3719be173c0518693187204940878db6800729f41a9804d192231f41d98a770e1e31741878a7b09260dac70d8ce119a21bac68584fd0f8a1c5c45d852f0dce37842a484ed00060db42a484ed0006001a1b6c54b1cbe0f0453a8c0f17ba28141b688a11b26387c40983e117fa10e21b6c46f0d410cce23b854d16b6205c590841306ed000e53e8353009a324463e83b314ee1c3c62e830f14f6124c1b58e1b19c233443758d0b09fa1f143738de10a9239b470f8da704ce22f42ba8a75018e2ff472f8d93029a1a1c4cc8003166e2e0c651827a861f0c3c438854905de0c3c21d8a7d14ee1c5c199854b074229f41878549066629dc177843b0f361e741b6871707810db65ee8b8f0e2e27c46ba8d570a7a0db4257830b060213721d0c717117627c44398d750782355c29e8bdd06da12bc40b83a10a7d0f064f888730cd213e44e24333861e1524003430f858a0c3a190c3c112e61e6c3ce8a9706410c3e187804d14fa099c53a887313e210ec53b87170aea35d46ab853d052e16bc5ca8dd109090c3e266804d14fa0ccc1338a75061e0b8c6f74333809a29f42a482670bf20c3c565850b08ee093453a82b505c601ec2b58759062a0a4c34b430f8a5201e2133c56710e627c455580091a52139c32c866916c2214c1d7830919922f642cd83330eaa0c4418786b3127a150c2314261935e238c1338261095116663d5808b162115ae0518dd4899b01ec1718a98866722ec1ef856b066625ec2ee434f971a1a7c615426f92a2196468e8a7f10a217742cc42178cd2254432c826f099a347410b838f0bba1fa401f834e8eb3257468441c98cca0722108c759063e08443ad46f98b2a158c6af40138a620bbc2ff843b053200f437c832d064a02140098c0718350216196843b0df212cc04280d701e60ce460e4711856a128a369c477037a0bbc2988085077630a425946459c5e0c5a2e2c8250f8615c22ccc4cd0b8a09e2137c95104de347438844df81421912137c9510cb216544fb865f18aa09bc44384df0b311a5e485813d0ad1139e34b887309cd082e32c89f1104a082c45387d50d060b0436940b3850202cc11644e399c21fac27146919bee378453d891708ea1a44672468794ea303c5028686906712cc37f482b82562fea414c5cf102d02c61858477122602c426e46078602331c1b888a109c112966f0860f1332378453d891708ea12943034023852e074c26480230955205e5ad8d84902713b4736860f018e053413d8b83166e337c2e78b5b18711c0613b8c9114a61c02407cc0f038a32446d487018e0228a4668480b94ea254469e420194ee0a64100890f1a9507d612a8217040e20940fa4809904a27621e9c71713d60f4a2c3c8130b0d0ffe6fb83ff19b9000e66f80030a891fae0e28c9114ee31f43878d1919a1128e196832512ba2982244cb37094612223f4c669062e1c4464a47e794fa22bc6bb47e58c061ff23efc5dd13551f4e15a80a304591f4630488cb097d1c9654c85b48693026c5dc425986921c5c4f58ba683df29f40f7879d1b4508ae4f5871714fa165451689d515ba1c943ce8c7a8187337c349822b04b2030a2dcca450b711f3e53e8bd91b450e7e6f081831bfe0e7a3e6c873129e097a005c41b00151e1e531800a88ff11fc53141e3824e007c00d830b03c51c9e31f84e28dfb1b7c2fe42598d26253412c467f9bee0ffc12486ed0f990e7e6f0839e85f70bbc29d8c791075013e15a804e8493369c3e78d93133108d61248234816b116c05182b510f61bf42ca8bd9171e19fc629834115ea0bec4ae831517be02bc05a84ba8dfb25f453e46bf92fa331a237c46f14f915161f0880888d31bf466f40958d7e2fdc04a427b98ae11a413d446b92fa29f21cfc727042e0e7a0c1cda7030509ee235827b0a891c9e6f08a7b16e635441cfcda7073d0f4e32f8b0f07a5000e349822b00051bbe15c881f12011a5e3938d4d0739185e6c98616872f364c404422780860c620fac7d506361bbc3e841e59996089a0f1c01b003e1a5a0efc1e503c6077a069c01f01a501fe1d481dd00fd07c653e81f103e9005e00b8163072d11fe0e28ced0f0d09ee73f827a88d73a1c2354095812a11fa2cfc59f08fd1f366a987cc8f9f02543e646bf812a1f3a0c9c1930d7d1f2e67886be8c631f945d146178fca37b22d2c63114e5089e3e585a48047008c113437786ee185a338c8191a9d17a609b85e889ef19c453e438989ee29d2007c00f071100264ac80088357275c0d547cb822e304a1facd2b07e9) (q (ReplayFast.packedGroup 6 0x29f408d88af1a6e00f40548085023613bc001411b80c602a44388a7a81530134001872b00c600f414c8a7d13e221cc2a380a9187e2cf46ab898713122cac5f989af0421043e17582f9031902a653e810f115e000c3cb847700c628bc439804d0e5627c42a382990bb61b2465c843d0151043e53d82c500c503164d786fe815300f44d7821080c729f453b800300c620042bb86b10d5e1e5c57986dc80c729f40018a77173e29d415a806317ba2a44054852f170e2e2c69b85cf130e2d6c062830108b6028c2b583eb1642302c40b831901ea15641b38b13080e14ca062cb2b11e6097c47c8612815329f4001879714ee2e7c53a806317ba2a442ed80a914f610ec17783a104a102a653a8a91015229ec42b85cf066502a62a6831f08ee14a4177837d1051018e0268a7d000629dc5cf8c0f19c229d415a8c9118fa34641d9870f18ba298c3e5871b140a1c4c3cb83531c3e369c24c89f110e615d472f80a91bee173c14f80c500060a7c53e8a7710e62e7c53a82b500c629ec457852f170e261c595825f019e2d1c6058d5d0162142c2888cb4818b30fc4e485cd1aae261c4c48d930a7a275c5958c4111b61b7412f863b17fa033c2db8d5d133209240a680b31706245c45e86b91bc2031461c406394fa14a40018b9f14ea0ad403c8062815329f453b887300062e7c53a82b511762c3442c8cc51a7214a453d807900c70a7c03d82e30f41008e4d98989130e1c5c412878f0046283c329873d0ec5014e36783ce80471e3c38340138cd2254466384fb075d000e53e806314ea000c00982990046014c4be89eb10e229ec3f3870303c2271415a80a880a7018c001801300a6228429d803d010902a6397828a810b29d422d8b21056a028c6058bdd0b9e2d6c40b84ab06ce02a2029ccc70047004c001806314ea29f4003897d10e229ec103401394fa29dc00986dd004625f44f587031645008e0318a750006004c22d8b21056a028c5ee85cf0616181a009c06314ea000c22d8a7d063e14a436e88af000e25f450887e7039e15f40f085d116422f743c04003809a32440318c0f14ea28140018a7d1a160d4c70f887300460a64042802300c629d453e8013040e25f4011803d00a62a52042c635198e228436e88af128a2ff46d480851b26378431a8e5f0d7e369c648847f038a37dc08d88af145e18d472f8cc70d7e21cc4f88da70e1e1c5c3e589c91a1e1d043a1873f0932043c3c88879104e31a43b183dd0cae1ecc45283ae823731fc0c98d0f09323104308859f029a02cc5c1891708ea382c7068993081237fc48a8aed185e1d5a087cc411bc237dc648810f09fa0b5410289990b3e1a4408d4085837a301c1dd812c80a729f40268063002629d401188af040e06ac042847712e6270c439894502d214ec01e829913e2014c3c8887918d229242c187bb0cb6195c36083af0cf228e45eb82170a360c945db4217842210f461382f10d6e01a427a42119ba20854265405388ee14ec01e829910e629d415a80a30e2208342e7850b13be18dc2098d5d00a602c460542078a4a0784528408594fa05a414c82070a361b4c6cf8c88802729ec011803d00c629d414c801318ea05a43948085040f10ec01e8ae6802729f42ba8a7b087600f4573801314f5008e6d3804d1922018c607847f038a29d450280031bee29f468583531c3e29dc63e870f0aea34643e58e5f1a1e1264011806314ea328a011c6bf1b26310436e8bfd15b626640118de1117a02540a680b31706052625282070d21008e5028bfd15b610ec33f814d01662e0c3a386b90d26008a05ecc5706c5018e53e8063017a1b72087cdf706d6343c6208caf0b3e043c08dc14d170602ca087cdf7122e11d44c984091bfe2bb423440bd915e14bc663898716c902ce73684ed04f5018e0318a7d009a0c7c29480b3115e215c3bf81cf19aa24e449b80bd053200f40b488e105e2065408d800710ae043c56e87450e5902f642b88af0efe24dc49c8a7702361c5c4578a2f0e96001c4f585b909ee160c4d285e0816714a40318a7b0876084453d82ef087614a40318a7d017a02cc43d89c117b214a403c843b063e29f403d800716022ffc11586f904ba1662059c04d0e2e018c53d8483049a0bbc21d8529063e29f403d8007153209644be859502920aac03c8acd16020de45a5895d0e5a12fc2b183770afa022c208809b0ba2383c11980b3048e17e4521421194ee2fec14c803d02d20494108411b92fa001a087c71710ae22bc2978a2f0e961f3c30580071342268c2dc84f7176102f6566872c80c7000c53e8db31a5227c443989510cd22d8405e8d29060629f4439866912a2306429486dd145e22bc29787df09f600044c38d1d15e61d2c0f085d108ee38ac087852900f201ec0318a0b14ed043e0878299007a05a41fb851b0c6d043e53e804d10e622bc51786690a5e1f7c4a884fb15e6078469482db0cb227c453b8717052e328c3d483310c860ae41608c10817b273c35f8cc7130e26243ef85dd07ce24bc42e831106121052031c529009a29f403c807b0c120bbc6948303183221cc26682e30b9e018c4ae831505520d5408d813d0502085c28584d680c714a40268a7d00f201ec3048575049a0bbc43989f116c234a41818c1905c6173c4ae831506aa046c09e821709ae143c031834e800729f413388a1017a) (ReplayFast.packedGroup 6 0x24c3a480570efa211c43f82f112960d1c1c780631391010602680a514fa1e5c51788a90eaa14bc3548040814b0b1453d4063824a17d202bc4b511da099202ac65913e221cc05a8c10808b255c32c89f10f361e7430c8c47191e229c54982df054e0a4434282c10db21a8a011c04d14ee008c38b8003008a27ac1e98cf30cbe0ae432d84c0808b000c53b804510e61c5c4f88b97139214f4011876d173610cc1ac805900ae0a9402a405794ee011400188730e2e27c44e4853d00b2008c21983590dd200fc14b863680ab388c0de8636808b01140038a7700461db438b812d13e22e6c0c683d1137235940e98280808b013453b80230eda1c5c0018a7b0ffa29d44f88b9b17e23512011c003008a018c53d802308d629dc4f5871708660c746b08d650e06074c4e288d31751008e02b804514ee000c219831d03b2358453d83a507521e1453e88af145e28d43c887490006113402687170f7a1f0c052802312ca29d402a8534814b1c5c6ba406380b22bc202bca77008a1c5c0018433063a07646b08a7b07560e94297805700c601f603e8a7d0b9e11344f8865910e6331c4a88d57130e016c2ee809b126a2ee405280ab015a2c944ae823080fb0c041178a7480c7000c022831d086635841d483a50f09015e0018045063a10cc6b083ab03b229ec53e852f145e29dc38b806300fa29dc38b80450b9e000c0ec8a7d00c60c742198d611aea29ec1d5852f114226dc5ad805680fb07bc3504063808a000c18e84331ac20ea41d2878480b72d6c18e8753102e0a6c4fd8d13039d015e001831d08661c5c4f889491aea271429e8987039e0a6c1ab8bdd0cb219142ee872d0c8e240c1a5404594ee015c439804500b627c438b887314fa25f44e2405b809a15fc53a800314fa25f43c885b10a4a29ea022c1d300ae29f435f805700b60114001846b00c6033c4a88a750162064c57d4063808a015c001846b13e2018c0e28057008a11ac03e8057009a000c4f8806314ee1c5c4d18c8d19d60ae46a241c594ea02c45e781938ba201f2058c3ab11a62e1c64e407d94fa22bc2be406394fe221c53a865b08a214d2022c05714f629dc53e804514fa376c53b404580061ff453a8951009a165453f830300c60114137406380f60e4428e851910be2a6202dc0570006348c53a84510146242422c405780ae29dc53e806300fa016c53a8cb480b701344f8840d104a016a03ec06314ee015c53e8791000601340c9850f06760cf44ae807d14f628bc0e280b0832729f43c8804d13e2000c0c98a7b145e071453a8451115e178c3a441c594fa27c432c85c5115e1d22031c05714ee018c05e8cb514e902f60268a7d038a05fa031c00300b2018a058ca7518121574057c0f1016101f6287851710fe1ff423285df14ea033c26a881080c721cc02b8cb514ee015c0c980631bee013453b8c7d0766346c648836b0f0e1c3c6068d190e36120424c8ce10fd629d46f08a7b0b9e29f473689f11b4e364c2ba80af1b6634a472f8d0b18420c0c5fe847709da138c03e8e2b087212942cf877b151632ac0c1847110061fbc3ee8c6d090e02f2031ca7d14f628bc02689f10e2e000c454894900c62f9422880a30e92242447a888680c729f4454852f13e229d432c8c8f0ada23d42ee806318d1064e2e7804d13e21c5c001842f07221ff4232844314ea113c69480af060616d423b824d05262ae4164890b150e0da470081df045201120c6c2a510020a12040c0030866271402c83cd13120204442405794ee063453a805714fa000c2288791009a27c43fe80a314f624242e58c68831b013453b89f1031a29f402b840d104a016e38b8c830cb227c44398cc7182227244c3805a80af29f453b804d031a000c02b817f14ee06340e2417f93e21c5c4398cc71b6634a45b089c9130e26241f285e104d2016e39e819280af29d42ae80a308a20ad429a861f0052015c02d817e838b01344f887170cb2150c53e800912ae173c001843300b221cc45d8d2916c215b44e289c91aae0c0c4c489d71c5617741c78935110a0c3401f87950f3a283a08dc11b14f906f6019895c8327079c507418d94ee04b62e7800311a6144428e851902fa01344f887170866022c221842714ea02bc2278d2906061b3455c85bb09ae25744a08141050e0ae4646411b8f2e2b1c3548b86820713ac20c40cb949e1e4434781f4816b29d432c880b123e2492045c433064e022a057c71314ea151c356887510de1e4a054c3350fc1022e30188d31079018e0f08a7513e201142c6400394fa000c031808b015239244908a7710e229ea054c00314fa018c0548a7b0f2e1f9a054c08b015e000c53e806312fa02a45e6887f199a2d5404589eb173e163c1778a75169a02d42a440af90e229da054c08b0022000a045c06314fa000c3958c010236000c0318a7d0f2e1f9c031800314fa29ec096804d00061cac53e806312fa166c4eb89eb10e6193453d82ef10d230044e380a90a8e1e5c267808b15fa158c46d87ff0cae20842f38a8910ca0c24445408b94f601e403d8609087625f42ea825d0fb212ec04580af1622032c28d851d064a040a057c43b0a522b9c03c83250966257405787d2825b1cac6008a7700f600f421d8c7509662b9a08dc06314fa000c7248a77007a2a52054c063000629f42ca882b0961018e031853b0006))) (q (ReplayFast.packedGroup 6 0x173c02788a11c560152031ca7517ba0cdc15a81090a7622140e7802312ba282c1bd8137013a11546f38236809f173c001804d089a0c04004803d08660c74442837b0a76003c53e86dd145e0a6404988710efa17ec2f78d250e960784477826d02ce285c145835f055209ac20283490045013600486dd14fa013c04f8003001e29f402689f1053200f430188250cb21034031807d116e22d430c839d00ee355c6418c75007501f6026800f0006180c4f8840d00c614ec53e8791053210cc01e8093145e28d43a488a1130e01f432c882513e21c5c2b88c830f661cec39b87b080fb01f4397839d15c20d041fe8636813f22bc53a8a7d145e28d435e800311420a64219803d10fa084204dc9c900ee1cfc58d876480fb31d4412803d0532320c01dc53b02521b8c34e81cb0075018e53e87910d7a25cc0da88b7073a018a027c04f0012000c084829919362f42031c46f0d41015e29d8003021200f414c843307fa2d5c36b8194809f27c4004803d0dba000c21980630dba002402b804e80c729d404d8c0908a2027c051890909560bac6358873070a252a02bc04d0cb2003c0018a7d0a760a64219803d012628bc30188a900c614bc08d80570e9223d44778c8f10fe1df202bc9f10e2e07843ce80a50c320cfc4e480770b7e1cfc15c84df034e0a2a004c003001e29f40268a7700fa1b7400480570f2231a42e88a3f14921d4c180831d0e2e28bc2198603084622bc2928c431402228418589f109c2262c2c387170be221cc6ba836108f2173429e8351096e0bc417785c280fb000c0048b9700ae29dc38b86dd001e29f430188af0a5e01f202bca770dba002402b809b800629d4228804d14fa27c404d87910bc631a204dc00314ea114415a8d5d014630242e78433013e187c24884ab06522a0417c817680af29dc36e809b00ad02963cd879d075e1a8204fc0a3056a173c09b837e8137013432c800f0006180c53e89f10e2e28bc3c88825081a17142b887630e921ed445b861913921ce439a87b10cf6254445340818686317a02bca7700121b74027c5cf009a003c001860314fa27c438b817f0846107c6948cc710e60d641818987047230146128641014e0202004c6dd000610cc2498009063a173c5cb805714ea30245ee804f056a028c4ae861f199e0c5424b8b99017e221202bca770012003c0018a7d0dba22a429784930b9e1c5c219860313e221cc2aa8d57130e016c2ee86450136325401f8260801329dc00780030e2e180c05286dd009a29dc0078003092629f44f887170cb2150c004860300ae0b4416981ab1a5221cc2b688f511d623dc04f40a594ea302422880a31212028c22885cf13e2108c212894910e635d44fe8d570a7a0c0c7158d2f1b71027e11c85cd04b6226c04040778e2e17043b1406390e2000c0078a7d05de1c5c14c84330c0627c432c853b0b2e21cc6ab894b0c02033202bc003001e180c05e405580ee008e219803d063a31ba007c00f000629f402a887f15e229ec4578a2f00460a64219803d0126247430a82f10a761f6a02ac023007a000c2198a7d001e0a6402a872b00ae2eac17d8a7b170e2e2c6bc88a10ba203fc4d7805a80ab000c0118bbd0ab6058c1ea805480af003c001831d0866358202ac003001e0c742198d60808b34a418180e0808310cc193883c801f003c395804113e2008c14c8003086600f4439804514f601545d280b11aae26bc1084055808a003c3958054808b000c011800f10e627c4395853b007a10cc14c8057167a20744d7849f0212018c3b880f31835003e0118003021214ec00787170e5e0802007c023015a0a64001804502ce003c14280dd1525011602080030866008c01e8045014a02b40848a7d009a27c4058809f00460a64338851302ce256a04fc8731aae14ec14c80930f22352c53d8a7d18d217444578451145e27c40b18b5707aa0d0404f8af307de237432b8be900de246c4f38777122a09fa058c0230532000c219803d14f62e9423b89af042102b60118299014a015438b872f17a1015653e8041009a29d4412800314f628bc53a8a7b115e254402a40a594fa008c02b8cc70c6a228467c4063804600f44398041009a27c414c8a750cb225444ee888b05be018c38b872f17a1018e53a8659104a27c445382910416207202bc023007a000c219832715cd011653e8023007a000c2198041053227cc53d81090a761dc4177821314ea1eb406582f70db22072020c1d300460a64001804100c6011402688fd13e233ac0a08057008a01344f888fd10e6151a031ca750e6611440b1816707aa173c57d4057856a1a62022c003009a23f453e80230532312c14382b9008a01340118a7d11fa312c4f8804110e6083414c828714ea0ae46468659059e254403d89dd16be2ca416f800100ad011653d8a2f0089015e4e2898907c9011653d8a7512a238cc02a40418006008c14c804114ea299429d8045007a000c2198a7d13e20a641a08181013a29ec51788a91c4234e42e88bcb10ee195c06087a3108e0bc40664045821234d2020c04d000623f44f8865900461bbc3af8141053210cc0228d3b00821ccc15a80db01be058c0b3822d0ba2388453d836f08590116011820d189601340018023053229f447e89f10cb21bbc16780450a7600f42198c8312ae015c534836f11ad015e53d8a2f1152) (q (ReplayFast.packedGroup 6 0x27c438b8b7f0282288401b88d3008900de53982b905761c5c4f88b7f0282288407186d1008a1b041ea402f94ea00dc23b802f14e60a8c01b402f80ee17445278a4d14e629d401b860310e6005c53b829700ba01a42f889f10e2e00bc2a6854109fe143c288851313b2010453a845106ae026457b80eb00aa0c6c156865b06061344538888d0da20fc444c83d508662a02020c04114e60a5c21984948083005c53b857506320c2c218402f802e29dc2e88a4d149e00dc02e80690e2e27c42f88a7314ea21cc228807114e600dc3018a75005e0102038c09306ae2bdc07582b9055a196c4ec87bb0ae201c418d8775028222642b4858108560e644af40938ba2293418c82f909d2138203bc2bf05ad00be53a803711a60e9401783d512b6327c09e406994ea114453982970a9e0aec2a980ff15fe06dc07681db18e60ed202eca4d02ca005c53b857514e6049c275805d0ba22cb45278a7314ea00dc05e8a7b115e005c53b871713e2292451f89371272160c25e808b0f761b1c32b80db075d01762e88a4f14ea00dc05e8a7b115e007c00d8603052e14a4219832709ea12f4045851f05e216cc2d38a5b1bae034201bca4d14e629d414b85d108ee00dc0b285f3057612ac05f81b8806f29cc01b8a7500ba1f0c651801714ee1c5c4578789149228fc65c8819127216aa02ec01714ee00dc38b89f1115e1e244398a49147e274448885870f8500de36e8a72802f27c4034809300ba005c0008df114f622bc01b8b65013e103201bc069149a29cc04980171be229ec45781290a5611dc527805d10e605a414b8b2d0ba229d401b8a7302520a5c45880d7028e01da01bc513006e29d417f852b08ee05a404480f101321f1c07483e907d60ab40a181470806102c29c858a806f0b9429089e5012e00dc4cb850f028a065c0a081d107b9025e2958df114f622bc290831317ce2adc3638203012d027e192848c812f32e4141401780d229345398477002e017404f85d1012e17cc0608a751a4e0aec25581dd0715025e034852b08ee005c02e816914e6025c28780d514e6027c02e80170126025c28780ba81ab29d401e85a11832218a060c1690dba0dd42778d96817704a4295847702d200f42d0869d0956035204bc069012614ac23b8a7310e6005c04f8169012e3064104409794ea02ec0ee808312aa2eac53a8129052e00f45e88a390d3a1c5c3ba809709561eec04187c7196102ee094852b02d20a5c18a856f0062025c0cb4069949a005c02e85d1017629cc0948169052e0cf419d850f01820f54125806914ea206c06b872b13e214ac5398b7f19060504489803703a2065a05dc09f0175035e295847714e6057c2f98d6a817714ac5398297007a10cc31b4093974a0b1453d401794e6123c0ed813b002e04740a089f1007a05a414b852b152a065c38b877501261d9a04bc3151692057432d89f10e2e1daa034c95b026501765268a7300d229ec2e8809f0a16145401e805d01760a5c66940698ba2293404f851b0a16141428a8a73007a017405d887302d20a5c51c8069087a0312034c7790c061dfc5eb8a7480bb180c43985150a0a142c28d8169149a29cc14b85d100ba29cc01e85050a36023c21d80d715c5017653d877917a204a451c815f00ca017403481d10d82208c4f887170efe24cc07680cf05722ecc3b381410da2025a06bc29700ce035a05dc31905f20c2c270409f82d2293453982970036007c295809f0a16244c01e80ba813f0464526809f02ca1c5c4f8852b0bfe29cc00f801b1b4a16b42d3847702d20a5c2e8803d14720b9428980bb0eea071c08886d10f76320c615850f0cb629d407b8b4908922eca04fc09f14f62e9204fc01f0036027c2ba811994e60a5c0b48728821b0e2c0db83da81ff336c53940ef83a6250a070c1db17e9037e5eb8a7480f314a417180790391037667f85d881b729cc3018a75064e10cc352829701b61abc12585910d8200cc06e875a81b729345398a750c0601041d488a1064e27c421986a5052e144c2288a0d165a19cc06685710cb6194436080eb07aa256c125811908520c6c24a86ca819b29cc21982970ba205043df841d150a377c068895b023212ac22580ee8197254432c88750e2a24d44608543096d030619e833b12b620c41ea8083167102fe044869a817b0e44217808f0c060a5c3328451118e20c4247817b03b604644ca8a06816b185c1ff408d94f6117404640b1811203c406840ad97aa13d2052ca77054200f4298871915c220cc0c7409f8b5e3692038c75f02822884038409385722064198407d852e020c3ae407794ea022436180f10f8d01c64468d890ebd01b6086822280c71d1c00740579ab629d2007c9991bee0522004c93b08660f8a001c003001e29f400486030d7d015653a8af701320ab4686404f99c61bb466f404d8bba0e22004c00314fa10cc36e8a2f00120a6401e8093009a0c74457804f13e61e44180844d12e221c429d877d00aa000c004804d14fa10cc36e88af009e1af401e8753145e28d445082150995015620783eb00e201b406b404f809e01340048299000610cc01e800f00ae07a44d7803d08660c74442853b053217ec2f7802300aa04942de8d050315015624b813715c209cc11a404f8006013418e8009007a10cc00785fb0bde018c36e8003009a002414c811b0602) (ReplayFast.packedGroup 6 0x196440f890d009101b62ee806880d700f44318b5680d327c42c6405d886a0d92029c63f01b9014603681270979013653e800f18b1011653e879f001e22bc385404198aa09ba01dc0c9044900c614b8a7716ae2f4200bc5b3145e087a009c8a112e613a421889f1021e14f46fd400f949a17440078013002e22842f94017802e331a009ca73006221cc00b8013007600c4439800f149a29cc52785d1008219a44a886dd115e1dfc27d88d5075e1f5a009ca75002622bc36e404194e6000c33282bb011e0a5c2d786df00a6044c56f8d9900b900ee53d8031115e29cc007803b1312261c5b28a75057606dc0e987228077005c663403180621b745394031801e29cc01d8a4d14e610cc0188a77001e005c14b8a49147e2cb42e886df172e011400f8127026a13ac1d38041008a13ac5398003024e003c36f8b2d002e00c453b804d08660a5c5378461010608742d988af146a1d7445083450101010643988af12a201444398003052e0d040ee8083043a16943638989130e0fec02040518dfa2a946ef833f11ca32ec048865b0d120ebc59186c913f6278451384d90606223c5408661113a1a0c367881509e500ee53a803b11ca1bf2026c973106a06d445b843e808b21cc0188a77008a005c59189e100e2003c5268a4f0ba229cc001805100fe01a401c83190be60be40ee804d07521da4053803b052e292451f8b2d115e1b1c10e849b16260fcc20f806a80e329cc02881dd009a003c018803b07521da4053804514ee005c5248a3f165a21fc59189e1115e1094035c1910e42206c35685c705b20f5a034ca73009a10cc14b875c80a301345cb8a73001e1b7c14b8dde809b01145268b9714e6003c36f8433006229dc2e8808f0112020c6f08c3914de1bf40288043067e00cc4728c65063230342f982eb009a1c745478bfd149a29cc0018ccb006231f41d983b1072a25bc6d38a77002e293c6fb8a49147e1af451a8e5f144e364c6548153173a1f2468582bd1a1e3104657891708e221cc0598b2318da27846ff86db0dc1013603086d6808b29345cb8a73001e1b7c21982970ba222842f980450112020c1134045932a377c03f8318806300c44b9804d002e275438b864e806301a40078a73165a01c45268a7300d2003c0228a17006217440358a7302b60a5c71f8a390866068c0ce8783177e0c62038c8d714f622bc03240458ba22934527800f00d201ac539800302521b7c14b8b2d00e2005417f847b0fc624640228a7b09d60c2c044807707aa129c602821b089e094c21583ec80ef22bc032407194e6000c0078b2d12b625a453d8071149a29cc001895b001e1b7c18a8dab0ba201a40ad81a50a7601dc24e87da80ef29cc2f98845147101c6457806480d729cc0ad81bb147101a63248a7b115e29cc00786df165a00f4032841700fa29ba032c53b14e6056c51c812900ca1b1c4c48987037e2d9406f884480cb14ec539800302b628e409482971582211455f8b7680bb0774035895a809b0134007405594f610ec17483c7101a157a029c4ab021901365468a72808b228c2f9400f802e01340078cc68077077404183a912a9003e53981290a7600f40078b97086627c414b8b2d114228344b981bf00761c5c2918a1f15262efc5ab8a390eea01943dd84cb0632195c3b082031c22011201dc973141a228453981290a7600f40078b9713e20a5c5968bd10b9231d4487872f16ae01141ea80830cae25543dd8a75104a00ea026c017198e21cc53986dd149229dc38b80170b9a27c44c38989141a003c51f804d0cb225442ee85430d15013653a84510bc5003e4f8801714e6292451f8873198e283436e8789009a29345398017149e331c31a8873141a000c36e801314ea2f5c6c9815319222ff46d48ccb083609dc4b787891cbe228470f89f1147e00f4162853b025206fc576863f0c0a17dc0078c7f0e2e272439f882707ba1f0a007cde11b2629cc53a8a05181e000c6658df708be183c2cf814d01662e0c0078da70109013653b8717139224442c387c2808b000c4ad8be2806f0c0c18089dc805f160c6414017949a11dc02a8603005e17440228037002e1c5c53b403782622934539829700aa180c01785d108ee01145e08139005e254401b801714ee292451f8c831012323432c8db30ee61bd43df804d09e6261c02989d70b35015602a80170aea29da02ac02f10e619a44a8801714ee29cc0018297165a11dc29486dd183222bc02a84fb075e1b1c5d08637007200cc6e98b6d0cce256c09580010fbe0fec362404582ea05ac28889f1104a2dfc0a08a211c3a135a020c3170bba195201bc02f14e600dc02a803710e600bc00b8a77149228fc022817502d627c432c88250a86230402084b7115e1dfa02ac51d0a360a5c36e832d064a13bc5da4045808a010428a8505005e00dc439866912a229cc14b8b2d0ef22e9427d824f075e02c46e886c70d19011601b8a73005e005c53b82970ba22f0423b852918322f5c0988dd10a3e0c2c694871719822012020c6dd14e500de23b8a73052e00dc0208a4d14e600dc14b8603149e005c53b802f0ba22cb405e8a7b01160a340ee85910e422f0445782a300ee21cc5248a3f0b8e1ab41eb8437126e1a94403813913c2193437280cb019a0eba020c603067a0cec28e8d14806f17445278a4d005e005c53b82b90576)))) (q (q (ReplayFast.packedGroup 6 0x14a40788713056a074c5398297000a1e9c3fb87a50fe20f8c0048c550cd637440678011121212b43af83cb18c6183427b8025133e2232002ca73000603344fb852914ea38c40e98051115e0a5c32588d11abe358c511800507c600243ff84b71ba20c64175862511421c4c32689bb0b3500164578d5f144e288c0e98a73000623446b18a75014603344fb80f10e260ad43f986b10d5e131c2ea8dc10b120f743af877318c6160c32d85e7128a32dc2d18881000a03e4382835a81e329d415a8a73000638c40e98051115e0a5c45582570bf2028c078850d0a5203dc3fb86b10d5e131c3a781b70ad62bac31185030362067c11d838106b903de0bc85290012374430e83190c461bcc175862701060d44304867481e329cc4178a75056a000c71881d3115e0a5c3cf87311ab207c446888a113062cac0db83e30bd624ec6fa405194e603c453a805103c20a5c28e851b0e65014653980f114ea0c9c43f88af128a0a5c6af8a2700a207f40fb81f3130633bc3a788cf056a0f8c6c7874d0ff21fcc32d85930a3622aa028c87f11a2192c45780f114ea29cc14b8325065a2f540288325065a256c001829706aa2614259874f01062bac10e814102561a02028cb2b08a6374402880e7068200fc38f8c95062d01464ad852900060c543048121097a01440b0831881e30c9c43f8de481d71bfc0c540e7852e020c3ae40e38866149a06fca7501b629ca06cc89501a729cc397871717a1033641084d2819329d440f8c70817b31f46488bfd169d02e621e807797aa01da020ca750bae0102049c13717b609c4315837f02fa00cc01680d914b1017e00f801b05ca13d200cc0850631005e00b801903c21ab43d780bd05fe389c469817d0c121972025c76f0af5009617583850d6d005e53a8ca3002e259c2198a5908a2012a00bc43314ea328c00c8a7d0f3e078400b85cf17b5005e53a805f012602ec53b8929124e00640f08ca30d621fb43fa8025000629f42bd80b914f6115c30682a3123e0c64255835716ce02c452c8905053a00fc00b8a7b109620fc4bf8a090b85005e4d8862d0ea2062429e83ad002e35ec1788a6709ca0c9c0d486b68173006465180030c1a1ac453e857b0002078470a85af02e20c6405b80d30629024e02f8a7519461ac400c8a7d0af6009449480930ae60bc401084f48127024c2d9805f14ea328c17c847701722a9c06640938042009400c8a7519460a8c53e86b10af60a3c49389291246024c23b84570616214c17c8ab909ba154432d80c90b4e2b5422880e68193249c00c828f14ea328c358802501260be402f847701722a9c06640b9804a29d465186b1003229f42bd885300420c2c22b847700060a8c0f0892912462ae426e85510cb602e42de8407048102e653a822115aa1114073409394fa131c464405f94ea328c00c8025051e1ac453e882d0af61e943cf800303c2249c494891f0146017c2178391011e037c0498a7d105a28ac42085010f15024e06485b31792024c1d183d9017103261c8842f08a229f43c585d111ea182c05f82f1078a0fd202fca7d14f62c5451588ef0f15009653a805908a2328c012805f04e90096001843314ea1144358801914fa15ec15187af0fca01640518927123e009401084570b9e0c2c17c85e5019220dc58a8407080205541658a66804b29f42bd800114ea078430680e30b66169c07b8a75011203c45b380fd081e357407580fb14b22c542e182c7059600941788a710c12317c0e186b681ef0c642e780be81d315ec53e40e38c1a29d46b180b7063212ac18a80eb004a296206fc42f011e0a5c4ca40bd8c060a5c39240b783aa360a045c603011632d200cc0b714f60bbc05b8a7b0866037c53a8a7d1946036c35886af124e038c06f8a75017a29f4007801881c713d44168e090d9102de06f8a7519461ac435789270aae0a5c15180b70866037c53a80bd14fa328c06d84770ba2308c34d80cd015a03dc07a88d10b4e0bac6158103063102de21980df14ea328c06d86b10d5e11dc493891f011e02245538a7b0aae033405b84f481bf11dc21989270d5a1a9c3558003052e180c6a285b5056e05f40bd80df0d5a0a5c30185b502f605f46a282b703a623ec001847708660c9c04784c90b5212842168a9f034214b42d78b6d0786322424240df94f6155c29482a301be020c18a82e518be13ac06e40df83a62a7c56886f281bb13a4080852681b703cc58b40d79006122a06aca770e1e324463e80d51a161ab453a8c0f17fa281422f40d594ee1c3c63e83b31a36324470d8726819b1ab453a8433184601da065cb7d14f902f653e89270e9e26244c385dd14ea1c2c45087490b660a5c21980b100ef37445d08076817702ec5398603041902ee6c68bbb14ea207c35689f101962eec53a80bb103e1ab44058c7104aa02f2065c87314ea19644a88b61110e0b7c13c40c983da07ac15840c18b9e1ee205fc1e10f3e2f6a05ec81f13e21cac13140bb94e620ba05bc5b3016d029e53e89730099027e53a8c0f140a045a04cc7470d21025e539809915da1c3c53b812914fa025c29d81bf198d02663878a770252000c52b40978e1e29dc0b4829517a1024e5e48155077d02464fa85b8810b10cc18a8a6f00661b5a040c53d086101fe45d8a7c80fb0bb453d40778a52374a038c79f001e1d22024c9f714ea) (q (ReplayFast.packedGroup 6 0x1c042338d310bee111c0158a75014604cc53986dd014200f429d89531876008c06f889700260c62015ca7718fa1c3c095862f1cbe0f843188095029a00940038da700c62e0c62b8473130201e41cf40198266000c53986dd014220d472f829719962b146078ced076229d4502887317fa045c4b7825f019e387c2768e6d0e56364c0a9810f1bee27c400c89f1000629cc14b86dd014220d4439825f019e2b1453a872b021e00f435d8083006614ec539803d14ea0ae405185cf018232f461d8907027a0c54015820880671fec032853b14e600f405185cf121230ec3b1873b0061006653b8c7d0e1e11b402985f700660ae440c8ce106e6173c0608cbd192202f4483865b0c5e111c0a083e10eca28dc31880990eda02542388b83151602cc62b800708e6369c00c8980806727c412f80cf158a29d43e683070ff600cc41a8879009a01c440388a10b6601dc2e6403386e6028c2e78909056a32041bf402594ea29cc087889701be004c0124023854200f435d80830a76073400884b30189006665580b5073d000e43980fb00462e5c43980fb14e604cc395803900c2006453b81e10c1a00cc43980fb14e604cc01c806103c201fc00180610ac2078402140038632358c2d984f102ca000a019c033052e207c37985eb1906022455e87751b6d008e43980fb14e6021c395803900c2006453b80cd03c2252403f8935087a0084175807d061613d404080850046048423e8ab5027a1a7455889fb0ad102163d78a72810311ec17984dd010227ec4e4407d800a01f2019ca75056a01842b0887301f629cc01c81e10c79000e43980fb14e600e418580610ac204fc066800303c2252403f8935087a00cc43980fb14e6006453b811300c20334042847d084102163d7802280670c643068d63024e15942d985a70b5a07043d7803308fa327c0cc863c80670c54537833f00662a041c98a59035e0abc2e94023810a0c545ce833f0725006604380610ac20334020800303c221cc4a4807f126a10f407d8a730176254c01c8109007a14ec431801912a61cac185803d10c614ec09482a114b21c2407a89f1112e04946ab8131067e12f456883191b6e0c5409e85ad025e2ab200cc02302b2055c00c402394ea1cac616881f004617a4641408790e603ec0958a770176083a030c08700fe024c03086c700a20342030c0930e4204d4043887301f629cc14b808d191200e405880a700c202ac33680b6811b021c43980fb14e60a5c4a4807f011a24d205bc23f0435023621e808c8163048443980fb14e60a5c078815f010e29cc14b8c89016e11dc2948dd316ee21cc5398297129201fc49a843d0162041406440f194f623640478a84816f01fc07b8873129224d449c893701261c8404385cd01f227b40788d57139202dc274808081f31ffc54440f781ee03fc3a440a795820c64306866d0435024e53b887301f629cc14b894900fe24d421e810917a200f40b38b56810f1cac439894900fe24d4319812701f629cc053823d01f21d54450898d16b6040c4fd8e2b060622440288749010e24e404940f9826a29cc14b85b30436044408340a780fe029c00784c30c362e82049c297087a051431988a10ba22d6c21e816101f2059402f809302d1058607880ff0ffe0c320a2ca7717a200f4431810916ad041e4398ba1114211dc44b40d190e601fc539815f157a1b1c450814501570c2c18c8431010214a40d9408790e603ec539829702be252403f8935087a29ec043810705de023c2d7839b14da2a140688ddf114602ac090866f1539057e43980fb007229ca05bc87301f629cc14b861b026a00e430683190bd602dc33681d7172e377a01cc7530071010e09f86b4807329cc0af816102c61c840b48a730072057c43980fb021e059c021416990e627c42a3416781061d72021c03900861d6c19180671109058e539815f10e6043c07d803914ee218c53b8bd102122d5a0b0c873021e12520afc29714e5057653b816917a1016e02d8a72815f03cc057405780ae29ca073c0e714e502360468a7281c7038c539408193aa0202035c06b14e505565bd8adc81b7036c53940b1816229ca0a4c8d114f901762f7805c81c304d4070404f809e060a0a3c1351c61051609a8a568007000c5394143864a2dba09dc13519961a541d840539996014a09ccc9114a6079209ac00314e504ce0018a72800b001453e4131837e29f2025c04b14f902fe05f8a7c8027004c53e407180e229f2007c00f14f9015602a8a7c80cb019453e412d877229f2048c09114f904ae2ba8a7c824b331453e411d8cd229f208dcc0114f904664498a7c8227376c53e4111991629f2087cbf314f9043657e8a7c82032c5453e40ff947a29f207ec98714f903ee1ef8a7c81f30cbc53e40f7944629f2078ca4714f903363d38a7c814322bc53e406f92da29f2028c97314f901264c48a7c80831e9453e40258c1a1e32008c8cb147100166ed80050d5a29cc0018e3103a6014445782970a5200240128051115e29cc00286ad001225444178713103e27dc32c8011011601242a3804116ba214464b82f5123a0a24037830505fa0b32012c663155221d42bd864b11a2358c31b8039006617ac17586b70c4a061c450860909721cc42ea8341014204ac3ef85090d020acc36a400594ea29cc0458051115e29d405180cd13ee) (ReplayFast.packedGroup 6 0x29cc439800100220acc3cc817302de0052008ca73052e034c034400f94e6000c0218007028e21cc14b80d91142173c02d400794e60a5c0694003800629cc0008ca314ea006453d80a110e6074c14b8717000e26e429e89b513ae3354007801f12a20cc415c82b71736004400b878900421c5c00c8a7b0142024427b802e804311dc0f1803701ba009200fca7300020a5c077400794e600046518a7510e6074c14b871702aa001c6948951175e0b7419880ef00920ae4036401194e6328c0e9825f0022389c0b58068803300640508022803329cc000808f0046173c00f8a7300320a5c04780e100f600845398873052e01644a8811d01b213ec1c940218fc62a0c18a401f94ea365405182b51566007c014802700410066539800103a604d404782970de6038403d88731946093400c8a75056e28541a6402194e60284439829701ca00cc067841f1265007e539802301420a5c04780e110e601ec19c831505ce007c2ce83b71b99007e539813503a616bc047829707920fe46f9401994e6000414b81d30661005653987af0bf9004653981d31c4e10cc054400d9cbe02ca005ca73026a29dc0918297021231d401a803d0a760c544ad818b010600ea004ca730b5a14dc02e400583fa07dc07e86a0800729cc14b815c80030014000800314e604d402a80a103c202fc6b185d1003238e2001c0610016000400186af0d620154050801f0036381c6d280190d8d00160228a74800329cc005803d00aa028403080bb000a0044255801500c2002c0e6800b00c20154050800500221ac4004800d096600ac18a8001164e03a400c86c6802b371c52c400994e60014008800d001600f402a80a100c22e140e684b300560c5400082e502862f9c0048a5b0d6226446bf401194e6003400580550142018401082eb170a07342598dbd17ce002452d86b1132221046bf400594e6002c01e8061000a11dc02a80a1017604a4150852b00661aec1f184411606308c34d831900e2169c6eb80ae801b29cc005803d00aa028403080bb026a0a841a08083001a01540508061001602ec3568dc701cd003653a80330d760f8c35880151b222e146ee8557001a35fc0258b81013a004443781010826179200aca73010611dc09482a10a561a7400680119ace29ca006c015001a01f2002ca7300aa0284030800b01760a8400c801100021c34554867714ea0bc40028083156e02b2002ca7302520a84465800513fd004653980550142006402389f700c2002c09a803f0c961b1c026808300061abc59588cd06aa1bdc539803d164e12cc4658011062a15bc01687751a8d00fe5398135001601fc02389f700aa028403080bb05420784066804101d231544668b2b067e325432b8dc7007e1aec0a180831196004408f80a50eea2d02005c00b0005014e539860d053a25d45f58383022a21aa007ca730bda16b41b2400b801604ac53b400b94ee01540028a73052e01bc3568a75008e29dc38781351996324420d8c7d076631744b78e1b00a60354030805f00ea37846d388bd0016364c031400b94e6397c03080171c3e01540238c91026a332c005841b18fa0ecc53b870f18ba25bc70d8053090203543e2806f00ea1ab453a829700be378445e8039029a1fdc6fb8e6d140a303c5fe86af0d6202845c180cb18ae003c37d8d9319c218bc1cf407580c2001a02fc4770b5e017a037ca7300c2005c3fb829708ee1ab453a80550142006436380b91925017e539843b00ed015636e8a72808f011c0228a74808f011c2b08372808f29cc030805500061ab435886af14ea05e4037804703ae18ac5c4805f14e6018400186ad14ea05e4037804705c618aa02fca7b1c0e017c29482e5095601d40ff869a80eb07e40fd84ba80df29cc3568a7500c238b4050810d0c7229ec1aa886c808f29cc2e7813f00061ab453a82c300ea018402a847706e61ab453a86af0d6201842bc8d6b12ce011c076405580de01842a7813f0042015453985cf02a20214450843b0f8229ea037ca730142305c040405594e6192c0378054810b29cc0a8814b11421f0436485b302220ef40cd814f09b10086010801d05d613d2040ce2d01420f1a03fca730112254c02681e1029101f6539862b0c42020c3e8831480f30e5c45e8064809f332c061804e80e30bac27484c480cb12243788a7a80c3006461f404d82520a845e18b0a8087010c14b8a72808b1ab4001404381a6046a01cc59f17ee031a019c43d0d7500ae53982a102da2f546e240258b9e3802011ca7314f610ec1778a40803303f40248b2b0005004e4e48b3d1aae3442001c87314e6043c39586dd000600144e3811914ee00f4150812914362cd428e8b6f0d76020c2b740038032000c539872b002620bc00381688027173c4398a730dba006453a89510006028439589f104fa0a5c01b88971aae38ac009810b01c5006653986dd014221cc08780db0032003c2b08045052e01343a48bd5114216cc5d080771ba614f40d9401990e629cc08780db0e560dcc2e789f10032254414b881f191a00dc5ea81410616136c23b8d568033173c4398a7300061b740508019011629ca00cc1d30049000e2768e6d0266000c53986dd0142332c6c9815310e6043c6fb8e1f158a097c53a8c0f17fa033c5028ced022e0ec44b7801903c215842e788f117b63384648867d0bb2))) (q (ReplayFast.packedGroup 4 0x299447e8a750d4e1aac1c9832a801329cc00780010006074c14b8009083e299453a86a70d560e4c663400994e6003c00080110846351415b80088023003c5398433084e17ec004ca730006001c0048433123e051c00c8a7b014221cc00885b3002629cc14b801b003a09d403380e280270c2c00a89f100250056539813503a60a5c17882eb14b6316a008ca73026a074c14b8d6301ba0044539813503a6358c14b8ae505d62d1431b401193e2004a005ca73028e0a5c53b800b025214ec01e80ea801f29cc00c8a7b014221cc49a8001087a003c15c8799002e29dc001858514e60004439801914f602840018935087a003c09a82b90f32074c14b82870bf6109402180111922364c0a98d0b199604ec00b8c7d043225bc68785f714ee24dc6f0853d002a007c0e787530c79007e5398d0b1a1e369c0a38e5f026a332c0e98297012e29dc63e8e1b0c7e1c9c1218999007200546708507009e01e4238800d01ae32ac6dd8b63071a1a4c4a68c390bd60c2c0938053159d005e539810900d5005641387b710f100460b9816f0029003e5398001000621cc00c8a7b000e028449a843d052e003c0088d95056a2acc6e88423083e18e400b88e50df9005e539814706160a5c06c89f111422ac4009843105ca0c6401881e319061d8c32d8cbc8023) (q (ReplayFast.packedGroup 3 0x342c6c9800702a6046400589f11aea001406c8d031aae14f45fe80491cbe2d9453a8c0f013e281415a8ab312de343c2fb860f007205340068b8300ca1514628800f14e629d405185cf056a074c0d685f31ada32da007cc910cfa0e1c6708c7d18fe026c09481850cb61a7407680f31b6d002e4398001003229ec0048003014229cc0038135052e342c00280d917fa01245b28a75181e2814559824502b604e2004ca730012033c00081d3052e002c143842312a2252453a85cf00e6028c02b813705c1002e00482b512a229d2004c009000621cc539843300a2001c096832b00150026539800f0002074c14b8009084a) (ReplayFast.packedGroup 1 0x14e600040a38873003229ec09d80091c3e000c0508de1026a17646658297012e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080090000000800010000000000400a00080200008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080090000000800010000000000400a00080200008a0000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080090000000800010000000000400a00080200008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 77, 87, 101, 103, 114, 156, 175, 204, 207, 219, 235, 250] 0x4000800080090000000800010000000000400a00080200008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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

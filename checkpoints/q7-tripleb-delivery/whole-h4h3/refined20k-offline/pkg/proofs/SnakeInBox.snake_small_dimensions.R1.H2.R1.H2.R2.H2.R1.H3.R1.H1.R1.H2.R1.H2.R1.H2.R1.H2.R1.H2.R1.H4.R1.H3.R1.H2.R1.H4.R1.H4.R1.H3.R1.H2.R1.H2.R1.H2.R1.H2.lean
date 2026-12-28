import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15deb4566)) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa1d42a815) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1aa324628c3)) (.fork (leaf 0xea19431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1568fc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43d875) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x16f6d729e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e478881)) (.fork (leaf 0x15629451883) (leaf 0x14ee9628c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1656c3584)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1ae17c2b853) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439855) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17a6ed2a4)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xf61742d84b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233448851)) (.fork (leaf 0x1021c43786d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x161ebc296)) (leaf 0x17a2b45582d)) (.fork (leaf 0xbe1642b847) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1be35c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0xea1a432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2b3)) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6384f)) (.fork (leaf 0xf61ac3184b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2844f81f) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x151872)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x1b21642b819) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5b036)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15269d28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1696cb594)) (leaf 0x1762d459893)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21dc39857) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a232462889)) (.fork (leaf 0xde1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x10e1ed)) (.fork (leaf 0x10d197) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5589b)) (.fork (leaf 0xc217c2781f) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1816fb2a8)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1151dd)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1da3346288d)) (.fork (leaf 0xf21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x159eac556)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15eeb656a)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61ec39833) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1b434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a25449815) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1578fe)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43a85d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61bc3584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be2844f897) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1508f0)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d893) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f851) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1686c929a)) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae15c29817) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d432855) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121892))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f22e45a839)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1101f7)) (.fork (leaf 0x1822844f89d) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17def42a6)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3446684d)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe619431823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1d239c728c9)) (.fork (leaf 0x11018f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c434851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 52 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14c868)) (leaf 0x15a2944682d)) (.fork (leaf 0xee1642b817) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e324638c3)) (.fork (leaf 0xea1b432845) (leaf 0x120810))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x10e195) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742a84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d639c728e3)) (.fork (leaf 0x2022043f879) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x1b21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a839) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d636c6584b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe619c32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x10e18d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 56 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16c6d129c)) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c23827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e63ac71863)) (.fork (leaf 0x15623445883) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0x129822))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844e821) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0xe21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac6586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc31833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xda1341680d)) (.fork (leaf 0x1d22e454889) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 53 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15e6b5568)) (leaf 0x1d62b45588b)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea354698c5)) (.fork (leaf 0x1e61ec39863) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xca18c22825) (leaf 0xc4581300))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21742d855) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43d85d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43582b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1706d929e)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1dc33863) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x85)) (.fork (leaf 0x15629c51883) (leaf 0x14f69752c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 49 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x165ec4586)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xee15c29817) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x153876)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744d88d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0x12c828))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1626bd296)) (leaf 0x1da2c45682d)) (.fork (leaf 0xb215c23817) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x10f1c5)) (.fork (leaf 0xd219422825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2b7)) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021fc3783f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee62a2)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xc21642a819) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d636c658c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x124818))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c71867)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb615429813) (leaf 0x79072)) (.fork (leaf 0x16a29451825) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 56 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14e8ec)) (leaf 0x1762d459833)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c6989b)) (.fork (leaf 0xf21dc33857) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b234464889)) (.fork (leaf 0xee1a433827) (leaf 0x122814))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2d857) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227448821) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15587a)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf616c2984b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1c61cc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439833) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1616bb296)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61cc31833) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x18c7112ae)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d855) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1736df2a0)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xf21642b849) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1021842e821) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5702e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x168eca592)) (leaf 0x16e2d459833)) (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x19231c62889)) (.fork (leaf 0xee1bc34867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x154878)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xbe16c2581b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2744d81d) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619c31843) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1322240c809)) (.fork (leaf 0x10d1a7) (leaf 0x1596ab292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 52 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x164ec2298)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1ae1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2bf)) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x152874)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434839) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c234466891)) (.fork (leaf 0x10716f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 51 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14f86e)) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1dc39837) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e3346588b)) (.fork (leaf 0xee1bc33863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da39471865)) (.fork (leaf 0x15623c45883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x10e1a1) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61d439833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3564)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5294)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d86d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16fed829e)) (leaf 0x1e62dc59893)) (.fork (leaf 0xb215c2a849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c668cb)) (.fork (leaf 0xee19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2444688b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe214426811) (leaf 0x5)) (.fork (leaf 0x1c629451883) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x165ec4298)) (leaf 0x1622b454831)) (.fork (leaf 0xae14c23817) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0x128820))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17aeee2a4)) (leaf 0x1722dc53897)) (.fork (leaf 0x1b61742d84b) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431843) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc576)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xee17c2c857) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1ca1d434865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2744a815) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b5)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ec35863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1518f2)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xc21642a849) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021e43b839) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce19c23827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1b62744d81b) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2744680d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14e86c)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1161ed)) (.fork (leaf 0x110197) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e891) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61d439853) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x17a2b4558a5)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea35462855)) (.fork (leaf 0xe618c29833) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1a432845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x172ede2a0)) (leaf 0x1722d452895)) (.fork (leaf 0xc21642b849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee19c2b837) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62744d893) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x168eca29a)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe15c23817) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432855) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5589b)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e6f52a6)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1161bf)) (.fork (leaf 0xe61ac33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728a9)) (.fork (leaf 0x11518f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c434831) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12222408809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 52 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14c8e8)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1b432825) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2bd)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1e639c728e3)) (.fork (leaf 0x2022043c871) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1776e75cc)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xf21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da374668cb)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xce19431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x10f18d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1a233464851)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(prev h 56 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x16ced229c)) (leaf 0x1762dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1dc39857) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1a433827) (leaf 0xd159b244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722644a889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d2394718c5)) (.fork (leaf 0x13623c45883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1857032aa)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21a432849) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c634c61883)) (.fork (leaf 0xea1b432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb6294)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61ec39853) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca19431825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc21742d84d) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021f43d83d) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f897) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x150870)) (leaf 0x1e62ec59893)) (.fork (leaf 0xb215c2a819) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc33857) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce19c31847) (leaf 0x123896))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1662ac51883) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14d86a)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0xea1cc32855) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e31c61847)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121812))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1722d44c839)) (.fork (leaf 0xc217c2d857) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c6788f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1538f6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b61742d81b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3446688d)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe619431843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd578)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1ae1642b847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1151c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2b9)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x176ee65ca)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21642a849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43a859) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d636c6588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x124898))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2d44e83d)) (.fork (leaf 0xd619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x16bed029c)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc2b837) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19e334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x122894))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc5583b)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e821) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1558fa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf61cc3583b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a433829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c631461883)) (.fork (leaf 0xe61ac31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb574)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c69897)) (.fork (leaf 0x1e61cc29833) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1a432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x18ff1862e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x173ee02a0)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b21642b849) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842c851) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5a034)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1696cb29a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xee15c23817) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b232463889)) (.fork (leaf 0xde1a433847) (leaf 0xce595242))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d639c718a3)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f821) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1548f8)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b617c2d84b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da374668c5)) (.fork (leaf 0xe21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x2023045f8a1)) (.fork (leaf 0xd619c31823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b635469893)) (.fork (leaf 0xee1d439833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea15429815) (leaf 0x15222414809)) (.fork (leaf 0x1101a7) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 52 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1656c3298)) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe15c29847) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf21d439865) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x63e)) (leaf 0x1822e45a839)) (.fork (leaf 0xba1542681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1528f4)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b61742d853) (leaf 0x20238440861))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e42c839) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1c619c32863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e2444788b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x155ea4290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(finish h)⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14f8ee)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xba15426845))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1b634c4d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c31847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea394718c5)) (.fork (leaf 0x15626c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x14e29451883) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15687c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10817b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x80a1f8c9bf13822f821f5c77b19021de20cfc19f03a10fa65c48b9117c10f962928c430a4d0f8e4d88c9f135d0f865e588c906a90f7e50188430e961bfa1ecc55b189215721ebc9f914f6292a1eaca0103a10f1649d8b088787250c58443c184a219821dfc2e305850d565e58a5f0ea21dea1a7c355069e073a055c5210a5202ac2b381ec86bf2f340c885c905910d661af8358877b06442aa43b7858630dc15e43af888e110c0f643ab84362f321d4cb6f165a2ed21d0c89b07390e7e4d98c9d136d0e764e189bd04050e6e26c861c872f1dfc5e5439594ae293c5f0438b8f062f2a1acc359039d0e1e0a2814703d90e164f289e903a10e0e1f283e3039d0e061ea83d1039d0dfe046810686fb0e9c1d681ec86f7423c84f42ed85da3b721bcc2ed1db50dde1768ed886eb0bb476b437385da3b5212fc25f1be10d8612f8dee86a7097c6f6434b84be37aa1a4c25f1bd1099e1338de2868f099c6f0434584ce377a1a1c2671bb90d061338dda84d709ac6e2433f84d6370a19ec26b1b810cee1358dbe867309ac6de4321801636d2189c27f1abd0c3e13f8d5c861b09fc6ad430984fe3562183c2691a7909be1378d2c860b09bc695427184e2347a148c2711a390996687829104ca3402181c29119f90c065e487ea85ff2f143ee405b978e016a17eca43194a291a17cc4c1026d0bde4fc8a7b14810bd63ae88bc85e70f7c0e740818102073a178c2070e0e27bc37f42ed9da2000476942e1910a221c444888b040627744ef8be08593085c5e6429f826e010c09e429d956a2adc0e8429b8792110c192843a84f334d469b826d8e262f3a135cdb9041236ea133cdd71bb2064e0c98bcc84c7371c6108dc884c337cc6fa81c71799097e6f282151bcd05be6d28da31af2306c6bd41198232363a005c00b1b3e363c12e800b04f609fc6cf816f1a9e357c6b8800b04fe09a46cf816f1b42361c6c48d791af635b46ae829b1a9909766b18c171ac905be6c78d451816351a005c29d02de09fc6b0827b1aa609e46a1826f1a66098412f826304ce09ac12e800b213a426c661400b8016334212ec25d19bd09ae1358ce884cf099c67b426384c6341a12fc25f1a2d09861368d2482df09fc13d826904de09c46ba8d771ac635946af8d4f1aa2351469f8d2d1a3e0a7c132826119fe340467d8cef02de33b214fcd0f0246342214ec27f04f609a46c58d8d1af235ec1498d711abe354414dcd3d1a6a301469b42939af635e46b18c131ac90a461488ceb040a33b2148c26119dd09fe6aa82131aad09ee13482791a8109a613d827f04d209941308d111a26342c67f8d0119f633bc0b68cec84ff09c4690427b84de34ba13cc27904e209b4691427984de34c2138cd190006346a137cd27040e34a2136c25f04d2345212fc26304be3412131c26704c633d2133c26b04ce339a135c26b04da426c84c8cc084db002c667426b84ba3372134c25f04ca340a12fc26304be33ca131c26704c63392133c26704d2426484b8cbe84d3002c666426784ba336a132c25f04c233c212fc26304be338a131c26304ca425c84a8cbc84cb002c665426384ba3362130c25f19c209841319093212232e2131c00b198d098612e8cd484bf097c1309095212632ea130c00b1991097e66b825d978e334a005cbc3198900260048c6f0015094e0048c6d001509460048c6b001509160048c69001509060048c5f0015001e0048c3d001500160028bf1000d08560028bef000d084e0028bed000d000e0028beb000d00060008be9000508260008be70005081e0008be5000508160008be30005080e5e48bc517b907b65e38bc317b507465e28bc917b1073e5e18bc717ad07365dd800a83972ee400541c19526002a0dec935000d06de4988006834f23ec00141a58fee001a0d1c7f5000d06863f88006833f1f0c001419d8f7e000a0cdc73d000d066637a8006832f1bcc00341958dda001a0c0c6bd000505c635d800282df1adc001416d8d6a000a0b5c0070d6200120b4c0070d5a00120b3c0070d5600120a8c0030d4600020a7c0030d42000209ac0030d3e0002099c0090d32002a098c695001104be3488008825b1a24004412b8d0e0022094c68500110496341800882431a04004411f8cb2002208ec6570011046e2f38008822f1784004411589a60022081c4d100110406267800881ff133400440fd8996002207dc34b000903e61a3800481ef0d1400240f3867e0012078c33d000903be19d800481770ce400240b98612000205bc307000102d6180800081670bfc00040b185f20022057c2f1001102b60d280048157068400240a9833a001204ac19b000902160cb800481070654002408182e2000203fc16f000101f605d800480f702e40024079816e001203bc0b5000901d6059800480e302c4002406f815e0012036c0ad000901ae055800480d302a40024067810a0002032c07d0001018e038800480c301bc002405f80da0012026c069000901260328004808b018c002404380c20012016c05f000900ae0168000805300ac000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3c0a1a1c5331e210bb617683430ada3b021a1c5371d9d0cee1bc833b0ada3afa19dc5371d990c261bb83090ada3af2184c5371d950c161ba83050ada3aea182c5371d910c0e1818353018e373c1a2430384c237ea148c29106960d0c19d8dcc852309846fc42798612143413c830505220c0c29d44fd860e133c0e886e309f9151e59083c48a0f18fc2a342098002141a0b9c20909ba05e40b944fb840e13ea2e5c569097d170e103808d079a021a2dec209037e06340b9441b840e106a1efc20707bd16ee21c8c49087516de21e8c09086d16c65218c851495084e5e7885b18f621620d4c2150ad2061c112817b035102f610980bc8b5b21fc5e845ab90f62f422d4c857179d168642a8bce8b3b216c5e7459b90fa2f422cbc87917a11656129868e8217042c5e545938ef62f2a180c19306010c2e000830a8aff000c37c44d5841205ca120c24109a90d361038086821f043c5e54107820e2f2a084c109179504360868bca867b0814017421d843a2f3217dc0050699086610c8bcc80e7000c039427784ee2f42003c00705f50c361298bb484e3214c5e7425d840e1bfa004c0090d2d031e19e80c71b5a36946d1825d018e36b40b78da31b4a36bc3d68d8f1b2635fc1388d6301be359212ec14d1795031e2bf830d1b1e09742c9857f018e09c46c08d670612143413c8305052214ec1818cf917ee33ea2c9c57f179635ec6bf80c704e109766bc8d7f04ba09c2063cd63018e3592240cf9309023e521b5ca590ea20bf21b2c36506d6073a2c8c64b032209ea2c7c0db01ae073a2c6cbcb11861c441cb4589948232845234185979a061411282208b0f0bac02881368b0b13940e74583801219c434b453b8a763432186c30d1b2d104620890628b031044830457f861a366213cc2791a7114362868d488afb2f4405282eb04e915ee5e7870f0af32f3c444885687f72c5458f83fa8aef17442df8bde8aeb39ec4468e7c8ae72f3c5f084d31116215a2b8c2e9098a1e8409c456f800a07b22b6ceb705d23ad22b5ce891d1639ec73e8e6f1872399a2a7cf43138a3d122a4c87717a104165e58107181e04122a3c3350abd09f60c8855c80db2f4413e82750aba01b42664545875e0f1c245840c8a0b0e7428282028a83037433c82c4843f087c5e644d396de2da45f044418e121c0c5e5848f020d10c61fd8be116d22d7a190c64b04e90c3e2e781b10b3d0c1e3ff880503a10a4e12b8255039d09fe403880903a109ee2ea84d284d70814360426988623dfa133c93b16322612131cbcf10b6322442b425f93de27ac0e84119827630240a04113888a11045ef40e5948a32a4520400b84c6150412f826704de3754135830f060e002c134827b04fe36d46d18db71ac60a4c0898d651ac636946d18d351a6e03943b18bca822734f46a881191ac6368c0898d448233357c6a68d5d1ae6361c08c8d9a860f0c1c6b6832102de360a187c32102de0c3c6c38d9d001636da2a0c2611bfd098e7088e0f0a82098c700454184de37441a38361067f09846fe426f867e15041868d9d04de0c3c6c445419b660c346cb8d8f1b62369460e8da2861b09bc6c28d83052609c61328d6884df09941838d6e84cb0c342a0854504de09c429d82648a8b09e469d45418a1a352a29dcd0900b2342a29bcec3000e3b1229acefd000a3bfa299cf0b12b23c32298cfcf098a3f32295d033164640d228ed07f04a64202189d08700124222187c3071ae60c4c286827b1a9d0c1e187851d04f20c1a28ec50d1a9909e669a8d3704f202445e5451b9de20cdc777427584ea2f4228cc3d503a225245204517979e2dcc3ed88528a2b2f342e4850f075e144e0c38225043d143e5e6822900960eaa286cd45014e351a10dcda31b4a1ed43d88202842f3cf47a88f531e863d1479b8c511e5d02165e68217010a086a285c6d10a13297c2074507865e0d94185450592162612281c889110e0e7218ac00106ae0c5418544ff90b22f3a27ec7430d8e1b0227dc9f50e0a1bfa27cc7410e8607420d0cbcf0346068442a44f789de22741f844f590a22f3a277c8a1114a0e72275c28905062f7a179c3db05e5138621980f10871134e19a855480770e1c01d810889a31e045e544cf929625440e8405980b22f32266c5670ad207b2265c0c9019a073a264c9db13c2080a25fc17b07c912f62b4817b0a4912e62b4817b0a4d12b617181ad076d12ae19685670953157c6128558894329d45408be08933280c3af8a4087ab280c1ea4497927e0742248ca01127e290a244c7471499121e3a58a03148511a62e38468890328a4513820288e738b4721446d95062932234c33507490fee5c583fa883f297c20f4467979a088461283aa88cb0fc44bf4245a08e0914824442b94be10aa15dcc330575116e49c8a4888933e4c2248f9488ab3d9c7bd442f9fb609047ee41a7a0d2069a216c2e3027510ae49c83f4883f1d4449c8a4484a3094483941a784a241c20cfc1a7033d10764ce899912fd106e3a086fe88332f341108c250755105e2048c43081510565e685cf0755104e80c856b2035104682e862d20bd103e4be8c9f12f50946836825120dd0ffe5e68221184a0eaa1fec67b14be24e41fa43f793fe0fda1fdcb9317c10fae1f58bca87f324e41eb43f793fa0742110c22117990fd63a383f3950629120cdc19b034a)) (q (ReplayFast.packedGroup 6 0x1df65e68191136e26e402c85d705911dee46788d507e11de618b86a8836f25fc0db897c8db7235c0d682bc834b09c40d285a88d530cc418541a1979e2f440d086a8812f13341ec4089812e0222320c39d0db6080a056c5550aba0cb405681ec8c3b190430e4777813e021a374c2dd0dd11dd6209901e8ee7403480e423b9c4e08ec7144771830e15a41ec476f8d8a18a41e0470f979e222438782908edb18ac2ca476b9ee61da67c38f9c85232f3c2d08c870b510996392854882df09940b782908ecf0dec02082788ec706b439e4741811e111c20b473f9c4e08b471444519f2611447ca473d83da199401c86a08e771564623855c8e73029409b4737867e0d8239ac64d0c7e2d7a399ce511cb11cc601986a08e5f064c57083370e351cb60b181ec8347166c0d185488e4f0ccc2aa471f8bae2f3238dc6350aca156238cc36906c6073a38bc2490496073a38ac2d905791c4e04c80bc8e1326cc64d89b48dff1b844d946fd859606b415e46fb9dbe0c8c77046f99f7a12947df46c58aca1b12377c8850ddd1bde19984a885cb0b9437ac5d300111bce2e08bde8de30b8c09b46ef91162f82376cf8b1f410226044834c8dd7081c0e746e9838a0ae2373c0550d0d1b961ce8203123e26e236dc90d13011b664958b3d13711b5e22c81ec8dab40f42eb903e8d8b158c5ef46c1859612b235fc88904051af61728bde8d770da41b182928d732c844bf46b792fe325c4c046b58e0e0972359c8890b35099e1ce8203121a099a358c5630b821572357c8890e46166a356c70304b90afe15c8c2b057d1aae362826a8d53221c2d646a78e4e0972352cbcb14ce1b445e5871111a2164a349c0dd05c604f22becbd10c9606442be439f81ba0b7c09b40cf873e1a4a065c0cb019e073a351cab5053a09fc13546a183f2307c0ff469f863a110c206469d8d9209aa34dc4b7018a120a34cc8010ffa074234bc6cb04d51a5626e84db039d1a4e0c8864b0b2226dc4d983370bae1552348c7d90b411a3e460868d900622f2331c62d0c4e2d7a11ac0d10cc508be1178235075d1a2e1368bca8b0b138c2c246898cea199404784168d0f00cc06781af06791a16199830a8d0705ec0fe4681862e0c2a33ac22504520eba0c5c18b09a919b627984f1039d1996112822903d9198e16e82cb035a0b12330c03d045207ea32fc75504b919761b6836f039d196e2248fa08753159431a855e84a7297412988d3075119665e5810f180604222fdc08f02150dd67f78fc306e917be7cc8fac86e70dcc7c445ed9ede3e222f5cf6f1f0517a67a48f5e8bcf3c7c79945379e3e3ce2299c5370a6517967408e948bc73a0474d45e184c239aa2efce551cd5177672a8e7081930324721403b8076387a2ecce051c3d15b601d8e188a6b381470c451b86e617bc7c2437386e617b47b84373868617ac7b04343860a15b47a54305860a14d479a43058a360c141a183731dcd146e28d8f20860b14ac18285e91d5914ae1a485e71d2d0d261a085e51d050d0613085e31cd9098613085e11cad098606485d91c89032602983491c5d014e01d83411c3500ee19c82611c0d00be00e801b1796031401d400d801e00341028053069e00ba043c2070192023412580868a3b2ebc3ef44118bbe177202ec5df00b9099613285fa852309946c982910a5636aa19cc265067214746ca4245848a10422fac2450be917c62f885f48caf40548124655a02e408a329d015204519467fb90088c9f3fdc80346459f720de2321cf911f4d18f67c78fa68c773e447d246379f1e3e92319cf671ef918c679f8f548c5f3d047aa46219e823d5a30dc3531e550bb675082ec8c333a8c17646179cf23a3230ace771d19184e73c8e8e8c23392c730460b9c9a398a005c00b1c7518060058e388bf7364c19c42658bf609946b545fb9ace3602189d07706250d8683a8312868f41dc83d433fa0ea41ea063c0c71c450c0e0638e208017031c0058e2484df0c0c70440c78bf60cfc1b08347018e09bc6e945fb860638322fcc3031c150c4e83c831284a341ac1284411a0b610422fad0590821160682b85808be741542c04245a06209122f8d02f048914ee816853a8a6340ac29d450da05214321bccfcb06f10dde7e48376885f3f1c21785311fa910be2178fe28bdf3db42f6cf5d0bd73d1c2b6cf310a6b146c78e43539dda0d4a1a5ceeb06950d1677483448a673b941a1451b86e614cc29a8ee30a363bca29ac5351e0114ce2998f0e85db3acc176433b9d620cea184ceaf061114de755830486e717a41b985371d5215b475c45378a6e3b1a2f4ce930bcf39fc2f2ce690bc7394c2f0ce410bb338ac1a4ce170683098470143399b520a42130c52b04c20d241a08dcb1b4e0ce2130c2611bed14ae6c8851d9ace35f213cccfb04f10dee67c827886270dec189851d21090c4e189908c86f70dec295851d210514ae189908a848b0914822852b20750916122904e8a7714ec821852b207114ee122904c8a1b1434820852b206d1436122904a86f30de42988fd886f310bc7f3437786ee14c47eb4377885e3f921bac3750a623f4a1bac42f1fc10d4e1a983750a363bea1bac5351e110d4e2998f1686970d2c1a9851b1df10d4e29a8f06869714cc78a4345868a0d2c28d8ef6869714d478243458a663c4a1a1c343068a146c77a43458a6a) (ReplayFast.packedGroup 6 0xeba30bc9f914fe2902309c6170c2639ec73e8e731cce30e473246fb879e0f1c2c4465194aa27b4526464f8eaa1d6414e450d8a1a19421bcc3790ca10d161bc864e86130c241a24303860638d2063c0c71c6d19463f5865086ef1fac802435386ee3e647d9434b86961bec1a98f2c8e270d2c794442f86963c9a1bbc42f0fdd038e7db837681c3038407142d5979e235c16a8bca81a7211c06982e3057916160108712865f0d940e78585065d0f461b183d10ef11a463488bce8db7230c36d470190662f3a300c4db06661a02060c0510181138e4fd86008413138c1e483170411033606687b287b720a4380871d04b909961328bd0862b136c1ed8333062917662fc85d88e531c1439483de8bf717ec5e548a5813204f2451c3c70f351efe3df8bd09143255c4aa81d0913f121c14e489d96ea2d7a44dcb9916bd226618581ce8f9f1f3c13845af9f6a0dda02ac0550679158e2d785630a51225e59086d112f91e364f38b7510561e32071c0e3039d044606881108c3b093430e44e789ce13a40e74165979e0594138489581aa03640e74893827a2fec09f478f8a1a193a060c0c1035e1e3a448c053019211cc39f8e12911f3e74442c7ef1f6210ba11ece27047a38a2441c057085910a62148f7e91032f2c1cb8c7109a121fe47088bc90fb36940a98da290f725345418a4090f3253443745ef9e8631447a243758bde0dd2210c4211efd125e4a2849690ab2f340e2885490ef2a0c43aca5914991ec60a687b1179521ae3a58703105221aa27ac1b50372073a086c10d1795059664784f482c31b140b08165099903e607c81ec90e72f4473285750feb39bc7424513979635ec3fa406794c229545e58247011e00cc086807b00ce105a05bc5131799019e05b8067039d208e03d85ba8ea71d4c411487185ee320c1eb486f9496320c5204713870e1c4a079c55501e61572436c9f713f60742435c9fb0e5209722b5ce8b0ad63994737432f865e0f24340486581b20cf23e3c9ed0f8d1b1e363826a90c727b452c8a4290b7035442d4861856e3a4242fc2cb03f1217605f865890b702841a640bf817e03040e748598fd6400a42bc3350b6d21562e782c890a730fc20448518b921552426c5c90ab9211e3b0875f03a1211618e883a908304dc6078138907b0cdc2db483b881a300c2034837863a07b241aca6114851a2e46187110b250246048868a904320845e6483196ea09c228cc2f714f6253c28c421d979a08745fd821e905b1d44411ca5f148502be05781129043012c40fc2eb05910f865e586d107c120760be81fa903704ec03581369033205414f84e103d91d5e7a6854e8c031d5c353424f8c02093c5e84815828a026c09e4247820e01c4084423f9c4e38a411f824703d9204e0528432901b07dc05481f89017297c52247fd8292052c5ef47fb81f607b23fcc94d0df11fde05185c28f7b402c32985f104a2404480f85310be6069c3de44a5891e129452589388feb1e9c19c47f38eb220043f8c6e30d2d1d9e2018c5308091be6541875d14811b5653084c508ba292a322cbcd030e089410e426f8daa38545e68e010e7e09bc70e8e308a1b1be432243758ece1be41ba437b86f61432217c6f9085d17e636a85f88a671bec29943458df60d121a5c6fb0695186e37d861a86071b5418142798daa09ba01dc2790daa00ea063c6d5018d0c1636a86fb04f20c122f0c6d504f217821a0c6d504f20d0228dc2790df61b5428d434384f21b5437d83431ebd15b613c86d50ad914ae36a82790a550d2613c86d506923a52064c6d504f20322029c6d504f2014a19cc6d504f20ce20b7c6d504f205ba130c6d504f20984738461180161842305c00b0c150dce36a86fb04f20dca2f8c37b0be109161bd82448beb0dec2fa453b86f614ea298c37b0a6119463b386508c9f1d9c32743778df20dda1bcc6f91f760de23f7c7671fe51fae3b38ff4861b29ac18647498e921d3414e47e98eae280c52047e7839e0bcc3f2c33308651f8e0df81c3039d0b061608c1905851f862b58e4f1cb1098e4448262821b04345f9810a8fbf27cc4fa81d08fbb031409e47d7878e0ebc20b435786ae0d740e747ad9b4a1eb46d1476b9ed611243b547d597a2192c0c882768fa309e436a8e1501911f3652c874f14851f2e4a787c994f629323e3ca5514851f165e682dd0322087a3e1c82b10662f4412782dd05851f0612885f3034e1ef23dfc597191e1522132c8e1107a0992300c82d179d002e36a860100161cfc709400b8606002a3b3cfe915711b566e3817d1b910dee36a8bcc84f309e43b38bcb0da60dea37ccfbf1f7a1be45368bca8f7b41f418947bb8eae1c9412e47b981860b8c37e41318aaa156409886c48b8f06ec2e3859e8f6f2f2c06682cb0066041a3d9c1b90f1d175e2eb85c91611126e24d84a317bd1a0e11286828f5f298424785b08d83030c36047ab8e821a7c0f647a9865a110c2db47a79b4a05346d147a5891e120a3cdc335096610f23cac7570eb60742357c6af17a11e464fc878c8f1f00cc19e478d97322d7a136c26d0e22102a390cb990c9a10f2359cbd10e421aca3c4c9d9162626123c0c26d0e22105a348c78118f21a42018c031008e0cf23c1c5c90b3d106e392841a87d72f2c46886d107d51a465e788870d211e065e788870fb213fa3bfcb2312fd))) (q (q (ReplayFast.packedGroup 6 0x73c1c187e480c7018c07c49dd9c62262a4edc1b5031d20a6383882893ab3d344c749d381be232a4e8c73d070e269a4e7c7fd1125273629a84729397010401f897c905320a43dd49c9874e0bea282ca670a09271e2398e5a8e6f11cc2ef45818e6e0dec0d3c581034d256e4ad85e8822f045c08d81fc9307396c73288731cde260a3e0cf7f1ef21f024dece9906111fee21e806f0ff51f067c586430cb61e3c2d7865310b2404480f85310f8126ee05285868a5714ac29940d781ae028409b4505873a14124d9c6cd12fd26c62e48bcc935b3dd47c384491f3926ae3ae8a83133926a616881f8934f026c44949a58eaa0744371826a934722fc2d444ef89de0e824d0c8471485267e53d894d1495267652a8943149912862f385e8872b0e54250499b9cf60a3c73e499996ce2d7a346c83f0d1913f610284fc930f14a4292862d130d264e05386b4904f2f3c0e88bcd104e1f4c46984ac833306641cb42398ca6216411c4991851e07b2311c2450b02188a227c45103da3e4c2278f94894312845264239a0223ffc80f900d04721f02282c6b70d9a14124afc74b053923a64a6887687bf0f7c14e488190562e5c5af44d19102134436981f691671d3c364859291631b8c34e441b9052106a448c2c705ae0af238ac2c70e29188e12881a70e6d17ce2f981a68c3f187c3118bde8a2723a428947bd92be23a4448460b8c161ef23e8c95f11d21f422f4c8b10bd118ce458863288ab22c422a403b91d200ea2f0c8e912be17821a0c8e912be0d0228dc8b112be23a4459851a8adb23a42b6452b91d2257c295434991d2257c1a440c991d2257c064416f91d205ba239c95f08e509864af88e904c118464af86108017257c0058e4b1cc50dce458895f11d222cc1b942518c1609420d3c60b034d263e4588f62931b257c724498b92be391a3dac8b11ec91c2653386d30b251afe37189ae8aff1ed4366857e89ef016438443a189ee0e841f84037910e1afa006c037001913560bc84d4931300dc06d498782fa09c21a1c75111790c164af88b111d20c142f485ef06851f0630585f50f81260e7438e510bbd2146325885092f72a0c4a68a4492f3257c474856d0e7e11ca4bbc6350dbb191c45746ab8dba1aaa4bac5df0bc7178c184497397a216445e6496d807e25b24b7c94d0df125b60bc89678b6a07da4b2c333086d258e47088250d1d017e021805f08cd060e03d806101f105d60c1817509a925864f6889c90970b2c59186830ec517be2f78f2e8c17419432690668b1b257c724860a8ad739d42b5423192c20e2a117c22f0462044a1c5c39718e60e2a147c88d051e2f420cdc84b0b1a164c0cc819a92c309c40cd85a8831705e40c5495f9c7a093c71f47e197a2399c73987e092bb017c0f6494f90b240424a4c949129e07423face4f0fe9256e2f389558bca14ca043c0a3079a021a1bac5eb06e9254e21d8c0d0879254673d828b1cf9252e06881ad05961f0a3face590fe9250616f80dd057d24fe5e5808f093e043249bc665126b05ec0fd405391d2363c3d38052867323a419c851291d3358c06f8d64913f396c73788e88f5b10bc79d466d9282251c0e84339867205bc3d68d8e8b7b19b42de47cd8f9a227a499cb7510561cd2498c0a7014a0f7c5e8492f83da0c74055492d9796051c47c48138c96204a494c06111f124963a7869c906f20dc1d7892503d9249e223809b0b75249626682fa924713144d9492181ba1d4a48fc3091d0a3a6248ec3c9039d24661e5891290f71e5443d4433923210ca48dc5cb122524666298434922f01e40f649158ed62212489c3af0f5210e404d81ec8fd715e43f5490f82f21482486c40500ee10320c7c18f02e50c2645983088a6722cc299433b91660cea30cc8b30c310bb645982ec860b22cc182434391660d0a484c4b7078e02942dd829f075d21de3a38876920f07b41d78319081524163a38a5f1499240e0e7817911fd2406325809d086d23fe34a84cd07c920e6048825d10722f3a192c325061523f621c8437098a23ee19b89b8867b0b7415c40db81b6014419e4095866a141c04a8554919b297c24388cd14851896312859491f32f2c01c86588ac306442b0406f887a01bc21948f789160f1c24148f59796299c368859291e70f1c1e782fc91e3015c37848ef8e8a230c45e47339d1215ac2ba873291db015c08c48eb907e2e4c5af46cf873a141436786b691d33a1c72785de91b3295449c8a4a91af2f3c383883904e114660a781350ec21462469c2d504e121460c8885088b729ec22d48cf928629542d848cd8e9e0a72465c9430f8d231e3af827e918b25341eb48b9979a0b740e2835e916f029425b843291673a9c16a8ea4818f031c70a8e1c91633d6c1e78f588e9b1d3434e4835979e20cc5ba871102fa230c13842f18e960bc207dc31d0a3d03c62478834817702ec078840a81ef03ec07b840a86ff2f2c0e780cb06fd0c9e193830a8eb32f2c24f803f02091d563aa875903a122be115822717bd22b65f0888b16f616a2455c67b038a0b12148cbcf16ea20ac14848a9896e0a7a13dc27b0baa0cd4630855689cf0a4c27384d4914f38042ec8e311c661cfc70985348fdf034416582bb85760af23f5c1a504051ece17482dd0b351a3647087450d191de613f88e10e3b1d1445e4239a03a14ea118c2310472) (ReplayFast.packedGroup 6 0x4be52a8943149504a64a18a7f0911047e0a6811880e714c41bd862280b72f3c02d812f03362a845ba88330e6a2ae4555807318ae2f342e085d30956047c4d5805a823f031409484bd0ad206a42d985290952047c21189ce82530e1c449809b03da012c08c820f05961cf2039c05b15422f3c5558ab5157220cc5ba8735033604bc38f8bcd0b82174c255893b00e614bc29489ab018a12dc16581ad05c6274440a84bd0352212c2d9811f16121ff413f88bb1326224a092c6eb04fd048649d827f134a25ac2eb4073979a2f3c02d8aab157220cc5ba87350956066c09784a90262016c5508bcd179e2aac4198b750e6a2ae425485690956066c09789ab00e6031425b8387024a04ac09481210a5a148401c8835021104c64d58073096e16cc24a82d300de14b42ca8665007214440fa41018ed2038a039c4ab0ba630942e084b7018a16dc38d855913d21ff42968039009601cc08c810105b604c20fdc1fd17e607ea10bc26f131506f6453898a833704bc02d8bcf0e3e2f2c38888c314ce2dd441987350e9209c42d4859303361b241e3890b053a283435a870518ba06f4053893b11f9082e1c3889283f3024408641b58d8a28820c1c2cb036a25b2097c05b13ca1d7c3b0829c80b7060c0fc8bcb00b604bc3f781ad179904be0fc8bcb00b60b2c0c1864b179a06b416e82c10496092455c8aab0956096c09787170fce0bcc182412f835a2f2c06882cb00661a841058665019a1184123405d940e3a1202dc1f917960b2c0c1864b143e233c4e98a5512862a8452580a505be131409b813d102a0a7c0a58149099a2ae42948217025e016c2e081ad077e161c08e8717066610d202dc05905961c7c09781210cfa19fc02e841100b604bc19a85bf023a10d202dc05b0bb606e4019811b0d41085e32582bb057e06e438b833308650476090811d17bd07e60c1864b042e2f340fc88e901ba029425b89410b0e0c2210bcbcf0e22060c3258a1f16ea2f340d681f9183223a405284b70b0e0c2416e82c30afa0b5410b4309849609243f3425b979a027412d866503521a84233802d03d90c16199846b0615085e5e7882b16be21a42d441838306085c5e587b91799085e0c18bd1143e085a121cb1d11aa0c3210bc93b14ce2f3c3888b7510562d7c4908bcd0f720b8c36d88b30b52219c1ef41f991961d3c4af4183872211e47008279018e16344c68e4f1cba184c74882ed179e2f442ba8e651ce63a2474e833b069607e428988a7131639644398e9906121c4c2a7862f127635ec5e58a1f07222a842098ff9156e2ad43358ab9110224cc8288f7f204e085c7978f3b1ea21ed4319824317960b2c5508c190b6a124c01f84bd0212124c23e81830711090e78c8f231e6e3d344c78f791f16190c32d89e1068a363c30587a710b21ef44ad80e2847f0b2c0d684ab0e79060e0c187c1070d085e7008279018e16344c68e5d0c260bb47398e891d3a0cec1a587130a9e18bc49d84131ff23dfc81383350baa12cc3cd806f1c260e6429a8f191e46085c3da8633047e11cc2ef85e50a6614dc505898f1ef23e2c321865b13c20d146c7860b0f4e216418289f6847f389c714823f0486112c2268576873316d4249803f06a212f41be838883f30e4423c8e0104f2031c2c6898d1c9e39743098e9105da2f3c5e885751cca39cc7448e9d06760d2c2a781f91e3210bc3178a1f1542104c7fc888120a23dfc81388e91b1e05bc453898b1cb221cc74c83091e46085c3da8633073217545e643999e5e3cdc7a6898f1ef23e2c321865b068a182c42c80e3135a17a42f385330bca27342ef41f98732287c5e78bd110560e445508ab90b6a12f418a893b0e2219ac0978b7516be2e4c5c5893311021c7c23e847111d22f3461281ad05c626240fc83370a5e14944c381790ef6073c4da805901ad1f0619685b6873317545e643919c0209e4063858d131a393c72e86131d220bb45e78bd10aea39947398e891d3a0cec1a58a1f1102402c82890271f52233c5508a551286363c7fc87cd02de104c5e58d7b114e1e9c4c587bd0bbe260c2f28e990a660c247928713042e3cf43da86210c661f044c78a0b1e6e14dc7978f1907320e442da803f093e0e22330c6371f161f920fcc4ab0b6a01bc38d89e903da198401e817d11a607e22c0c2510b01287e50f86790c7e136406e8a25179a17042e981ad095a224416685fd144e14bc5508528944f12dc21e4a25857e0b8c5e64a218c3e14a250fc943119a2f2c16580c3095a2f3250dcda502b2368a50ac4a717bd284e0d68bcc8a5314a460f8522801b03640064a11949e29d452542c585c60b120c5c1ab0315283e01f85b509260d5c1c44a0b8a9e3d321d0cbcf07421dec2d4488196ea2202456c8ad179d282601b85ac940f15d473349919cf639f4145c28b13212816175813693ff029417588409353089c4d449fd86ee40424fbc9ad01c5256e2ef895b135906660cc859293eb0ce43608d78939b38045e68e150e7e27324f9c2cb12cd1d5e4c7875691473cdc4ea470594ce1c145068c5d114527c642388ca93d7014417949e98cca22bc253806e93cb29544a18a4293c32a0c3ca865093bf0f1c08985ba92cf00fc4b3443d878e044c21e416382c605823f2cfa10f1e16bc42c860a8a5b14bc29685690ff50b6616c82c287073a7419d40f98c7e)) (q (ReplayFast.packedGroup 6 0xebc4a944d389a62d7a48bc4ab05021dc448b4081817200ac0404a05814a22a24fbc2150901156e2af8c270ab506ee33d81ba93df0c5c1bf49e984fe074433687550d2d27862468485115d01d603a806904ed276624684850d89275e18e85288daf3e5422886d6939f024404784cd130d1a465e78b730d2115e62bc8bce82c72f34171850e82c305840b1815f099926de47c85fb099926ce02c89b68b8f12ec02b881a83bf077c0ee810686cf05142fd40f789ae19ec1b385c6817703dc05d855a84cf0e7449d89b304cd26c663989808af31c2c2bc4947928e09fc3a64523862e148a264c203099226ca022c21f008a0b224d5c75d150603924d3ccb516112696434899f985208624cec4470811216e046885a8f4705343d14993921a018c2064843898a12dc52247bb90861eea495c337125610da4c7c49d0c560c7c206432b829612bc09e431b865607b2055c1ed063602aa02ec05d137926362628a7b0871212e0f684cd109520c64188bce931702fc0e78051023126264a1882c93072f3433281ed030e0872140c19105d60a024b6c665043d25ae02c89ae92bf1fe4403880907a90dae4f6836a80fb01d403e495d97960894332838712b7023c086413f828a04fa4a2c08d021924d62d380aa84c308941148665065a0982499c2e90a29112e2258285051a2f7a3dfcbd111c21efa1fcca5f07f216da44ec9390ca11b3e49c86ce85c322744eb82e0924b0b54165859291e32f2c24f824680ef01dc034843890a701ec035843880ab1f8c02a46bd979a06b435e440790a6101a03ec07d10a623c2426c5f9179a385470e884c924339643f08e750e65202e4a1880a9217007c00c809b075e10e247ecbcb0e2229641cb48f180fa01d420348e983a21e5434b43c987920ccc2db48d5888e026c0a280bc887f192c21f48d385e6204a0fecb23164207f2467c4cf13491fee04d85bb00f604e2130c7fb0951017619c85f91c3a277472d826100ba2f3a276c33309da2142459c33310251e6625d80dd11e1177653385dc8e1b1c3419d44a1828a269a185ce670615027e04f8a0488bf363c3d3856c84773c6425042339c4e38a45e6823b046502a60538799026d020e04180a90439100e20383cf080e100c52f845f148516c61e783c70b612036350880d12b904a652f89f9025122c61d7883a915710e426289ae914f0ebc33a8934914b1a5425442db979e2dcc2d04155899a1b1402582db02aa04ea2e3c5a70b8d227e3b9853a913b1bbc4ec82e086571334195855e873324e41cc432197a20644190454185c61502232c93b08c921a61748868913706445e8430591c20c121d3c75d12c50e9619583a707491af6457821e844706c4332822285af0b5c35e471d91921c7244cc83f1135167e0e2867b0b3d08ce11981ec82ff20cc44e401382ee05fc00948818152149a1bec1ed06fa013e02783a490f30bac1af4773a016104c3b9487397961c441f047cf905e1f3a434c1930591213639f89dc812b18fc04a484b830e21322cbc5970b56324c5e8473b830e15a439d482980ae12ec4e283a486c3393c72c8361179d20765af8cb68fe7051445247bd818a0bac05284b710311c364e6889e8cff3a1419d4391956a2adc1c845db885e19fa273c70d09ce2d6208ac115115d139e4d885db00b6253453d899d09ce1d8414e470d97a22f3c3f985c91799176e2ed870c80a72f2c6bd80528e1b27b45e88bcd0b922f3c3f9805b14aa231452a87b90f7a2f2c386872905391fce3c689ed00b51f9600d8019003a1cf23eecf510aed1f364aa8575179d1f065e785e10f81176e5e88bcf13da162c2ed878d00b51f062ba89548f7b037425647b581a21bf23cdc6a1103a234a386c2d505961c3423044a19e5e153c250440f94ce1b242074783937a141672c887287cf24ec282436386c60f9a189c0a10b75094612883128ef7250c5844769828e02aa3a1c8c3068504fe04d813e8e5b0a4c162471b86da11fc14988aa8e1b1c445e5470986760d2a236c75d08d91c167ce80e2858b030c16241bb83761fba375c7131e751aa67cf80e28bbb1c345118a0c86c3177402e433f867e0d82346c87313790b1616581ad05891a2e0b785348cff3cec33ecf510a59150614985408c8700dc2d04633904a23ba2edc58b0bb5188e78c85368c370f2c08984388c333e347d04601809613322f4c0c11131176e33c85da8bcf029444945e58b1e161a29bc5370a9e27522f1c72d02c1176e02d8a55133d139e3af839887cf0f9c3544013802e004c27345bd84aa004c2de45bf91921a322c6c93d0e8622c21a5c61906950bb6176834a8b0b186430d434785da186a128c251068d0cfe128833e8aef1ed431945338f6a3de2296c7b51eed0c0e181898c818f031c4c6433b9d3e0cea289ce33131513462688bca846308c45e5449592722782244c939124111ce4f688e888c322cc5e5444d8e122f2a225c01f0b0910d626b81b10b4e1e0a211c9ef1051106e381841a87170e2c5e54411928a24921e8c4db07a10f7e49e87f285ff0f2430041b982fa0bfa006c1b900190e6652a87c8872309fc3368b0886931ff43ee430986ba0c22186c1af0356073a185c3490a650c260d78988860b209445e42df9d0a178a02ec05d113d09be3458bca84b729ec36c41f58e961d3c0e8419b94f621e2098c4730bb9) (q (ReplayFast.packedGroup 6 0x30c5e588f501be202c65683cf098a2564431892714be124424380d500520acc15782a5118613540e780b5179a02cc0c98c25030e0ea40cf8c1f11ee058c041829b0f5220dc09186471542119c268876d0c5603f43c0419f9796202c65683cf098a02d44098bd112b2249c52f88f702c6001414d8443106e029c3908371154216ac47f8889110e2c8c26440b3995a0f3c26281cf016a204c5e880b304fe1d0c0e6892712b229d40cf827f0e862f3409088c302fa0d640be862d0a2213fc1ec86ef1626175a1acc403169d067e13f81cf12b20d645e6827f1542067c15d805904420b2411485d7164623fa1acc74311b602cc09088c314be2564499862d09fe0a7444586ef0d922c4c59b846506b20e42499c743169e100a07ec0fd115d100e09088c302ca13fc04886ef08062c4c59b8933072123d64a187528d4f0abc15982ff0d4e225226ac4d5031a2f32353c4d5031a2f322c6c8090b190fde55b829d07ee1a9a3e7cff910b111361e3869e87e724e41f943258f9e2f3a0fbc44d11ea07da188c311064924fe316873491bb237417a406d97a20644036493d929a26aa135c95704d5245e4a48a7b135d1ed617488e10f6923de0b1898291d3189c3d548d5811e267242fc1ed0cca00e442f40838106143c1d747e7924e07b2144c64b0fcd07265e681c900a20a22469c5cb0e02233e01084609193031406f8a40912312ac0f6439b8c7e0e6a1decbcd06660ef243fc4d90d8a149a190c0a3064121e60c683d8892f04d424b84f084ef250c13b483f979a087c5ff822084ef200c4d3406b80d601e413b4595907e21fa282cbcf1c9e1412167c2cf0b2914960bc84dd0a4920065e58145127d1fde240800300ed1f165e78b750e2216a23ddca83127224123d8c48f0fad1de612a84d48edb0c742b389868e372f44732857512e90d3631f83cb0f51024e24784608117022c049834c8e03172c26846ff8c5a189c44c46b7966e2cfc37745ad8d6e140c2d646fd89ae17243b884ab10960e1c374c04b02311b9e3b0875f05391b5e32686628d87198c19687208d3b0014332465f8986160a187c365061d0806112817b040118ce4c581cf030a0e1a2f1c9c30dfd06165e681af05d601440c2409789ae025a2dec6c30dbe09aa2aac71f135d13c6400869689cb136426844e3948221bc52580df14c21182268c1ed099a275a076c19303221522073c0e701da101225acab5053a1b8c15d447795062272231c5a70b9511865e5838712b607b221fc9b1130910f625a800887c305ec11281fa806300c40e74399927a1a721cbc6d111921e121b4c4b711ed0c0e1818e27018e09e47008c311c510d8e24b88e8867b0dbc38d42e5907e1de2064c27f119d0156008805480bb032402e42bb826a251a144c8791799004e4f18398801f003c009424391c218ca11ac08f11a9071e50187ba81530ba4054413786d21b9a090cb6f0485046e27883628173003c2de40778dae3e4a021ca15087900ae5e681ad0f89009e17488e104e9005e50186ac8003192c4ac8bcd0086000400b847f08de11f44a0847700ee2ae41f085e705d6029409b802b13762aac05880790316015c02c80a5013e064426681ed0cca1ac437b84a907b20854144817b039e0cdc38f85d304220d344da89af01220e745168a39131a1ec40818bdf0b6607ec0134077814a0a02015c0a51556200c2a38ab90e3e192c48b4017802e2aaa013c39705aa134200bcbcd035a11fc5e6800108fa0cf40158059004e005c4ac8ab707aa2a0c03b8bcd08fa000411a4077920a2f2a033c6f7039d005e0c8864b12b2053c09a8151128e2f2c13d818f15061fdc0e78695016a005c2aa402b88fa00045e6847f067a11dc231846f0eba2a0c44e807705ba119a00bc135024100065e6846f08c611f423b847f12b20004015802713762aac08d8017179a26ec08d82e500ed005e151846680031c5c05a80b908de118c23e847708fe25640338bcd002e000400a824f155610fc32581910aaa1ac42e981c708c2139413f809109c61c0432f41c785ba071c37482ba80cf1c5c0218bcd016a02e41de8aa10166005c00a846f08fa11dc23f895916122aac591809f097a192c0c886f70aaa1ac42e9843f05ba1bf42e9846f08c611f423f84e5052e2564541846d120a019c5e589b70eda178a37ec6fd035a2f2c15d889102520b3421e40778c9608a411287d700ee199404f8ab880ef1d0403b812917950b965e689bb0eba2a0c328411b979a064432582bb05ba119c1648aa102360b940f281dd0dd214fc29783e48e03029c3f346e98f6a22441668bcb025210f221fc3e10bce029421f44e593f2234a1dec71f167a192c1de446180022f342308bcd09ca2f3416e82ab00bd139600a80a5087d11862f38a8308c22414501827f0b1a0a72230c297021510fe555864b087e229403d84cc82431b8c09080ce80872f3423e847f06da0dbc02187170dd10f861758a048087010c1b7836d0e2d027e32584aa80872f3402184e50315010e237847708fe256432e87f701460d345e6809108c22f34051834d01220f845e587511126027c0218bcf11860d54369870114f606c42d388a70b751c065e58a5f036229344fc85a7114e16ea230c0a3040e2a0c3fb870117962f3c52f89051186280416e846103a2282c470832094172f3c40388ee940f) (ReplayFast.packedGroup 6 0xe0c2888e4f1cb9018e0178bcd155617242d28ab715ee2bfc55a8ab900c602cc1ad859e81672f340c885c913e2211c16e81c5093e0d7c02280590b22214404b83370e8226d44b488f280c72adc0178b0115fe2ad445c825d019e016403187b506c5018e0dd802f9c2a0c0c0318d7b0672213445f82751c2a0c0c0318d7b0672213445f83610166200c55a88c11066385418180631af60ce442688bf179a1e9c4bc8d8f0c9e2adc4b188bd06ba1e7c3d0834b13d20cec16580ef092600bc5e6864f12c62f440c88e6710062c844a185d715562ae43fa83d886c324cc1a58361067509d64e6893306960d8419d41c38c9e1652077c943093102ce70a830300c635ec19c884d1cbe22fc74882ed0706393c4904063979a018c0d6839880c702cc0778bcd035a097413a82cb007e030c17181c3179a02cc184849301de00fc16581ad04ba230c13a81830d42259c112817d106a0e043bb831f141e264c3168271012209b4088807b00c5070e4a187430ea2202c24f882d119613143d083cf0d421f943f985e7044a070a1ccc0c305961f0a13ace150606085c72f88bf17a2399428882430e1a0d2a077ce15060602cc10b8e5f117e09d40598bcd03660974403880901fa385418182171cbe22fc72789211cb20d2c19d8361139a05bc6c780ef07aa106c14e40ef9cce39bc742895113360b2c18481830e7a0c7c1c08777141e073c1ab80ef15721a0213ac5110696141419d40fd928603f212ece150606085c72f88bf1d220bb41c18e4f124102ce0598803019e20143ff83d50f75033e7488e150606363c418816f05da21341c18e5f1c9e2482059ce15060602cc74883991286033c55a8ab7119a13e427e8bcd08361c0c12e8bd1014e0b743258191062a09d401a87168733363c0b7884d117e397c17683831c9e24821cbc4b713fd033e50184fc8167033c38e874512862adc1cb8bcd0e3a2c84174819f128602cc55c85d70b7e2f440c8874509260e641e784b5040e13ec3a0864b062a1f8c0564399979a1c744a180b30e8a1ab425a4397901620b41ea879d09e1033e70a83031b1e05bc42688bf019e38541818d8f02de213472f8e4f1241033e1a5833b0e92033c26284b71015033e5558bcd16421b4455c893b0bae033c5558bcd16422ae449d85d71b1e05bc426832d0ace156c28240cf87321dc41c340b38f2e1e1c3c98b21134e16fc5e887450da21a8c55c8703072e25a405980ce8feb159c4c887f4873324ec3a48ab701860b8c216813d00b2029c1cc86a307aa1ab23f0c6130fc11fa61c182ec8fc31fa4176435d9cbe1f820e1c0f5120d00d601a81c306ba036a4a0c16f0bf1090e0b783391b1e090c6bd49339cbe396c2b54919832209ea288cbd11cca15d428848bf8016397c30942018b6a0802399ce5f1ce61cca42ecd8f0f4e00ea418c00b0c26393c72e43419cca2f4400586150c2615d47288e5c82e706340b94287979e1c444184007850e0584003430b86820c2a1bfc03f06fd1f3652f875101b115be5e682e903262692185c7cd0615086e43e8a1b0ade086a429c3e1070d1b963918a190dc9211622188448d732f342ea8191103e0bac02b899e8cdb1d7423b45dd9796008400f838710b90e6e1ee839a81972f2c065894488cb209445f84648ba319b435c4385870a1772263c09b10a6224a004c4c70ba2002240fcbcd00ae175440f41b18362008c00f801b0b92260a137cbcb0ea209ba482ccb712c11426369850886db0db417f4189831215a42ac48f78e2e063e0c781ce890712ec06e83d3090523d655b8ab515fe268208ec4b701a21282081c4050816040c08e4855979a015c42a48dd933e0b2202ac1cf06ca00cc02a44fd956a13f246dc32312f913f614e8ab709f922c60d683be91472e2c4cc488b879e110c4a94549887616dc053864d0a911fa6490838287c7393c49043a380b20e8c1f146018ace15a41c384b70232205430047b595061fa238dca5f090d18be2628a83108118964fb80768b730b3433385b90c49188626286d510de04322c6c6210c5e17bc79d45358c7e2462290c3390a6906f60de8bce85eb0c8c29041bd837a09345e841bd986e0bd40de83391af205bc6c7858d0f6a2f322c6cbcd037a24ec4fa824f02de363c19c8d7b0b1a1d0c52f880708da0f5217ac1bd067235ec0b78d8f179a27d446188e102de363c127895f05e906f60de89cd0e351b9649d86e48287051404d8142903f2f340c8881e90eb008c00e88b09077278c43a480d9c3a277238dcbcf1c9e0d84126871a8f47044c41d472191c61bba056c045015a087a18cc023003a0c62353c0210046007431384e482172f2c3d1810a8d07363c2158d7a8a8724e4236453d8212091c40645119ce63a2226acf2f0a9e228a264c163130511fe29e85430591119646d88bc88b70f1c50344338e221e12201c8c305ca1c0c0e341238246049c21943599406241218cc3af06322722139c8bf11b90996326819304e60992120c4a704810a961528bcc8567297c22d42af979a015c5e6818d054b1754164429b80b21c7c16440d9948a32b452140298052036406a869484ef16d43418675075e00f4350402980522aaa0e6c3cb11d1067e590827681fb0f5441640b5979a08a4350802d08cd00a60148833179d00a60148bce8167090c4b940838c4e0e6a014c6a708fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8455c8ab7156a175c423869d0a5a0c7425586f10c9a1094331887483832534419802910062dd44b08ab715721cd455a84ab108e1a741718a411486175c0e0840b17a211941fd41719556187c5e5883300b2030c171854b08ce144c0a2822503da0c7436b805917960b8c23382250e7605c43af829c8e77030c02c854b028a14b43788425157208fa36bc8750dae1ea230fcab7156a27c20aac029100601644a6863f15721c4c34e85c10ba6175c59182e30232144c0a5814502920e1c26684670c3e2202074caa117960164171854b028a0552073c76701ce03a435040f396be135c32680f28e731d0404b469f8cfa153a219c4331e49194639b86508bdf17bc44243759ed611241ba469d8ee20e1c2a542e18796127c01f85b505c21f94453465192aa08ea30ec64d095115c65e888250e4622242cb44e990da13a22a9c18102e222f22a4c75f0a91154602c871f0bb10e7e26c839e8a970b8c01481188813102407e44e987b60742242c4b708f511fe19186a103fa272a23dc2eb0e71117639f89c6886703ac4aa440d81ba1de2205c4c515061ce2113c2270aea19fa113c9c7044d102641788070e850fe60218832873f0f4c313861c87170c8c18f843e86ab29944df897e86771d443a242f190062c84584428f92861f3203dc07b082d097e39d831a83c307840e98466844f399c73780eb0675065679180fe82af152c2a882c882ab189c233805f044a139209cc64b123104b6266815702a9047e25b80a5073d03fe21784e881eb1b4453386a50866031408f40eb9c9e1cda06cca6314a610c2054cb37162a2c22034c4c5096e21ba021c94300862964388875100b203ac03483cf01b2290c262847b01520bc414e406980861d44034879d0ca101a60d6804314b21d4417488c300b2210c096805911861d440218a5910861c4407582e901fe01a40d6801301ea2aaa096c90512c219443268a17157201a4130846681ff29643a88843035a29344f1825f0052206c55780f588ce18fc26c826081d7230c36480f481b30f3c526406985d2026c420857102a623f2021c043079e0f1c4a1882c8087010c3a887448087010c06c848d090a1174075806881b3250c034804314da1d44174805901b22914262879d154200a440d811901fe199418e8c29044a08a448980eb099a11fc096852881d708941148977122501a602c82e9035a119a021c05901d6065409c8069051e19d431682e9118618ac31484170f02010c47087910fd61e4c34e40438c5218ac3a882e900b22f443258bd10cea089c11581910bb201d42e98665065a1d1402183f8851f06b4174846680d3297c3a888c300d20a3c34f8664851f06b4174805908cd04e63a888c3027208941aa40bd97a20274147806b017904e60d682e900b2119a038c9a905a6044a034c44708120244174805911aa01a4038838b0f1604e21aac6750452297c1748059082e1e0431388e90d3e0e2c332878b02a601a409cc1391272210a170c31f0c4e10320a6c8e305c103ae3a888c301d6053433a85530815053602c82e9035a119a07aca5f0ea20ba402c83550f0a1e2c0a680c3023103ae52f875105d2016404883550f0a03ac07a878b02311e4e3fd84c3095e22ba2a9ca5f063a1a243c085928a9b15342a985d88f0f2f340d6867508cd1de605386f0828302a40288bcc813302640a281408eef29842478a4a8a87297c1ea85428e8b27e432443c596460f121c4c31f07111cce2d383e08e3b2d7c40e864d0df91c4e26c84aa8e1b1d742478a6112f51c262888e5112411bce01488828867230c21946e985c623b235fc4b70415197632e84348cbf2f3c41982868c93297c0314633811a1972136c3af04d918461e6891c810b175404242bb8c920aea2b0c5c90ac10e962ea805709760e92193c1cf07020c9a2b7c59b0ade16aa2f7cf7f135912763ee8219093913a633e84e9043317bc79b404d8f9e182a016c04d005a086214fc0a5053d17e6555864b12322f322efc75101be20545e545978b3621a42cb4513828e1ba219cc3390a26385429042b981ba0b8c15c40ab897202aa2ecc8dd17990e667278bcf123e0e642ba8e670e6d16e62e986f2810b2f3402b82e30109169639f89dc8b3f29dc5288a4c8b2b0f1c3d5458d979a0b8c42a4135826a252435f45778a421cda2adc4c514f614d217cc05705f10eae1d58bcc845f08bc1d5c21f0756061c02583ae8a9329ec4fd8a408a671b4452f897e8a5b131425b858884471724111450593da04ba0b7c16f0a26385434544f98c221f8227ac36106ce184c28887e889e318cc5e6403b928200ea274cf530a5912d67a98532893b3d4c2bb44979ea214ca241c7130b1910be3898f3c874710bc2c6433b9d0e0cea1ccce8713790c0e1818e5c80170c0c00540c7818e39721b3c0c71cbd0d86063800a86bf1f442ef435d8fa2396a19cc3390bb10d6e19c85f882df05bc2ec434192a61522065c1ad10bd005600a80ca865313d447b43198cf2120a176c9f91115020e1e5808285cf0d9c5e542bb85ce197a13ac4e90ef109760a7849684870f3442d4173835605ca0dfc71f074506c60d88bcc82a312742dc40cf86520c62059c1510575003e0df800e80c724e43e4402f9c2a0c0c0318341016638541818063068239945e8802f1602090c42687330a0a1c22059ce9105da) (ReplayFast.packedGroup 6 0x380439f82cb05c2414470a80e882ab06b44a689ed142220cc5ba87351796030c1718513006e2ae425580431182200c0548ab7156a211c17e80e508ca22f452b84c515021c8425081ed0ee2175c45682130e0e205c351404d859600fc1004043979627cc165803f0b6a05ec29e86d513a100de01b804d1066010c47788c3100e154c2a1413b878e12dc489404d809a2aaa057c6890d41013601b8059106601344608803164224ec2eb8ab90c9e070c45e8bd105d2064432582c90e4e1f8c1558320809b01345e5803702760f1c05786e302aa00dc05786e30c962f2c09d804d091e0f1c3a0805903662ae414e809f040e199423382cb0fca1cf435084cd035200cc37b8259031d0556165815515720a74103830d062e00043424155891e0f1c3a08ab9013e102c39e41179796123c18a837e815f013409d803710662f444708117006e2f445e5804d027601640d9880902aa0a740578091038d045e0d68bcb0596123c1e387410fca2ae449d80e70e7a1eac3d8823f000a18b4048864d03421acc3708202815f1f9424783c70fae105c112817b07c219140d48467022e16cc2e980ae82ab0b2c5e54145865a159c2ab413b806e1d7423b412f89b60ef2040c83304e5013601b804d14061b8c14e404d8ff200de5558081096e20cc0268a01140609fc07f8bcb00b20b8c42080a7018a04644f682cb125a0e5c5e883cf124e28c451e8aa115722d3c5a9829d02da04bc2da8b230efe175c0db8197006d04be2668bcb0b960f943d8838702fa024400286df0c8500de01b856e810320cc0268a01140609fc07f8081009a20cc55080291402280c13f80ff1796016417181190a2605142668ab9035a078423381eb07c903fe021874281032f2c061804d1402280c13f8aa117960f3c02c812f009a2804501827f15422f2c02c8ab9059624b404082eb0322026404f8551099a03fc0f64081809a15d47d489ed010241445508ff91b1e2504700816f06ce1cfc02989c70ad611247b58f7f1cca39bc1138e1501d104be5e882eb0c96064404c81190a261ea42a884cd070e137c07fc3c5097d03a66c7894102de0d9c02989c70ad60d84309834b1cde104c5e587a71af6409c2f082df0906115431b878f0c1621642d78fa11f1603fc7928e4f0a5502065ac804d955620cc02688c1100602040218342810301344198bcb010203a4097805917960b8c4198803056e04645ba8735157212ac1c387710e3e151a097c3c7017e200c02c894d1642175c55c869c81d301345508081056e2f2c02c812f129a20cc40182b716ea2ae40e0873501d104be097894d098a290424c8761053904be378813f025e02840eb81db03a606bc49688fe825f20cc04082b717960164378813f041e02fc21284ab157103a625585f702e2175c1718b23023212e41c3404d80b220cc0268043118603a42a98833096e1d442068017053903a641980431186154c204404d835a20cc5e5812f009a0f1c05f84b7124e0fea073c3e116462ae42eb8770809b06b402640bf863a1ea449f8874809b253402684c5148212643b0829c809b25347d4812f08923dac2098d8f128238040b7836717961e9c6bd835d0ad6014c07483610c261cfc02c90271efe27fc5e88e650aea39bc33f834b01ce218406f868d086603c4241842f093a03fc31b8f8b1f4216bc28680bf0099039e02c812f1b1e2504700816f06ce2f2c3d38d7b06ba15ac1b0861313fe39947378bd10aea19fc1a58fa908923dac209873f204e3dfc70a85e105be120c22a863701ce153c2b3834d20a22a847fc878f0c1621642d78fa11f1619f40ca86eb1e32033c79740e7979604fc33282e308cd01368288aa1009902fe30486070bee05cc05f8317069a1a24073412f979604bc25b8059018a04fc106883316ea1cd455c84ab07f504be09d84c5025d04ee0d68bcb00b204ec09f89d2827720cc5ba8735157212ac1fd40e9810203a425b8155078e249c41981ad00b2037423d8bd105c604ec233805f044a1994489861f0c8e18d44f04155906606b45ba8ab90e6a12ac04080e910662dd439a80dd096e0f1c263866500b20b8c23340e9918620cc0218553081102065558bcb01d2031402c84b7072e2f444198aa1039a1bc405082e30c02055404080a110662dd455c87350dee1f8a040c3c7091e1e944a6861f01021a7438f82f082ab031402c839717a20b8c28984b7106604fc0fc82e30a26200c02c8833027e2dd455c8735095607b43b8894d0152175c58f8ab7156a055442388a311d611941ca41f9891e253430f81ed030e0a6c17841cd835a2f2c02c80e9072e2f4406284b7027e20cc2498bcb01d2031402c84b7027e20cc5ba8ab90e6a1b0c5e580e9018a016425b813f10662dd439a8ab9095619940e681f88d87102c11f4493878e123c24983fa8c3f0f1c249420f80b219941718466841b03144198b7515721cd4255861f061a1bdc300820f041a1c9a30fc4b7018a028406b86bf041e1dc2249c4430d861132205c3e10ee21c7c1e243fb8cca0164171846683f3031425b883316ea1cd455c84ab129a07e452a8059027e199444e82cb132a1a844e880410efe0f820fcc8c7156907365e580c5092616d401f879b10a607e20b8c4d90e261a72074c1ad0ff203a204ac4d9012a0732074caab106605c4014880301d22f2c02c894d0382)) (q (ReplayFast.packedGroup 6 0x136c26e808709e1005e4a6864b0f522f2c0c886b1002e03d41758bcb0a2602940f68819006a08d4142828d0986126a04ccbcb001e192c49d80e901320f1c3de81ad01cd026649d80e91796003c01b8ab901862f2c05282eb013e005c04c80f581ce08443b840e99796003c05282eb0c9606cc07483c7096e22dc3de85bb016e2a8422285d30b8214fc2e585b3069103a649d8bcb0366003c55c80c305d602945e5832b0c96064404f86b101320f8405b81a901af16cc2e984ea81332f2c1c380351126300c31040359796144c230401785d6144c04f80a50c96026431781ed03121dc419b8554801f2aac01a8bd1074e003c01b80d70982015c419875100521de400b80e881af003c02b803505c613045e588410136035c2ea8803006e20cc014894d0a26133407a83350baa10942af8ab881eb2ad455c8ab70d3a02fc423869707a903a6059829c81af0b8c02b80f50982015c19a85d51066210404d80290a26133406b80e881eb2f2c1b5874901e903e626e887881d3258455c861c806b2f4401a88330ea2003c01b8ab50806015c26080290ef2005c14e80b2806b00d455540c98ee20b2c0d687e517a22384266823f07b2193413280c90d56074206cc23f0c9a032206bc4d90a0d03263b882cb035a1f945e884cd0ec60f640028193141100d600783350baa2f44419805709820b8c01a83c701ae238406440d79796003c014805709820b8c0a18035078e035c09b82cb0baa180434a83d90ee206343b187190622073a01ac2e3001e130402b83350baa2f44419803511c21fe41e780c8806b380413c8d7b06720d9c2888bd10aea39945e587a71b1e0d74737867f001e015c2608029027e00d47b58fa9035a175439f8e1509920d3482884491efe03a45508ff8819317643c38193068102c617f81ce806b27b44f2875f0ec20a72007caab17a200dc4198035118602c440185bf15420b8c55c87490d1e119401488e3022e1c0c4a680a901b2081c014883316b2032403486ad0216029c0a08535001e03e206cc0d902320f1c25b8927040e0c5418f87e3021613344c38b230bae1dc41d789310b750466368812116420d542b940d9890e280c06c4117956e0a7426786c68217012c02f811881930ad41558082816300d44618bd110662adc5508ab501622384172870308361c945a78b530f7e068c18087ed0a3a06e40b240b195422ae45e885751cca380413c83610c2a1cfc01a80371efe363c0b783670a2211240d6802905c6385434589c71cde19fc1a5811720a2042c7b580c9078e12dc059829d0e0624c434985bb115219d41d583af0ba617040d485cb016216cc4ef40c99f52032416f8e4f0e6d03262098ff91e5e409c064410b8e922adc4618bd1106602cc085829c822f2a844a682e3035a2ad455c83cb0c7e2d64353862700d2249c26482610e3e309423382750096014429a8701099a05ec1e285230249042e3ef84fb02fe219c3e240e38b82044a064c4830dd61a7c22a8660806b2f4401a83a701c62f4401a88e1179600dc41981ad05962ae455b8ab50c9e1f9449d80c9078e123c3a081171796123c3278ab5156e030c470880904fe1c9454183d51072042a08bc0e70ec61ec43d5823f000a0244316864d03421cd435982030d560f52064cbcb035a0b2c3f280c312be1fe43da870d01ce0f3c06487410f5608fc02086290c56191c08486a104561ff2077cbcb035a0b2c3f2849f007e23c42da82010d4214f4497823f065a18a43158647106e0ee445740e38cda00d6071811708923dfc7978bd10aea39946bd835b06c218545e5885d0b4a0d9c28880351e3216142a786311ed6115431b893b006e20cc4018aa105c62c847fc85d715722adc70a877108be1174737867f0f5a19f47c58fa1068a030c28983af01de12dc1e3848f023a180409d85bb03da0f6432680a70c3e03b445a869707a903be5508413156e2ad47fc90271f52211c2d7825d10b20a7430580ef0ab64142071c1ad022e11247bf8f2f17a215d47328d7b06b60d8430a8bcb10ba363c2d283670a2200d478c85850a9e18c47b584550c6e1e9c700835d1cde19fc3d6867d1f163e840aa8aa11ff20d141718bcb018a12dc2508d8f0f4e35ec1ad885d0b4a38041ae8e6f204e3dfc2098601031e4144305885901c61dac4ea8f371e460b7c727835e82ab045c2248f7f1e5e2f442ba8e651af60d6c1b08615179621746c785a506ce144401a8f190b0a153c3188f6b08aa18dc3d38e0106ba39bc33f87ad0cfa3e2c7d08fa90b5e0de480590270826194c5508ff910b2404480f8531048a09440d3837b0ee63ffc442876b13aa3cdc79182df1c9e0d7a08bc1ad16ea00d449d8bcb17a200dc4198117096e031425082e30a2618040aa88031642175c55c8ab70ee20f6444881930c9a1cd43ef86970d9622d42d641559796045c06284b7094224ec0aa418f859612dc1ee863f09b219e413086f70e621cb20aac2cb16ea20cc52a89ed0e6a2ae4255823f0cca0f843b886a11646139c19189ca822f232c3b0875f053900d65e58155018a0b8c5508601006a0c7c5e582cb0b6a149408b416d9e4a3cdc3ab4155835a2f2c5e8815501860b8c2898fa91af60d6c42e85a506ce14442ba8e6510662a847fc8e4f1cb239bc33f816d11822ae418f8bcb059616d44e7875882db2f2c2248f6b1efe) (ReplayFast.packedGroup 6 0x17540d684c908ce0a94002822d01da080c1fc814d0afd014e12a8172801f21f450d84e48003003c26b8001154100de0b1813a80031b9c01b800101662aac00785c900a6064432582dd038a02b2059ca83113a051437d8740811327b443b4001801e014c0448bcb006e2a0c20f8001086902265e5800f07fa00de007805301b20b740528029006e0cac28980b31556032404440d98b9a0aea064c5a30c56128c16740b3806e003c02982dd0052144c052832b0ce219a45558089813e192c0c8884b0d62023c223844a806f2f2c029800f011200dc5e5408989da17243b885a705ba00a44848089098a107a044c64b05ba26ec14f891b079a0ca201bc00f00a605540c8864b106602942fc82dd0052169c2e58909129a2cf44c483cf1406280413f80ff006e111c1d7804b0445014e029875f0ec20a72029c05317a20e9c02988c110662f44555800f0b921dc40598029038a0b8c0858089019203bc4a6811f079e280c06c8a61108612844898c49106e0a7455b89c50d96127c2e8411f8b1214b42ad84a1125e18b438e40ef8b4e003a06cca0114061a641e783af0e82105c3d581ed012218b400283250fd616f41ea40c985c6172433d83c7091e18043d8869b01f218ca044c00f129a05045e5817c80ab191c2c14053801e05fc0598aab160217240b2894d0dce20cc029814515061be437d8a010e82032455b405380aa003c0e28aab082617248058165129a05fc16587e50e663ea47328bd10aea380413c83610c2a1b9c2d3873f016611247b580291ff23dfc6c787a705c605f40b78d7b01de014c092836707c60d7478c811f012e16147379051031a393c33f81790e6e050c1d182df1f161154791863d1f4213543c7812e80ab2aac00785c9056207140bf873301660b2c3f28bd10dce20cc01489430112238402a8a83028a1bec3a080d915ee178a044caab001e07142d38943056205cc153817f05961f9439986e7106600a4121808902ca250c0be4089824a032c37e8701063a0cb43268663079e16642f4405582e617241048055079a170c04480a70636025c32680ec824b128409282e682ff05945e5894d02fb1b9c4198a5f0e36124413f80ff0e9a0a720bcc30f02eb028417c41658282003a0a9c36f1205050633d843506de0db42e483c70b4e071417184b7124e058c28a8313120502ce4198029001e27b40a0890512c21934059815315fe1be417186fd0942131424c80e50ec20a720a9c9ed1796296447a40b3801e17243b884ab13da00a44a68a55016611b435f82e301361bf2059ca55001e2f2c439826f11861d4436988fd14b21d440e285a708e602ca0a0c1530282003c33b82c482a70504007894d13da00a414b82a30c06054c19e89ab0f8e236455584c50bbe1bf20a9c00f0cee10d20a0c00f0cee25340e28bcb11861d4438888630c4e0e6c5e58751052e197c0be85a703ed04f65908140816700a405982e3108604f449b81ec827b026c0a9813c82c30cb4176415980d617ea0aac4d70c960cb42b38560828b298424783f282873c64797854f0bb504be2d7876b025d050652a86ce827f3c8c26a412f910a08e2092ca611085047e16583cb0c4e21143b141199efe046208ec4c50966039208cc65b021e3e2a08bcf7f089218da087c497043212d2049c021003e00645e580c5012503f602f88f881eb13cc0ba40e9814a12dc2f240e7864607f428440bd80a21532059c04b02b2152a04cc5b510021c02038c04b08cd005e79786eb0d3d003e55580170272003a00bc017155500e633c839e806f24ac4554027818a1afa00bc00f106606443258017127600dc460880316420bc41ef81c305ba00a42eb8ab90c9e0a74097855d0ee21a3c3da8027008a0b24056806d075e027403a806b052e0ac438b87d5017a10f40128285021e27643e287d6806f00e400b803701662adc2a14039802e2f2c07383c7091e00e43368740807324ec5e580390596003c03881ad014501c604f8ab88073039c1e3800f006e00e404e8447120216ec19b84c501e900e600781910c96039c00b803700720b740074039957201c40d981910c96026449d80391572027c33284670b6617042e98bcb091e0f1c05a804705a2044c07e80e9066e2a0c07a4071899a156419b8a8301e900e60c8864b013217042e9871f17960f8401c801d065a046441b403997960f84247866503da1cf423381fb0072017c02382d305a201c40bc801501fa045c0e7411988b6271449141178d2a1bda07ec4cd02c21b14024824081cf2f2c49d8017001e24f44af87f90e1a0b2c1e7874101ce027c55c40e7835a028e073873c804f0aac3f180a3004d03d657a8afd135d03a632584370146229204cc14512d9005e007864b03220bac00b880301320f1c25b892701ba28144a684cd1642175c55c855c8133005c401800f0c96064401b8029129a2c8455a85d715722adc42381450ee21a5c1ea80fd0a5a2f2c1c385e6802f005c1e3800f014a12dc2dd86750c9622dc17581910132047c0258aa101d206b410f40e98e3e14fc1e2891a81330f1c05284b70b7619d432588b705d606440d98467043e012c2e985c10a7e14bc09d817b03520a0c089862b0b66149c5504017802e00dc04c8a0301660a7204cc017129a20b200bcbcb018602645008a0304fe003c32583cf0f522f2c1758037002e))) (q (q (ReplayFast.packedGroup 6 0x1a3479181950c761cdc4aa86231ee618642d783790ca6053c12881490a62407c4a78ff9154104163c180d881ff12dc25040f3812a20ac5ba89ed0e6a12ac4b0894d01a22c8424a82e30a2618040f6802709521c3c10a871f0bae0cdc1ce830713721c1c51c829110ce1ad2065c68b0a42032c6c740f1865a20da067c3350baa1dc41be8567019d02b638f80ac81db0f1c3a040cb8f7635ea062c74f107502fe17182ae803f2f442ba8e651cb21a3406c8f731f0e05e41a28653029e09440a48531203e253c38286a91f2617ac00f8650804f2dd43b88027096e2f44250882b0e6a224205dc0c310f602ec25086d50e81018e41589f914f62e6405580c30eee198c03140bb8a2602fc0f640ab8f2a185a009c637002502a63828345031d00a678c8f7f01b23c8c014849d023205940cb401f9c4e38a411e8233046e007a04bc04d047d025600286c081271d1c405408191be239c5f0407b8eb61fc201cc3070dc60d8a016c70f027900a624b854e8047130c37a401f88a6115c5ef40198a6615e41ce40138f1e06da002c00500021b9c00940158b6a02aa002caab157200542c88005005a00544a1800113f21ebc2ea875d0072008c04a401580020cec01680150032006c00e80ba802b0004002875d13f2007c01c81910ff2253453f84a510662a8401481ad05960b740538015099a192c2ae84a90e3e0cdc4d7813500b20fdc14e8467012211040ef81e907c9005604780150f6e0e0201cc83317a22e64470872b1132166c55a8ab7109e2124076880907ed007e0168023000a00044fc87f9003e001400089f900721fe2011c2cb035a1f9200fc3d31542189c4198001000a2f445cc88e10e56166c07f888d0352134200ac08f00f60432002cab90052005400284c1028e220a002c0150002007c002828e803f250c000801f018a037c17b401f928600044fc801f01e21d843af829c803f0054419800113f22a8400f810b0c9a198c0118080803f007c467408180ae175432284d08047234c60f81d503b20b9c08284cd011a148c1864015805a2a8405480150b4e118c0798019003a032a00ac001002a04bc19d4015800227e453d894d119212944198aa1012e008c612801500022a844198a7b13f212944a688c90046174c2e0871f033e1334049802d059606b4550800113f229ec4a6819f099a232425288d309a214a45918c1f028a08541128323072207fc403880911762ad41038041024a26040408bd081e700044fc8a7b154206ac2528833012e118c2d385c90002234c230862d0dfe226c07941ab929a2322097c14713f229ec4a688c9059623e204bc0010675005600a8519012d024e316862b0c52198c3fe8ab5156e19345c88b89021a211c2548091149a0cdc52e89b907e213bc4d1402393f229ec4a6819f004629ec4fc81b9035606bc04984cd025e024c26688d30a5207540ec89ee8373146404b4023899a04bc011419f803e008404984e2804713440118982825f1bfc3318bd10c9a09f2054c02d15421a9c0548019003602ea054c00113f229ec4a688c9005a2a843538627094a02a438f833b12ba1184469817b0ad205140d682cb0a462024350809700661502054c9f914f6253446486a7094a1dc4230833a810313a41ce402d9556067c0c882dd005a00044fc8081038a1724022812f12dd02060cf8833000200b44fc875d10061fe44a6868f010200e405488e513f2094c2cf83e909a5067e01683a717a1025e4a684990539012e3b887aa805b2aac0008a7b13f224e4464833b094a00b400c801f00421182016c0010676012c49c89f914f623240cf82dd0b92064401681910b92025a0cfc0011272067c1e385190a920a720d0c4290842109c25587710415067e55582e300962f4400089f90dfe29ec49c88c9094a135c2e48062832f0d140cb40638ee2144c3d5404b833e012c4018b21156e2ad4423800112862ae42eb81a105ed012e5e888331286200c55b8b21156a211c232800113f21dec34781cb01e2067c2eb825301520bdc0318a5108620f4c025417d8e7e20320b8c78f0b5e05f201dc73f0075012e26c87710c7e23a40258170836f1bb40cb41b387de0fb448741a7882605f20d1cf2f0c62153a0d0c771004d065e32985af029e253c128818ba03e062a0c7c653129e053c80f833f031714c40a441899f3a0d4a0bfc377202505f642c865482f33e347d141659f1618f20b1c3610c29002e005861482ab0d84309414fa0a217c20a6d0510be9052682885f2826704cc3b740f3903a03ca064c83f019101562e2805481d30044074404d835a01320a2c5a7078902160428bcc826b053c09a414186a20e9209fc33906b904be24783c70e7102ee16587628133385422f401595720c2404984cd0b6a0c7c2928381091e031404c85cb0c5618a4230812f011a005405d8149029616e2097c357064d049616581ad063a0c5c4ae8731065100b6016814710420a6432c407792763e4c7ca845100ee189422c82251386260c233871f09ed009e052809f004d047e80f85311ffe09143b985808217175412f40ff891e1d0201dc03b13b903be2da838881db1d5418240d99e3204fa004c63905de0022064c21d04421c7c4b540a7849213740c540058d7212ec379802905c6171c3cc80a7035a015c2ea883300022f445cc85970ae20484443805705c6) (ReplayFast.packedGroup 6 0x112400f8f19068e18c422a80151f522a847fc8029002a007c4a6800b1c020b2c0d689f905ee2ae455a8ab700c6034a014cf7f0c6e1e3c329802906ce14441c181430dda16bc4a7901f029a09440a4853b0ee63ffc4478f871ee603643468e4f1cb100a60b786830671005655c800b00522a847fc802f204e007c209900b005a2f440058095129a00a45508005035a0b2c3f2848f01da13340179027078e007c2098f6b1c02402c4158e91173227e43c881470cc62ad455b821716d22dbc335867308e211342ca804b0e0214a405780a3042a06a438f85c116460c8c020888d139626045198a511382270c1ce86e509d21abc1ed87b30b56060404089171c9e0cdc3978015095209a41a4402d9efe11247b5854f1e5e2f442ba8e651c0209e40b180051d223c641a3863108aa18dc04a8217026a14441c181430dda0d14329814f04a20524298901f129e1c147c38f7301b21a347278e58803f00a4005803f093e03bc0c1801f0182184200fc2cb035a00fc350827713e6127c02687e5015e1eac3a0898f0772140431486dd012d00562a78f2f04f213d4318845506ce14441c1814302ca2a847fc89f91cb21a3406c8f731f0e05e41a28653029e09440a48531203e253c3828451003e3854065400b812a2f44415800b002a2dd402289611572030c32682e30a2600ec25581ed042a0134016403b89421314282401580161cfc04680151c2a203200ad00b082600ec7bf8f6b0a9e3cbc5e885751cca0254005808d02c6001474880151e320d1c3188455089218dc7d48aa11ff21e3c32983670a220e0c0a186ed0b5e253c80f814d04a2052429d87731ffe223c7c38f7301b21a347278e5880773dac2a78f2f17a215d47328095001602340b180051d22005478c83470c621154209894d1f52402c41582cb035a1cfc55083d705ee21c45cc8ab913f2298406f8d7b0cc601846c787a705c624b401d807711a60d9c2d38511204e02641c18e4f02190056014841300163ea48058bd110560b2c01f804d0b6a127c18f80ef002a3dfc5508ab9156e01840bb80c305c6030458080bb079e01b41ea40bb956e2ad455c894d0596233405d810703661842030c94d0f6a00e200ac94d10562a8417b887117322ae44fc80df048e24a43318014801703440058bd115722ad455b849501fe03ca005cf6b201600a47978bd10aea399439f8095000a3a44209893b0a9e00bc8138e1500c2002c78c83470c6211540818f7f089218dc5508ff91c9e0c0c288838302861bb41a28653029e09440a48531203e253c3828f871ee603643468e59101a0d6c4a08d7b1b1e13f4541835882072f44590893b091e034441582cb035a2a845cc8ab9156a03b41e389f90cc61134344810300e21342081c1a90ee2172c44685d703e62044407830708821672038c2e300e10186014848f01a22f4441582cb007e013418f80ef01da0f1c55c8ab700c211c402483d5100a01b2030c0050f71012630f81ed1252018402487bb085900be33d843480532aac04a8bd1005e1e340b88599204e402c4ac8f2f0aea399439f80051d22104c0818f190a9e00a423e817080533ea4022808d154227b46c781631ff223343d383471af618c401d809906ce271c288868d07061bac014410397a200bc5ba895910560b2c01f804d020611f40b84103808a27b455c80c30e6a0b8c255851303da128436a8069048d00be55c802f0a9e3c642098f6b02e21664813900b12b23cbc04a8bd10aea399400282cb035a1cfc7488e1500160d1c3188455020611f40b841039f522a847fc808d101a0d9c28883830286004c17b887113f2037c6bd8ab5156e21ec04c82e3125a01dc727810c80273dfc2248012811b0d6c3418940805f104c7b581710b32409c8058959012a2f444158005059606b4748803f005e127c2da831f011a0c7c2da849f007e104c0b88599201625645e8882b0596040c23e817082073ea455081091efe05dc3da8038811b38040c186a1135209e4727822b018e14441c181a308aa062c24f867308ea0d5c04681030221062e7d48aa11ff204247bf84490c6e1e3c329814f04a20524298901f129e16bc37680170d1a085c72c41778892393c7fc8095005e3dac813873f000a3a446c78941018e14441c181a308aa18dc3c78653029e09440a48531203e253c2d786ed002e1a3472c8e151019042617b8871173227e406f82470212198c3b44171800a1ee2022c9ed008900e655a8ab700720a720a3c0050f7105168058ff90826063a09ec23b0ca617ac0a7818904a227f40c541359c9e031a097c0c3070e1ba203dd027005101d60f684cd11fe1bdc0bb81ce80c72a847fc8ab7156a3dac79782791cca2f442ba8163000a3a4478c83470a9e18c422a8449129a104c7d480c3119a21ec6bd8d8f06721e9c09f83670ad61a341c180d9002e3dcc31d861902e2018a036c205093e1d044a68b2100f6175c3b880c305c6144c26683af03da241c07c832d05f602341b880b080c70b8c224894d0826402c04a8fa90c3216bc4a7901f029a09440a485310a76409c3b9858b1ffe223c7c38f7f0342018a035cfff203e1dcc0a6853b02920942022cab5156e21ea012c67b0322192c16e893b1642151c2eb83bd015a0b24022806d0e2e01d40358295004a0442092c0f9063a0234193410d97a215d47328f191cb2)) (q (ReplayFast.packedGroup 6 0x5f439f900b082600a402584491ed6409c2a78f191cca15d40b1834706ce14441c183a31e5e1eb43ee8f7f1c0214844e3868d1e46036408b81191ee63e1c0378379011a04f2025c2e302e624e441589ed16ea11cc39a848915722334255804b116207b416a81a9111a1f1204cc67b0571025604a8aaa812f2f3402b82e3098206b4042802902ae244a04ac099179a015c0d682e308ce2f2c04a81e7008e22c416080df132e202a04ac077204e2f3402b81ad05c6119c014808502e6130439f8e911e3239946bc835b17a215d40b183471c2a05f41b3851107060e8c5e58e010a42271c3468f23085e127404a8f6b0f0e065403d809b07a20b0438c8097039d026e7d480131ff22a8204ccbcd00ae06b4171846702e613041048787112a01ec4588365065e025e0f18864812b250c2ea82e3105627b45ba84730e6a2ae4466831b01ba171a047cf6b0cfa004a046cd790a421cfc74880eb12a9021e5e6888300ae0b8c0d685d508ce04b426481dd03ca03ea009d00b0826004a040d00b0826194c016407b879a0c4a03cc3c704d901c60b9807080ef01dc5e5801080ef19e40414075979a35e41ad8e1502fa393c72c4029835a00a2038c89505c60afa037cf7f08920402036c91117061f4c3ec8385040500464a1801080d70f2c31f8067979a015c171878710ad01960f781f105ea225a031cbcd035a0b8c02b846703ca0b1c1668bcd05c6015c31385d50d4e119c26481dd103612c443f406188921862026c4490c7500c61ab8030809712dc02689eb103500e60258038809f026c4118892809b12dc263806f0666163a025ca030f7501261d888ae808f250c5908532808b078c06d404385c603540ba4041818e055201dc3ad007500fe4f688cc806f3dfc7b98119006d00f63828189129e047a01dc03d01dd00de7c380a8806b253453d8729018a0a72010cff9004100ce18a8328804f4004013402d9ff2104c035402b91e6210c2dd4027a016195c8069021029a094444f8148804b27e40cd40218c760d14382814480232d64466400b81e207b2003c9f917322d7a002caab0016021c32580a7000a25341658021013a111c0038015040a0044019829d0e361772010c00b010e192c05382cb035a2ae404f86650042002c16e864b1572027c053800500c2030c28984cd0dee13c2010c7e50d4213340198066802b073c3088964800f002c325819115721ac404f8ab7156a2a84002894d05ba23144fc819b015629840618035014a172c0d487710656035a002caab001604e400a800b0c96064400282dd059606b4160824b0fde19cc33583c7091e001c04e808f088e10dc21c833706661314253846b06521a1c01981bf02221af403c815f0265001e005864b0322001416e82cb035a0b040dd800716ea2ae455a809f015a199401280210a8d00963f280250d41001e24783c70016192c00282dd059606b41608ab9013e009c0058005035a06ec16e82cb0582092c55c809f0cca064432580ad156a2a8424780d10a8e0ffc408880f060e001c0488703088203f43db81f300e9001e005809f0cca0f1c00282dd059606b4160824b0fde19cc335894b04e21674316802b0c96064435883170dee001c3d1402b8652011c268828b0351009e3f280af004b133401986f70e2d00560058191012a252c0d680d105ba0b2c00a80ff151624ec32583c7091e1d045ba878d13ce2d7c0ac8b89143a2e44090871107421df200acaa10016192c00282dd059606b4160824b004e123c04a800b000a06b43f7801516ea1e3455a80211572009200ac00b091e0f1c55c809f0d120052013c7e5099a00b455c86f70056009a016c1ad05961f94266848f078e192c55c809f0dee02bc015c0330651009e2478005035a0b2c3f2800b0fde19cc33586a1044a13443148401115e052c08840219022203c46b8306802b29ec0058005035a1fbc23c847d05ba0b2c160824b0056119c0df83370d020144194400b9556002c04a8bd1002a1e34010827b030e2ae455a8ab7095604bc2118795053a228408e8027040a09ec0c38ab9095604bc19a818d05e601bc11f8038804f2a0c0724021812a2f4400a882b0c9a258200ec2e30b8d005600585d5012a2f444158005059606b419a801515722a8455a8ab70ee20ea401082cb035a00743f28061025d00861d78027004204bc3ca80b2804f13340f6810b09a220dc07c83b107661934316862b071a0e3c1c982d70cc61e4417f80cd079e132c0e7843b00ca0b0a00ac00b0baa2f4441582cb035a0344247813701ee12cc076801515722ad455b8771019e009c5018a31147e0f540168b21060e1b2c135841d078500b63f28763099a04943eb402789660cd42ea861f0092013c0f64015800a11f43dc400b95563cbc04a8bd1105615d473280051d22402c0058e0104f2058c00a8b750f1a2a847fc8413005a3c642a7893b068e18c44f68a5515722ad455b821701861cd424a83671b1e14443d382e307061eb401b8bd116ea20ac39a84ab035a0b2c3f280ff004e08fc33284e702f611fa01bcfa90a0a23342628d7b094204fc37e868d00f500b65e8801516ea002c41581ad127627b455c8ab5156e030c39a80970956125407f88cd008500a61148070803f06b417180b7006d005604a8f6b17a215d4732800b1c0209e40b1900b1e5e001474884130a9e) (q (ReplayFast.packedGroup 6 0xe843c68bd112762a2c50e877c808b285c50e89b30909009e5e68019004e092c124800917960074239802f81d212dc0528288804f2f345e881ad12762f3c5e581210032093c0048b750e22299c4f68ab716be122455a81f517260b8c52682bd0db606942d4857b14ea24940cc823107ce1bbc4b887888013002455540158c9602940e48515002900265e58009004a00240038027204e11247bf8fa91ed63a442a78f2f1e3235e41ad8bcd1c2a05f41b38155068e18c422a86371c9e24841c18143011a16bc1bc81451541009e0038bcb00123ea45e780191af20d6c5e68e1502fa00bc5e88027007e093c348403f9ed63a441ad83670e120e0c0a1808d08923dfc2a78f2f1e3205541a3863108aa18dc2d78379009d00be5e682490496072427681ce804f11247bf8f6b000e153c7978e911e3235e41ad8bcd1c2a05f41b38155068e18c422a863720162f2c004842b1b1e3ea45e88e650e120e0c0a1808d0b5e0de40138bcb00122f3c46880071ed63a445e68d7906b638540be83670e120e0c0a1808d08923dfc2a78f2f1e3205541a3863108aa18dc7d485af06f200641278047073a1c2c28b804e804f38040d8873f04361f0402e823b01b217bc03889fd004d00260048bcb0e8a1d3c3a5829c804327e4435829d0e9e1922004c4b708923dfc7b580070a9e3cbc7488f191af20d6c0048e0106720d9c0aa83470c62115431b83c700322f3470a873f0a42271c727856b02620e0c1cc814301b21bb47b9806f06f22a84010824b005e008400c824b049219745e6402fa04e05145e682e3102602f4015402195423fe42248f7f000e3dac7488d7906b60024700833906ce38542908bcd0e7e271c2b5838302861bb42a78f2f1e3205541a3863108aa18dc7278131073203647b9806f06f23e1c0d682e3096e0f1c5e78bd11cca15d439b8955047617ac0c48fff02fe1dd40d3814d067e052429890270b4e249c014851506da10d403d8152801300245e680dd096e029400c824b049200845e58a5f179e0fac38184fc8043161c144400988923dfc7b580070a9e3cbc7488f191cca35e41ad8bcf17a215d40b183470c6211545e68e1502fa0d9c38483830286002481386ed1d222aac55080211f0e3dcc727810480132c845e68bcf17a20f1c00c824f1796011c28589c506460024023850311a21f6c5b984fe8013169c01784d7097a11bc49380290015001e0038bcb003a2f3c5e580070012006200ec943007d00265ba8bcd049e2aac4f68ab90e6a12ac23980dd179a17540d6801d0991001e00480190562002400c82a9103e2aac02a8009003230dc0038bcd0e7e2f2c5e7807f089213047d48f6b1af20d6c70a817d06ce055478c8e91068e1c241c183a308aa015c15482ad0542409c127900b010a00a42ea82a5066a1e1c2098193008a250c52f80930b621e841a040459036132441b83b5008e38042908e4f0219001e25d8bd10012006461b82a9055a0a845e68bcf049e2f2c52f8943008a001c094879110d600744418ab9053a18b402f86c9006d01160048479003212ec339866b05520a845e68057010a00a42ea8067124e0cd423386350992012441b400980122f2c5e78bcd00020cea00dc4510fee120400d86cd006f1c042668b2311b614a2004c037179601ac0228aa1179a00244a18bcd025227e43a980630959011601b80190d760c6424680dd09762f3417184ad008a012c0358bcb0251012e2e38627179a00240434045806e00645e680dd095a2f2c4a18b19179a06b435d805705c6012c2338045052501ae03580378d722f2c52f8bd1012a00da03fc94300fd02565e78bcb13f221ac14e874f0f9500de7b58e911e3235e41ad8bcd1c2a05f41b38155068e1c241c183a308aa2a847fc8055204e2f3c2098097179a015c1718e9106b638540be836702aa0d1c3848383074611547bf84490c6e2f442ba8e650e7e06b41e380dd012a0af47278e590d1a3c8c21780370a6e255439b85211c02079c20c40979f52393c72c868d032a004c5554095812e402a02ac0f700aa2f2c4a1807f93f2233202acbcb01ee00642c6807f15562f340e2805705c610542e784d7066a0ea417184c100aa082444a805714be169c33a894300f60fd41b2830f110611a43348114811b3dfc22486ec810301c401340778e7e15da038cf7f06e9012e2ea811b06620c8c02540079966001a00ccbcb00322f3c19d80011799012e414843e80332f3c5e68019179615f43a2886b0e9e0a72015c8b3065100665e681ad005200644ed864b014a0a0449c8bcb14be00ac5e5874f0e960a72015c84311e600ac45984e11216244c44a807113060a0c1df812b0ba6038a00ccaab00322f340d680950a9e3a4478c8e651af20d6c5e8857502c60d1c70a817d06ce14441c183a31e5e1eb43ee80771efe2f2c26b85c90ee202640148fa9089e18dc0258f6b02861bb42d783791542013e8058f7f1d223fe44a78081122a03643468e4f1cb1012e5e68029009500665558077204e2f340d680950a9e3a4478c8e651af20d6c5e8857502c60d1c70a817d06ce14441c183a31e5e1eb43ee893910562f2c52f82e30052012c04688d1008e2c8444b8aa1007227141918ff9011e3ea406e84b705820f1c02781f103de1334005851f042a18b400c408d979601dc5e88bcd012a3a4470a8d7906b6) (ReplayFast.packedGroup 6 0xbcf000200145e6400195562f2c0048025000e000c000808304ae095406e80108013001c00083cb129a000c0a88aa10c4e0c7c26c85b50a52159426c8627097218fc5e6802905c606b448d855b075e008c25785b7107a22bc29c80c880032f2c00380010cf20092000c007179e18245e6857d001e000c18f8007179a000433786670c1217fc30286070bee00340d6802900a6158c4898009112a12bc00581b4801f2dcc0038003179a00044a682e30cde199c1a686090bfe181c2fb8bcb035a00a4004800f0172063407a81ed12260ebc2ad84af00d216dc41e89ed019201f40ee88af078222c429781270bb1003e5e680290006001c171866f0cce18242ff86070bee2f2c44a800b001e0d345e680a1011619944c18c250b82186c08984c5107a0322007c1cf040a01442338787044a244c03489ed14062804009840680132f341718333079200243c385c10246003a009c091104d00461ab8368801f044c005c2c705b1001e5e58007004a000c5e6800f0612002a007cbcf000e2f2c010400b862a2f4416e800b006500362da85ca80171c5c1904007800e2f340008bce800f001c5e74009845e2f32003cbcd000e093c415857c800f000c550831f0892104c7fc80090a9e3cbc7488d7906b62f3470a817d06ce3dfc8058bcb0e7e06b47278e59124213e41c186310016000c55085b512762f345e580070e36297c171802915722ad455b88cd053a172c18381f5079e081420883af1086249c02c807b03c223fa005ce010a4204c41cc86eb0fba18dc0068fa9085600743c78d8f1ed6023c3298029002e409c04685c90362135c2d7894f005a24540b6830b1b4a368c43e815d02b624d4264800b0c5218ac25583bb0c8e2f7a006cbcd000616d40d683c7062a0c2425b8029124e240c050807b088609dc4c182cd058e174c2e089de800f2c845e588d100062a842da8bcd035a24ec1e38ab9001a1c44143876d101e175c17184b70a1e001a006caa1000616d455c85cb156e2ad418a8b21179623445e681ad063e24ec00685d7101e0c1c103870304e218b42a2890f01c200c2006cbcd0006122c5e588d10da206b418f8a5f03ea164c171850f00f100265e68003179606b40048bcd035a175400183510966122c1e3803b0282001a004c42b008602fc006834f0161001e493898280072f2c00380030675001e0018bcf00022f32001caab1e32001c7978e91179e0064004824d1af20d6c72780c70a220e0c3d68bcb002201d434680d91e46043c5e6873f1c2a402c0018013204e093c5e8869108263fe430685fd042a05a42a78041068e18c43ee85751cca30dc52f812913f200d46c78f6b091200a4026800f1ee6007c31280611c020d1428d83730ca600f2009c02504aa095c61b865d1799000e0048019002209345e5800317a200d2001c0111796009400c80090c1a001c2a78f2f1d223c646bc835b1c9e01041a38631179e0934063851107061eb43ee8f6b028601343138013073a000c7fc893b00222f442ba8e6504aa095c61b8bcb14be04a44fc825b008e363c324900b1c0206f4209801b01b23dcc30c83450ca600548138bcd1c2a009c39f802912aa08ec2f68705129e407c03987731ffe062428d8da510fa1d9401b40158cba2f32009c01900122f3c126801117a21c8c4448bcb0e16093c5cc80250b56005416a859d033a004c55a400380220064004824d17a22f3c1278bcb1632000c48883e7081e2e0c388816702d6222403685a08007001c00c8009179e00445e58002802b037400a40038c4e09345e8824f0c06183c3068003142600aa001c121163224ec1ce8267071610fc5368c7314ca24345688a7b080a190436c80910006133416d8bcd09521adc47d402b97a22e6401586af05aa0ba41db80df01ba27e4159402b8e16098a013cbcd1c2a01da00fc93b00ca00562568bcc802300640048603179600445e68c3705c6008c0d6802901ba007c09d8715095a170411282cd08ce044c02883c9052500260048bcb0e8a1d2c3a7829c802707d43a240099556004c004801512762f2c00c824f179e00745e68b7505520a5415689ed011211c423c8ab70e6a2ae455a8029098e07d4255898304c207b4352805b0d4205ec073401580262f2c004867b0039004e55580071ed63a446bc835b003200fc72780c7179a38540be89210706050c2a78f2f1e3201041a3863108aa092c1248015204e0024154829505422f2c5508ff900263ea41e3802f08e200e43dd802b02c20614013403f95562f347bf8449000e3dac7488d7906b638540be83670e120e0c0a186ed1e323cbc2a78bcf17a215d47328163068e18c422a8637002a409c8058aa11ff2104c1a28653029e09440a48531203e253c0378f7301b21a347278e58804f02d43f340158012006401382490542092c1548014804f2aac5e6900b1efe11240038f6b1d2235e41ad8e1502fa0d9c384838302861bb42a78f2f1e322f3c5e885751cca058c1a3863108aa18dc004867b1f5216bc1bc8bcb07fa363c00c824f0e7e06c401f8e4f0d22396410d868d0ada036439b891512aa27f411d808080132f340d68009004e279c0038bcf16ea2f2c3888019049e1e3400e812112762d7c5e88b91171230cc1d080dd008a279c00c824f179e2dd45af8007179604845c887111712))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808080800a0000000400000000000000000a000a000000810200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808080800a0000000400000000000000000a000a000000810200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808080800a0000000400000000000000000a000a000000810200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 59, 85, 87, 101, 103, 174, 205, 207, 219, 227, 235, 243, 250] 0x40808080800a0000000400000000000000000a000a000000810200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)

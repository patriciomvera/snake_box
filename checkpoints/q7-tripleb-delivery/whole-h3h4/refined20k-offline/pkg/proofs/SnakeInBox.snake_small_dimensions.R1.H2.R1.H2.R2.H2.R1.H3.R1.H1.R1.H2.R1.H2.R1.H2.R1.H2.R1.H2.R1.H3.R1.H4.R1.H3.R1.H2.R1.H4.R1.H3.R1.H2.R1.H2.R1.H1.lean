import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10e1d9)) (.fork (leaf 0x15224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde14427847) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x122814)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021c434851) (leaf 0xea5cd252)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3546689d)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xdd5b324a)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x12e8ac)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x124818)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xf25dd256)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2744a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc024e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc7d8830e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x130830)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d459835) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f899) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x123816)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644b889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11a804)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x1da2f45688d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xee5d53a8)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c237c6789f)) (.fork (leaf 0x16625449883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1de39c578a7)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe05b9370)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422744a88d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc4581300)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12f82e)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e638c698b3)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12589a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x12d82a)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1a233c668cb)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc6250)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4b88f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xcbd9031e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1422741081d)) (.fork (leaf 0x1762d459833) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x20220430841) (leaf 0x1035ff3fc)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1922a444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x10f1b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4e891) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd1d9c244)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x110197) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622b45288d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12a8a4)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2ec4f89b)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2b452825) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xdf5b736c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x640a813024043084)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0xfbdf025c)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 13 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c440871)) (.fork (leaf 0x16e29c4b837) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd8daa248)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb9d6c236)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e470881)) (.fork (leaf 0x1de2c45788f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xf45e1258)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da394668c5)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1288a0)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc9d8c240)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2022043f87d) (leaf 0x1025fd3f8)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 64 [63, 62, 128] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f636c6989b)) (.fork (leaf 0x19a2744688b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844f891) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xd55a3246)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b22644a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb5d64234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17e2ec578ab)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe25bd24e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744681d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xc658523e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0xff5f725e)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdc5b124a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17627c4d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11d88a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x5602c)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xf85e925a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x138840))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762b4558a3) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x129822)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcdd94242)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc59893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x105603262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be3746d8cb)) (.fork (leaf 0x15226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd0d9a244)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da2b45588d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xeb5cf252)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x12681c)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11e80c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0xfb5ef25c)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2744680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214426811) (leaf 0xde1ac33863)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd7da8248)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2fc588af) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x12c8a8)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xe45c124e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239454869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x120810)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x101dfc260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2444688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2cc52835) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63d4798b3)) (.fork (leaf 0x14227c4c821) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd45a1246)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1422644a889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb4d62234)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12b826)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16626c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1622bc568ab)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe0dba372)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422744a81d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x106a0b) (leaf 0xfedf625e)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e638c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdbdb024a)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbdd742e6)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x7)) (.fork (leaf 0x1de2bc5582f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xf75e725a)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1b235c6a8d3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15e2b45588b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc8250)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2844f88f) (leaf 0x140850))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x121892)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d459893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x131832)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63746d89b)) (.fork (leaf 0x13623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba15426845)) (.fork (leaf 0x1722d4598a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844f89d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd259d338)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239452865)) (.fork (leaf 0x13225c4a889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb2d5e2ba)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1da2c45688d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xed5d3254)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da394568a5)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689510))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdfdb836e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17a2744d895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578ad) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0xfc5f13e0)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63cc69873)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xd9dac248)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d893) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbbd702de)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c460881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0xf55e3258)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2744a815) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1de39c678c7)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5250)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xcad8e240)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x150870))) (.fork (.fork (leaf 0x2022043f861) (leaf 0x102dfe3fa)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 64 [63, 48, 128] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f636c6589b)) (.fork (leaf 0x15a2744888d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1822844e899) (leaf 0x142854))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd5da4346)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b22844c889) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb6d66234)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xf15db256)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe37a)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2544681d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758723e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0xffdf83ee)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746689d)) (.fork (leaf 0x16224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xdcdb224a)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0x5d03a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xf95eb25a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1f63cc6d8d3)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1762bc558a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe95cb252)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xced96242)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x105e04406)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62ec598a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de39c5786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd619431843) (leaf 0x122894)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16e27c4b817) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15a2ac5288d) (leaf 0x148860))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeadce252)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822e45b899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xdd5b3364)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc157b2f4)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x2102202402803004)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xfadee25c)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2cc53897) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844e891) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x124898)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2744d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb8569236)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc5382f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x12c828)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239464869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1308b0)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0x13a2444688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2d459835) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c22844f899) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x123896)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644b889) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4561234)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeedd63aa)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16625c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2844e895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc4d82302)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc56831) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0xfe5f525e)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x1c62cc51883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdb5af24a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de39c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbd5732e4)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x85)) (.fork (leaf 0x1de2bc5588f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12d8aa)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1be36c678cb)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xe75c738c)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17e2844f897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x121812)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0xea1941a825)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x103e003fe)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6585b)) (.fork (leaf 0x11e23445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20230440841)) (.fork (leaf 0x1161b3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1822844f89d) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd1d9c336)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x115197) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xecdd2254)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1f636c5d89b)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0xdfdb824c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422744d895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc568a9) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0xfbdf03de)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 13 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x16629451883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd95ab248)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3a473867)) (.fork (leaf 0x13e2744d81b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xba56d236)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14b866))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0xf4de2258)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8d9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13783e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xe5dc4250)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xca58d240)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2022043f879) (leaf 0x102dfe260)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c6985b)) (.fork (leaf 0x19a2b44688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426849) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c48821) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd5da4246)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1722844c889) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb6565234)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xf0dda256)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1458da))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe2dbe24e)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc6d8623e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0xff5f73ec)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23746a89d)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdc5b1360)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b627c4d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbf57723a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x5b036)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xf8dea25a)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1298a2)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xce595242)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x105e04262)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3746d85b)) (.fork (leaf 0x19226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722d41c835)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd159b244)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x10d197) (leaf 0x139842))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb155b2b4)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x12a824)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14227c4e89b)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858))) (.fork (.fork (leaf 0x107169) (leaf 0xdedb624c)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e88c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x2402803004003004)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef3dc)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14227448821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd85a9248)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4e89b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb956b236)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2c45782f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba354668c5)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x128820)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x120890)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0xea1541a815)) (.fork (leaf 0x16e2d459893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1025fd260)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b634c6585b)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba16c2a853)) (.fork (leaf 0x16a2cc4a835) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f63d479873)) (.fork (leaf 0x1822844f891) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd4da2246)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1722644a889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb5563234)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12b8a6)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x17a2ec568ab)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12781e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11f88e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x12222408809)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0xfedf63ea)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e634c59873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdbdb035e)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62744d81b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11d80a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x87)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xea1942a835) (leaf 0xf7de825a)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ba36c6a8d3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2b45582b) (leaf 0x14785e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc838e)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xcd593242)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xee19c1b827)) (.fork (leaf 0x1762dc598a3) (leaf 0x151872))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1318b2)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63746d85b)) (.fork (leaf 0x19623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14227c4e821) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd2d9e33a)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1422644b889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb355f2bc)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10ea1b)) (.fork (leaf 0x17a2b45288d) (leaf 0x149862))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeddd4254)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x12e25449883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3945a8a5)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xe05b924c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744d81d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc3d802fe)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc56891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xfcdf225c)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63cc59873)) (.fork (leaf 0x16629c51883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x12581a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xbc5712e0)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x20238460881)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xf5de4258)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x202384688a1)) (.fork (leaf 0x13e2644b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5388)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4d897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcb58f240)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2022043f841) (leaf 0x1035ff260)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f636c6585b)) (.fork (leaf 0x19a2744888d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844e899) (leaf 0x1428d4))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd65a5348)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22e44c889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11b806)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xf1ddc256)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe35bf24e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744a81d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc758730c)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xdcdb2362)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc05792f0)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x6a054)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12e82c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1d239c728e3)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xe9dcc252)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xce19431823) (leaf 0xcf597242)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x13224444809) (leaf 0x106605262)) (leaf 0x3b03e0700d91ac3204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 5 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2224bc6db129e225224ac16f1379110e22189be82d705ac4de44938f321804257845689231a8c339448f937617ec4b7862c891b1e5c19144878bf627021efc38507bd05d60ba89bc890b0be41ab437586e60dd42de448386ce17cc29d853488f327042f9847392aa24ea238c5570b7911b6073817488d30a7414c833888ab15c421f44538012261c47d896b134911463a68a6d0ea1113e4e0894114fa24f2225c87f11020c8a224c75d0eae0d12223c96d138111063ee8440888b20bc41389cc88870a143df84418fc20d1221fc557110214d221ec5c714a2170221dca070c3110e636c88cf112d10864dd813913ee04d2142c9bf0f760a143df440f8782103611c82350631102e10882170671102671a8e44873f0e7c6494407873e3242202c39f191d100e1cf8c8c88030e7c645438987122eba1ffc38917590ff61c48baa87f70e245d443f987122e9a1c7c38f17410fde1c78b9e87eb0e3c5ce43f3871e2e6a1f8c38f17310e4e1c98b8487df0e4c5c143ed87262e021f5c39316fd0fa61c98b7c87cb002c5ba43e187422caa1eec3a116510f6e1d08b2687b30e8459243d7831a2c221cdc39b15f10f2e1cd8af6873b0e7457543a3873a2ba21c8cadb07460e4456643c987462b221e3c9b7090902864d880a0806326c401843c592aa11ac30c43c392da1bbc45e43c185920ada1ddc24306310ee62a885c4875b145c28c89cc87571b5c467889887531b5c4678706874f32943788ca6873f321c0008c88804b07d401281fc873326e42cd8a310b310e5e5808b0300b311b402c89be80bf120c02f89ba87272de41b38b7a871f2e542ae8b96871b2ec45d9838b8aee26e21c4cba306fe2e920cfcb6916ce27c45a2400b80162d5c5b2400b874e067c1d08b2d072a2c7c1cf8b0f07362bfc1c6838b071e0e4c1cb83890016390c7208a8e8017002c54e438987122aaa1cbc39715690e4e1c98ac2871f0e3c569438b87162b8a1c6c39915e1067e1d08395031a0e6c1ce8b4116862cc45958b1b163a2c4c5858af915d60ea41c8838d15962b345638abb033e2ae21d4cadb09ee2b5a1d3c3a1072a06345a98b55168a0e9459e8b2b163a2c2458089e516050e965a28b2f13de2cc21d1c3a3156e0d1c55c43a3871a2aea1d0cb2106fa2c8a1cac18d073e2c320c6c3a107460e541c8838d15ba2b7c56b8acb159a2b1c55d818d15710e8e1ce8aec87430e6c57d439f873e0e741cc8aee873f0e6c57e439d95ca000c573439b95e60d3457a439987160e54570438b871e0e2c568438f87260e3c5604393872e0e4c5594397872e0e647208e3f15190e660058a9a872f0e24554439587160e44567438b871e0e2c55f438f87260e3c558439387260e5471f8e3d15150e560058a9887270e24553439187160e3455e438b871e0e2c557438f871e0e4471e8e3b15110e460058a96871f0e24552438d87162ab41c6838f1c7238dc542438f80162a4a1c6c38915410e2e1c5838d1c7638e4543438d80162a521c5caa3071326d454f400b93622a42004c009145e002a1c3c009145a002a1c2c0091456002a1c1c0091452002a1c0c009143e002a003c0091416002a002c00513ba001a1bfc00513b6001a1bec00513b2001a001c00513ae001a000c00113aa000a1b3c00113a6000a1a6c00113a2000a1a3c001139e000a1a2c9b71366272219cc9b51362271a191c9b3136e271218cc9b1136a270a18bc00b135e002218ac00b135a0022189c00b13560022188c00b13520022185c00b134e0022184c9a100150c1e4cf800a8603265c00542fb932a002a17ac97d00150bce435800a85e321a400542ef8e0a001a16cc703000d0b5e380800685131bfc00342858dfa001a141c6fb000d09de37c800684e71bdc00342718dea001a12dc6f3000d09462b58006849f159c003424d8aca001a125c561000d09262af8006848f14cc00142418a62000a11ec52f000508ee2958002846f127c003422f893a001a111c499000d081624b80068407125400341ed8926001a0f4c491000d079e247800683c3123400341df88aa000a0eec4530005076e228800283b3113c00141d38896001a0e4c449000d06d62238006835f111400341ad8886001a0d5c441000d06a621f8006834f10f400341a58876001a0d0c439000d067e2068002831b102c001418b800e10240024187800e101c0024121800e1014002411f800e100c0024115800e10040024113800e0ffc002410f80060ff4000410980060fec000410780060fe4000410580060fdc000410380060fd4000410180060fcc00040fb87c2002207cc3dd001103d61c0800881db0bd400440e585de002206dc1e10009033e0ef80048197077400240c383b6001205ac1d9000902ce0d78000816306b400040af8356000204bc1a9000102560d280008127067c004409181660012047c0b100090206057800480db025c000406b812a0002034c0930001019e048800080cb023c000406380da0012030c06b0009011e0348004808b019c002404380ca0012020c063000900fe0308004807b01040024025807e0012011c03d000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xfb41ce8b7116ce143c5b4439d96ae0e72342cd470d0a352235ac9bd0d0e1ad242ac9c112de17ec399484b8d0611ac2734849884615aa41ac98d0569174e5f085d317c520861828318903b00241f343b98b960ee23fcc43d0ec2173c1a247f38fe61fe44e6480190022b621cec39d16bd1fae3f58e088feb1fac7034397872e2c12293c52716291bf60a0813f0672070437e81fc847301ec07982388fc7049c4f9812a8fa333d410c8cf684730d3411c87d08d5f30bc31f8c308d53351c3f18d488c6331b40cc8c6a8c5b30f461f8c2f1862308c5048c1a8a9333d43af8cf689df1fd44e644cb8c5a26ea208c2b513da0afa1f7c6a30cdd0f96260866e87bb07f44ef81f887af26fc11582c904cd0aee11582ba874b0f443ef42e3937604f409b42c385860b8c15f41998d5226f40cc86af13750e862ad85bc872b0d1c20843938a9226e21c7c9bb0aa618ec31843898f0a1e04191418d85360a5c4e5400b87de20741c4838f07362e4c1c983dd07ae002c0c6839507422dd45bb83a507ca2cc45b484cb16050f965848b1d07ca2cc45b484ef16250f965958b1916522cfc5a78b5716c10f5e1eb8b3907ca067c5a543dd87ca067c1ee8b4f16c6002c5bb481d871a2ef21f7cbbf179d0f6e1c68bba87370fbc1ed839d16c60e6c1ee8b5087b72dcc1ce8b5716bd0e761cd8b4d16960e941c88b3487370e441eb8b3a87230f6c40e882107360e74400839090430e5c583481d8a4e2c5a400cad5086e2b5a3ffcc79000e31ea3fdccb3000a32d23f8cd7710ca35e23f7c9b91bb223c46ed47eb9c0a1cb470147e79c4a0e1c71343e19c5a002471743dd87ae2cfc1f08527072a2c6a1ebc3dd0fce0e5c1eb47e78a4e2c623efc1311375055e61781571861149e588805f162514865b38b690a4e14841a247db99de340c6828cf519ee33a45098ce08faf26ec2ad869d091d1f4602780488f9f26fc11681b704cd1f3620b84e28f8f0d143e1c37d06711eee0e881b08f7327043c187208f6f10742ce47af8aa2170a3d6c001037206c2327c2d30592193c27347ab85b20a0c44b44a5894a105c20847a98f16118422b47a789e6139a3d1c55d00be18a409847a18e521e7625184a506451e6e233834d0f1611bc2af477f84e6096c3b347798b821d840e983448ecf26fc3b38a790f811dc644c8a6b11351dae0f6822f09f51d9e3dc89be8ec316f412585c08eb708a410f83388eb31aac2aa85bc8eaf26ec1e887470a4b26ec292875180b60ce23a3c9bb014e1b0a39dcd471a92176c3fd89be8e67270449c8a7912810eee11f83ba827304e44dd47318d4613e2061c28b01860a422cbc59713711cb64a989c08e5313f40f387258a120d1237ec13d027e050c19c821b0dfa272a391c0e901d60c62390c94f10e6250a382c0b506711c0e1af836313951c061d88143024d1bfe05581308dfb0d7c10e81fc8df703ac02446f980e201d418c46f7937e1b6c41687830deb253c36246f3937e1efc53587c083cf13f40f384f88dd3102c0fb46c58f7626fa361c13f026d149609881350122148e0a083388a3f148c29289cc8a3b234446688cb119e0d1428e851f13991b066dd88d31b791afe3fb87fd06891af609289e102511aee23084e28bc3177c2f089cc8d73023c19c448d8f32123235ac9bd0af2180c33846b38e1e0c8a356ce0b07a63832339c9bd0d0e19ca320c3710c811a9e2e28a370b851a864de869f0bf619d234ac6870ce11a163f887eb068919ce4de8573094e1a8c278465f876e097a32bc8d511b22732329c50708ce13944df84a90b65193e23389be8b3f21742cf464d97ce2fea325cc2f028a30c2324c57108e11916285850d0aed190e42d88248c83075c10746379472140a319c6cd0f8118964de85730cf1188e3e189be8c43240c2f8423b83b608ec191461f8dde23fc24c44f793761aac23d860109ed14de4dc85cb0ae214dc2cc461d8dde23fc464416d82da26f230dc3af0251183e4608a6d118918362bc85f98a7a14d22cfc6b10b3d175e3b885d68be30d4451083548bdb25b422588c08bcf37b41c18dee88db1a1c349846d137a1796501816c893707b424d45db9a8e0a7c6a445d99b7636f446e88df0689175e28688708b7324f453289428b670ae450b82b48b5f346469745699b060e046c2454d9c1e16ba28cc54d0a32230a2b3c6e50689133626684d30ad2159a294c5291c3116be2948e168b53233446589cc8b4b12a427244838ae2155c241459f930e26922bbc96b12ca27322b6c56909fd05be4de816f13fe05aa2b5c687094e13922b4ca370a01159e26684d309fd15964c4896b0d4e2692126c9b90b2e09342ca454d8a9a26e22b1c8bf1506230a28cc51913711586432843509bd13de27b89ba8abf128c22b454d84a2093c2c9453f8a860d12299c459064514c62b986970b9a1712297c5cd0ba2273219ecdbb067a36f2296c90706a114ae3a98a3b0ea114a670983851c29146e2ad88bc8a330924125859289bb10d426e45178c0a180c1914515889624e227bc96f0ab618b2264c795099113c63398a650cf1137e27c8a4709f5137635184a709f1136e30085ff0645136634384a709c5135650d82b6899f12bc27144c98f260c8a263c5bd14aa16fa24fc4e3148e1382236c9bd0d2611b224ec9b90b2a29542c9449b85de0d1224cc74b14e2) (ReplayFast.packedGroup 6 0x254443649a193ce09924cfc9bb026e27a409c499d8e5a21b24bdc07712f5266e368845c93330d4c4fd835a90430c0c410499792de26ea4cac193033a272a4c9c6990cfa13c24c8c1b7116d263e0ea88b693171a7c4dd4985837622da4bfc05704bd1b0e02e804b0d8525f64dd80a5028e04ca4bdc02b0182009a4bbc87b10fa0c8a419c83305ba26fa488cd531aaa176c69d8d1d1a4d06f60dd81bd121326fc41686c4920f26f42b986810ced24166ce8db08807364c6b784029207352c6ae48eb9a4634f2472cd231a6d238e67d8d1091bf0e9c672486799a233923fdccd119d518c631887fa907b30d46254801986a31423ffc3f9183d1fbe6048c1e8fd7302461243f187e22fea1c6c38d17b51f9e5e28bda8f8f0e345ea4795978a2f5239dc40112223532200c401121234e2200c401120e3492200c3f3120a344a1f9c3cb120633f21e5c3a70ffe339a1d3c3a707960fcc2008c9c874f0e9c66943cb8c1a0f2c4758c628c1b175c4728c4c8baf157c4718c368abf0fe446f8c2087f30fe44008c0a87f30fc43f78bfc87e30fa41fc8be887d30e341f88bd6871b0fa41c68bc6809b20f41c085d680930d34038804d01fe0122114c2290eca1dbc10f87c689171e5422f834d0bea11f42af448986ce21f4301860c87ff219c24543d593221222051c3d501450e461c883fe87470e445ad83a30fce2dba1f4c39107d21cec5ae45e78bce1faa48dc5e71235245e48b891a92e736e46e449699b6e37224b3cdb91b8d25866db8dc692bf36646d4495b9b32369a4accd67080d254e6a28d589287350c6ac49419a8a355a49fcd431aad24f668c8d309273346c697493799e2341a49accf31a0d24ce6798d08925f0ff466e439f98ae0e7a496cc59073d24ae6168c40925330ac6204925985a310a491cc031829002e0058bf287ff2d6c1f4439187fe0e4459b43ff96662d221f0ce1d07c10fde70d83e087b7387471043c99c3638821cdc39b17b9002e1cd800b17bd0e761e48bc88737248c1ed83ff07ee0e741cd8b9092470f245e6491f87922f2a1f0ce1f07c114a670885288fd738043f5491b9bfe1faa3facdfd0fe924666fd87f48bcf375c2f349179baa179a382cdd30e091fc66e887048a4f373429344079aea101a202cd73080915a66b885690fe235f22b4c5691b11244669a89099a42241e687890599f2240e67187ff874e333a1fecca307f90fee65083fa87eb327c1fa47fb99360fca1d3c4010ffe1fec64c83a719511fee3fd8cb68fff3304661439f98d20e7a1f5cc6707d50f6663283d88c6331841e5440191d610043ff8c5f0c6231ba3ffc7ff18f923ae62488e59866238e60e88df980e20065fc87ef97ca0fe65e983f1871a2f0a1f4cb6d07450e363f3838d07f20fc45c58b6b07d10e361c68bb48fcf2d6439dcb33168d0e5e563839688132b141cb43e188120f843f38e2a87c30f84719440988121cec3f38e288e770f8471845e78bce37ac3f78de08bcf179c6fa47058e0a37a43f78dde8e0b179c6f945278a4e379c3f78ddc8a4f179c6f84407880e1fc46c044078ad23632202c4050fe235fa202c5691b15100e20187f11af5100e2b48d8687fb0ff420183a71961100e3fd8cbe87fb330466543fb87f60ff41d38cae87fb1fec65e43fb998233221fac3f507f60e9c65643fb8ff632ea1faccc1198d0fce1f983f5074e32aa1fac7fb19710fce6608cc4873f0e7c1f9863118ed0fce3ff8c8487d7101c1f5863118e90fae3ff8c8287b310141ec863118e50f663ff8c808797100c1e5863118e10f2e3ff8c7e87930f241fe839d171e0fd21e4c38d17710e8e1d183fb07e60fac5c643a3871a2eda1cbc3d90a4e0e5c1e583a307922002363cde3120237920d8c00103fa009438281b08ca7194c24f418182fa06043e689b881330d9c05d80a9013113be6a38d490e7613ba22ec0010e261bac3634457869a117422b47af8b961eba46ec9bd0d460f923ddc0010f751ede168864e8f5326e42e787b68e430d343d444a5868e12922fcc3670bf11bee1a6805d00911b0e1a686fa8d771c844e0451f93760294361451d9196233428f851c8b3f12b435d40098012167a2b2c34d0abd124e1a6849288ab00242b2413193760ccc19b8130875300141d4443f86ce10fa1f3c36708a90bae1bb800905d60f9a1f1c4e5147e13aa0b8c9bd02da27e40b84387859e0e1c1b183e28d6f1ac4004890510c62692241c881090513c627889bc80df0df403746358c6a26ea317c62f1375001e00386b68b3b16744dc425f84be26fa46cc0010d8d23561c18908870b0e144bf4707800a1c1a42cc38707c519d633a89bc8ce319c44de44a186fa12823e0c7c1137d1ef63de89be88a7216422948b7800206c21e3c05f078d1efe3df89be889b000c22648b586ce026212ec25d137d098613089be84c7098c4df426784ce26fa17bc38105ed099613289be8adf0dfc2b748b3869a0122013c347004d02de1bf80b68a6b0d9c29a4133826626ea09ac1351375068e00381a2826f04dc4dd45998b3226e22c9c5931371166e2cd89b88b2b16544dc48b1870e2662452c93d138122264a089c0910b00244d248839272270233bc677137921c64a189c090df24fc4e0486d92762702435c171137905ce0b989bc90d30d3422b46798cf226f2430c66f13790fb600483e6873b))) (q (ReplayFast.packedGroup 6 0x67a361c4bd0af610c4361425d937e097450a825e892313042484b1b86fe0d1256ec9bf12aa1b7256dc9bf15821ef2538c4a70cf11b1e3638adb15ba341468b8cff14e129763638a5c92b32b6c4ac440395ba2b6c20145278d8e149a2b4cadb0ad1247e204891e8c632a1431843a788122a141cb83a719d50fd654283f48baf10241cb85d718a10fee54283fa925f2a14497439d88120e721c6c39708120e321cdc40907350f2e2048a85072e0f2a46fc39708122a1446f47ff88120e5c3ff455f88120e5c2af4401872e2a14204840087e70e5c2048a8507e634423e3c39708121f1a306c409072e183258cc3970812175c62543f188120e5c1f843e988120e5c1f4419f88120e5c0cf43f988120e5c1fc8c249247002c49149178d8e245a2f3c6c70bcd246e363891a8e0b1b1c38247f18d8e1fc24afcadd12bd256e56e895a880b2b6c202440795b635a42034b1795ba365258acadd1b2d12b625684b10645211e42388b0962702ac45a40bd86320eec0ea828a817302e405e831887df0fbc4de4b11937a0d840b6835300f601f44104b0f818a031c18c4aff8c9630f23d4c11f08521ca232ac9b90f5210742e78afe8ca319543288344961b0b9c15a4b0b868a26a437288c29613109c17b89ca960f24041a84a958dd62a52533c7bd14ce1efa582c7890f160c8a581c96f155f253c5574b019372167457fca4d0b2d08a667a822919ed2bf61bd80c106a12b0e4188ac295f700ac4e94af9886a23fc3a442a783321aac09a42a185420a9c4e54af7842e00b40fd4af58bf626ea15dc2cd05752bce4de817d02e12bc65b4850f16cd2bbe59784ab16612bb64df8d1f0bb60e8a52bc9a910e6183a350c3930a8e04aa337c9bd0bf626f4350869f14ae19ba575c8731352226a574c97715ae0c8a573c9bd017e06540b94ae58db20d1256cc9b9082e1a3c2ca4a5b872e10241f485d30c9928961a98a2506a9109e1098215139510562138415072905d60ca81748c5f14a448c854d15b1132e3178a5b09952b8e30786ef0b5223ec45e4ae18e121c341914adf85a2135626a82b895af253c3688894801710245df8ad700152b766c788791b2110265c3839317110e5e4dc8397084a102256dcd6d05ba35aa56cce2307c12b5e1ce839a95ab0dc41ae4ad3897e10bc36140378ba62f02014c0370052009a568c2e105812b3e25f842f0729144e28988c4959b0b341604acb897612fc1914ac98a1206bc2744a238a12107c5118a3d947a1392563c50b0a1a2732562c50708ea140a36ec9bf0dba2b0e23586c4958328fc3114abf85ae0a0c3de4abd868a10ac3944abb8a0e11d427f4035805200d40134ab986e60d7255bc47b0ac92ad637788c8908b26e4477854709390b7616e8845137d2ace24084de9563172c2a885be8a2709dc45e45118a2614444e64a8d954e2a32208c2e70821171e4a789be8a9f172c2a785c694e334546968d3f14e118d631a89ba955f21cc452463592de18d2556c9010e9929e64de819514f12aae2e58344955317342e0433d9b86371419e8dab1b5d1b2636488d8954f080c0f084fa8747349c1c8cd3b1a9d067e1c8819f07452a9666a8ce895471504550c68f07892a7e6a382ab1a912a762a888c504a2171254dc3c907ed2a3e1d0855b151d2a666028c0c8d7f351c35f8d48952f07b40f087be846f08dc10287be8447188c11186c4952b1b3446c40fd81fa03fc18c40f381e203cc18c4a938a760c8a548c6db113d2a3e0d385c494e3254c48889591ac6256c2028a70951b1dac3df4635937618ec31a4a8b8a6a0c8a544c34508821b8c3ec4a879a7e354a542cc95038e325a53cc0bf02d529de16682b6835b16540d6859a94eb02dc19c4a7192c2365c52e8a6b9b4629866d98dc294bb245c3f8852912320f242a683f694b3151c2c94a4f8c7a0d12522c5710aea0c8a51dcc0d184528be231886894170dcc505461f886a187a20dc41b064528b642f8481086a13e2515c45f10d128a644a824f1139289e2818a4309f9288e20f850909d1287e283847709fd287623e8868943321042118a1788d61a3c2714a0b817e0d42503c0bf06f60d420bdc9bd02f6063c43549e58d0e27923b6c1c9035e13923b4c76d0ed22732502c50708ca139a500c9b90a8e23c444d464f85a2141c32749fb8d0218924fcc90106a9071e36e81c7137d27de41588390b511b4e369845c8357226c4d481ab036a164a4f8c13313ea04d24f7c32313c20e5231ac5530c6927b634089e58ae619ea0e1c9bf03860a6413349e3818a031c1dd47a788c21e9c2b2467590c2295c33a441988320e52052c9bb027e02944cf49e18afe15f419149df8a3a26a420e83e293bb017c27c49db939a16a447388988dbf1b2c36f88d891f323e42e885c093b306540bb47798e921d34138877893af15ec2bc83228b1316242c6889493ab10f42e885cd0aed08be1178237000d1b0e20d839480e7090c03986c293a707dc50781fa93a326ec0a0805b0265273e2bc85f89393119c28384e6938f130441884670a0e1a1c27349c5868a112437287529387226c1448894936f21d443b8322936b1b3c46c49b386c226624cdc875133526c61e9888281bb03740708468935f03f404c49ad82fa01e4073817693570c6439180989353233c4688344934f11bc22b49a5817e26e41c586949347) (q (ReplayFast.packedGroup 6 0x220a54ccc3d0c5a1abc54c4c4d876e048a5c6c72d12a2048a216c42d1719312e1b283610ee127ae4de8ae713d629e25cec71517392e0e21a86a30ec129fe67a876f19ed292e3258c38912715cc4dc459b86ca0d8444941ad835a2e0c2cd4a2d8d5628b24fdc71508661d2245fc8bd14fe22fa483c5e3137a1a744838a4b13f531263608dc0946b28d42cd4c43872621cc24b4c418cfa1a244e64c3f885a173c2e04443888626fa4f6c98d0bde27b2094c13f02512d265c384e1098a2d2261bc47d09f12f9e349819902e52d26349886a88872d242214a8b885e2f5a3eec9bf0fba2f9a2aac103020e15c429e8555151517e643e85f8986b263459e4bef828604f44e54be38be617d41914be1833221aa572c5cb0add14d62ac853494632b9451889c8962b31743498c5a87372c541cd89fd17b10e6e1cd8bee93fb2f845f189fd17a130ce68682451a1510662588418951725dc5454c2d8a8e1b6c615c893184b29fc44a4c218e5a253c1314c1f92020d4260ec0e9061e2c4a60ac90106e223124c5c19902ee05bc073898a839b073445b4c0b86c206e40fa4a69912e29a444d4c09897212f41914c0788c221a2023c81f056d011619c852300aa00fe0228047007e01ba5fec2c9038a00925eec22b05ce2f722f2c199086a170224ac9bd0bca12525fdc2d30f7d2fe621a8bd693b3039c4ec4bf3894e19ea5f8cd4f1aa21aa469988e497d326e42e585430b352f9e36c8ada97cb0b3c4e54bdf937a05f403c816c97bb0b2415f4bdb883a13925ebc6ab07412f5603c8ade95cb119c28384e89413253c4d48aeb1682150c572430d861a0c3c5ca49e790be2aca071c12913ce04aa06fc0df01c611a2495c9bf04ca279c13348618d3e2182492c92b124a30bc6188c271836282460c4bd392a222525e7c82d0f062092101c4e50406138a5e6c8ff0c912f2e008801507760744173828a94c727044368a6310e1257e4c6816c82eb26f405f8174835307240d4850092b726fc0c689cb076209824acc95912bd101e203895e87eb101c4ad43d987b20fd258ac39b17e1257e58a895e97932c546d243fd8ad2352c6b043fb87f62a141fe8cde97370fec66d4b1787f633622b4c569162d10166b28404972b01ec5cd46938d2626e25bec11517292dae3708b7c96cf270407b8b2e95a70c644108b6692ff05f403c80bf13b101a64df83b712fd0196034806494e326f43518a70952b15d456947a9822a1ea2384c70915290af617382bc955f2abc4e04b03960627025aac4a70d32142c27e46d390ea1b4a500c36114012c964fd89bc9327264c4de493b9382253c439893a95830c345924a1d885e2d523c8c79114392afe3b2875b0ede2c6a387c7970e1d1eee181822d03761eea533cb6b13791bee53389be81ff03fc03d82430df50bf614189bf05ae2b0455f41d585fa08fc0ea87ac978f0de40cd881c8ceb19d44de45eb8bd614ec2bc853493371e044cd47e7923e1f9a249c47f0925132e26589ba978b25b44384bc392aa21ba5dec5ef10d92eee5558b0097732e6450b4bb786d60ddc5cf4bb589b62c0a5d9c07d056d2ec629e89b8975f253c4e04bad8d3a17ec4f24bab93821df44b68aae975325b42274ba786c20d4a5d2cd6308092e8e21a85bc974300ec0134b9f82fe05e44e54b9d88661de25cdc07d06312e66211842503e92e5e3be89c0972b26a42a288969727233c37388c0972320ec2d44b8f8a260d122b2c4610ac92e362e785c2971725644ad4b89999a335201fc03f0082049a4f8cd4f0bc32c5c6af856880c72f842f08be280c327c44dd4047808e018c0934045808a01840934b8789ce28c42744aab8b9e2aaa5c2c1b903f91ece3d887b311292e0e1288344970308240fe4b7f92ba22c2113ccf5044e33da5bec9b70d9623625bdc6d111b1284e67a8a1319ed240e481840284f309e469946b38e221aca5bcc75b16ef216c21a874c96eb216c27c4b3190b620c441244b7896e2cc45ab819e96e726ec60c86af16e3308c61c4a6b962a29aa561cac3137d148e09f85228f1b1e343c8832296df25445754b63818e00340158b6296db00ac0fa462d987e18b460c8c2296d705cc4f5816a96d321cc4d488c496cf0744116898496cb25b435d4b6386321be40134b6188662d7e2ba8b5d882e0e525adc837084613925acc833106e07ea5aac57509491bfe4dd83d10dfd06260c4817d092312444de4651985e19446184a0d83f228340fb4b5385520f7a5a8c3610dd11bf61b086fc969f354c6e18d631b6610145a6cb151b452d2e50682629693119c1a24b478726224a5a1c6d1064528461488a11051d1a564de89d70d2929464638a5111812d064a78873167d1bf64e9802d0df92cfe44b8a4d11392cf62fd896f12892cee00182a5067118ce4df882d0c652ce637688d88e1f21ec38789b4965700b416d8b2a966f0e2c1ab43c391fe0f0a4cbc5730921241e48389bc80cb019404c8996966b21cc4b68944920f1a744834b3399c233fc6808549199a219a50ec4bb14392cbe4b7888295531a6c5544b2d90820b744df822b057d2686115807905ce2b323e7c22d036e26843e747258a0e1c92595c1c506c207d2594c4fd14821402593c43509f92c9611681d513212c8e4dc854711e216524f6c6a313d92c864788354963f066427f4515938225bc28a4b1d96ae) (ReplayFast.packedGroup 6 0x238e4338c6f11c5355e66b8ce8854b1ff41524cbd84560afa659ccb302652dce3f78c9c969f33fc6678d26825f04b4097828a952f141c54b85028ea3303c3a84a5d969e29723a8cc1916e6308c65e4295852a0a440e787509a9b313c1ec4d4b8c9a303c6114d45968a2d5c57887fe97e3074445b4b8f855e07d2306c60d0c612a7654e8b8e94c325845a68a6114b916662e585430b312a166948d3b17e22a146a74d4398120c8c69ec431072934e601580269a6f258c44a4d3590ce238a311c27304b6188a44fc6d9113d2216297843c85730ae42d98bfa829730bc0a58c30812705ac049816c8d4b1a944424d0988d625541424cfb89b62ada50dcd09143633ea1cbc397080234cc3548902923336ac6d0873b1b5e2462698c0a50a492d9e0738b67137534be21a8bcc9a4b105c5824d239a66324a690c7af06891b8620e850907c51b2637086c89a1733cc6854d1b94620d1268cc3b9068a10a43fc49199b8a246268bc6e51a2b1d943a54d139372172c2a0859c9a2306440bc81729a1f1c941f14d0d84960e62529c9b90b9e10742cb455394a6154a685c5531575342616e8831056d341e41884e299fb076c1914cfb85ba20c415c462f8e0a18ba55ec9bd01ce2b9a49cc5e70fea24e22a9c11f030e154a55dcabb157933e608f8abc9677351c6a48a9f16761afa679c1150242154a678c461156d33ae08a81210a8a2baa673c6d9193d339636886eb11b1110e3ee844299c70f4c35d4cdf8da21b1266ecbef133d336e13b8aee99b31a8c6614a39830e0484392850314722aea669c7250f5210a4521ca430a05154e4d488c70c1e1b942a9834499a3017c09c4cc58e4a139a624c1a5036a1702619c5530c1d305e11583c098070eec15a463f8c7e33142734b0d848a1e0c58648df91be238a58acd4705463522577c74f14721d4a561c6d115852a6e3b28344950b176c68e49738ec60d1248cc7051236246449cc5290a9a2a6a39dcdab1b5e3122356c9190a9917f61bb84268ad330cc356893888131ab44b94403986617f45778568872f30cc57785fd162a100c542839708121cec6ae46c798661ab43634a5b8bfa2bbc52d4a5d8d5a2972471cc3311c50e9e2fe8aef162a0e9a2ebcaef0bfa175a49ecc33127916be61985ae871b2bbc1c643cb95de17f41e548df95de17f446f47ff95de17f43ff455f95de17f42af4401986617f45778b1508011f1e57787c68c1b2bbc2fe860c96332bbc2fe8b1887e32bbc2fe83f087d32bbc1f4419f95de067a326c5fd0c990fe62fe8aef07f1248e2fe8922801717f40058c03182d14a635685288a9b1ab42a64ccf98663452600c5fd18012ffe2fe8bfe999730cc68b4cc99636272c17082be8c6f18dc27f4cc78dde231a100c20103f923162a888d11189293e31d8a4e909711ac34184a70e4a13ac4258c99198b0b740fa4cc3894e217c50f8abc87e717f46198aef0796238c57f83f28c5f1ab448d862e9983192c60c4cb78e5a32dc12e4cbf93862aaa65ecc3b197730143f74cb9971a32de4a78057137d32d621a81e70ef105460a889ca900320041ec4cb38aba16f25dec9c112a22ef2626c09d189908ce119878304c932c642d8b26995f0bb41f64c5b88f6328a5fbc9bb015a267a5fac1e718b52f0e4e0878317852bd61e88af513812bfe5098ce08d5b1ab470589791c191ab635689ba81bf30a431640dd81ba037c0c64a3393c21a8c33d463f89ce28cc275414b8c7e052c4dd4a93882e2a4a2fecbf501de2fda07bc9bb1836309c57f40ef81ee26f42fe80ef137532b62ae899e9957148c3f14ca9879e0fb2653c8171016188a652cb4d1b65328e389871506452db616d8b6c994318546444c9f919e2272346cac70d1a2d6a64ec83d0c612d4619c802d16a1326e11e8322993310944dc404980ba08c40244c97838a07f25b0c4b30e2a2d8264ac821161e0d4a649c8e512053246291833900aa04aa647c8cf167d323614989e90529322e13882d914a1051e617814718613226602864b181a2dc2643c27305de2942642c36506a9320e04e809899032bbc5ab8af107d12c765778b1c9497303c6118a4a8513096c1448a508eab10d442f875498ff216c3aa4c7d962e33b263dc187023e1b944d48a50952b0c6402e828a829f102c0a784268e231c4454a4c7989021f6263bcb9505ce316263ac0bf13b131ce230832297cb0664330816e94df136c28b8c5f137523164618a6f11892c6e1628be4854b0a943fb8b1a8eb733d43ad8cf698e30f6461c8c4e98df33d455f8cf6845b08b418c4a1580d61f7a146c28b142a0a32635cc6b110531b64df846b18d915a658a856908122a141cb873b1ac10f6658a83d88c632c5431843eb962a0faa496cb1512590e7e58a839e87972c541e548df962a237a1f9cb1507e531b64df89550d8931ae52f887098d3251c5634b3189522cc2633c9bf067211a40df826498cb12a441b882498c71cb44384b1b96360ce2556c3711559072e0e588b692e736ac5e48db312e62974630c6c11b85317e4de819502d531762558a2c98b7216c3bc47878de2074457c423384661e1c4df433b815a0cea021c29500860a2a62cc2c904560b0262bc8410846138a535c37b0be124e666a8cef0fb624cc68b89391a5624fc69f8b8b1aa625845d28a6b14b911ce4e0878308e531464e0898d0f1e)))) (q (q (ReplayFast.packedGroup 6 0xc646e280c3052a02544fa812f019a016c53a45f986f6371c1bd85f90cee283c1ae467783d61a1c33b4c8381d2320a19dc1d70675379618c8723190519c6039897b063117e60f589c1038e253c49d887311121e245038b41115217e4338487f93822154440887f140e302433747c386f6371c3e14de3897219ba484c9c1129e2422338c6870ce11f0e4e089bb0bf607ac42a888110fe281c3e14bf38d0e2fca0f5c9c106f6263457e835106b60b9c05d83bb03d60afa6f0cca3166123864708ac686bb02fc1ae4ddf894e26941ae4671895a19c25a8c199032a377241fc13f02822d4220ac4150689023641f8dde8113022404683388bef17dc384851696cb27043be8b6499a3000c0d4852319a1377e4c1894d1161377634384a709e1376e59f88cd12b93096612859a9bb30ce42058039041d36f61c585f082ab03046de415382aa054c19c4dd79b961fc20dac41d07c606d45804dd593be14742338b869ba7150c46888989a6f150c3924ca1882e0f8a01fc051007d322620a832292bb276c47689db12ba22522b4cd9b06ca0d7c15185691a9a32246508d36989f373c60880f71912313a6b8c8cb119a35c26e8c09f06712dc66068b711a99373e3f385d317d50a5601082949b9b112c59c4dc991e20d6a6dcc13f1b71371e1c583509b8b147c292829581960a526dfc4b50d0e271c37089a89b7b02ec18c4db9813e1af24bdc03b12f536de17382c09b631e0c12284108e1321fc3844a4990de2a0c43646778ce2292433b4dad938221cc42a4c3998720faa4c7c98f0631107e20f850909c9369e58e8da6978727044c68bc29a7b00bc69e4da99a0624f20abcc9d0d5e055a525c5491999254e54d8a4b1a7e254c4888c529b4f1f9c5f54da582261afa6d1c367172936762fd88a49b330c0c1a94d97886a2dd2484c97714c50f864208c6c87b70f6c1f046cd8d9a24226cac1431991187e42f861e9b271bbc42f8af88bb320042ec83d89b2310d40f34419886610622ebc1150bad190e2608642938b11244e2842b08a110166a784049b17292c2024bf58d46216c5fa4d69915a16fa696cb9b19d934ae6a8840499f71a742bf842f0741314e1fa8c5299cb253c5b54cdb950a362a665c94f1381331e4f0832308661a741d04a8f8da22ce230cc5e3149e18623ebc6a313761f5c2ad8a8f12de11d454e4c5b929e2702289c55b0a2531564b785530d3e33cc55d43f792da331a1e4c3c907ed2d8e2ad8b628aa7154c6c24c53880a2982624cc5b16e91b1623086c4986b2e0c66c49ed8c9a27b2600cc49068929c63418a7097ff067c3ca4bed9a062a125bec4350d56279a5b5c87318692d8e4ba86ef117d15366028c0d0fd6336a110cd411aa5086e6e0854c82af30142af8c9d19821a2a0a7cbef0442086a0a6c14f029a109a0a8cc2f1862055c0a845458a8a15ba596c109020233ea2ffc8371659155608785ff0aa924b6082810916d50046008800f16c50fee49683fa873f0e7c1fd492f925a24ba294c39f125d0f6e29483da879314a41e4493d999624f254dcccb1a592a166658d2a87370e6c60043eb98aa0faa537cbed17fd25e64bc83d3137527b662989ba8f871f0c4de49cf81de29ba1f2c3e5137925fe43a8ce48b3316644dc4907898227b243bc12116f917960ca85e48f9f1f3c4df470d81ce25fa303c0ef0c0d1b0e48389bc8bef1c34361406580d601922acc5f710ee15644e740a1872602823a8ca9b0ea1292e5428aec907b292c3a84631907a18c2204cd271a82354c475840898a7306c07b8a4b189f314c62783eb1ad12dfe21484fc9633210c5bf468b963218c2037c05500dd19fe345867f0b5125c62f1867a80831f7c02081368d4b25c43524d8f9872200254dca9b1495086e10d8522899711044d484cb0689334e1c981228baf047c66943d98bae0f62546cd29151a23aa6c6cd41151a349a250c4770941290e3928a430e51362e49f8d3f1716354c5d28a619b56366c3608a60927319343f543a39a3a0e8a41ec7ff0c9620f2293c7f10a4e24e2680c47d0ad9132e37386d90e0d12064dd897509021aac2ad84ca87230e442024ccf9a02333a54dc5d918712a365ee8d1c948311245bb48618d561582406c4290a051fd6546880d03cd15362f385270a521fd41ed854d07c11f0e6048860871f29041c745d98d5e306a1a1ca9b0c610d066dd8dbd0bb20d0c1a087c28ec71d8c3924d89919e1b944634d878f520d126c2c18b023e061c58543a3874617821f2c69f07c9360e5e48db289c732642714a9b9ac220f253fccf519ee29fc54d4d818dd62be26bfc42b1651235e46b8ac696671a4c0b94a13999e284c5994cdb8ea2192c61c42a39a8e352415182a913950b6616c8cda832726ec0c982e29afb314c1f54d79901a2a32155c07d077635e2152c2ab05492fae5f58bfe9af70f7c13681329af3263c5ca4a9587762a5267fccff199d35de4e089550bea21b26bac051081535ce46688cb0d4610d427e81e71ae30eb44d44d6f84120f7210dc21b17dd35b63ca864c9ad7064c0d14d69962e0f642b44409974a353c2044a5d9a6608a459d8d03127e332c5c58d2b12c234fc52e4d67968a32026b2c64d181d030e03080c30a45358e5ab8af107f110262f084089ac319343f74d5f8c8a0f8a6aecd471a922a7c1524a3988ea28e26acc05d0471) (q (ReplayFast.packedGroup 6 0x1b8412a8b51014a030c0e78525042e17dc136824a818727044a78063008621e406d8a6310da03bc4dd868708e621c4302820f04aa2d4405282e700720dec19d80c30d0e129c37080050422092a136c6d9191d09564b2896b094e1a1c2bd83ad11ce16146af424b849610940fd81f90c9e0952125c4a70d0e0f8c12581ea84ab0d94504424b8c8a239c0aa420f9382253c031804310f2036c53189bb0e1a19ca0ebc3b5070d036e2538687138209143c1878908221b8406d8517082e0f8c28389a904da2d0206dc687094e2704122878300c6104437082e706f626945908568819b1a7c2fd8bf28087129c031868708e627041bd82950dc2010c43986bb127625ac4b28605019a036c20b83e30a0e19144738a0881b7129c3438517140e1b444c98b4117223752066c57b166e0d941d640c39b5a26ec12a80c280871a1c25382950dc22704031837b048a1e2c3c489d705ce010c37881d7019a24846ef83650ad103364e088730d0e129c370894f0e66145c20b83e30a0e28244d48a4d118210e42ce824b03d5010e4e0877d00c636b43c5878913ae26ec5a884a706ae029443982e7048a1a1c14a86e106f6083c122877d191a0f44066804311a6036c5a08dd90db21e943cf837f0579083e10789bb10e60df40a080431352267c4bc855d0c1d083e6ec840b000a083c21b84a51242281c34a44a593ae129c34389c10e66145c20b84a503d62c0439b873d0b2915a62b48a088b2b092c45f435781de039c34a42bd8e4a2e1a14ac4a70d0e2704031803905a225ec1ab823f0b920af44dd80730e1a19c4671893b052a26ac35a80a913a218141c9809b08160f740fd8365084a2ba42bd85948187148c19c805b01850cee4e0894f00c617dc436423f847e2fc214ac87311de0cec24b823f05290d5e6d889c0867723bc19d42bd85a2270403182bd0982281c33742bd93822f541ab866f048a0af22e4c063007225ec43f89bb01d21c8c1dd8bf0857b130c15e43bd877a04da2c4c78319c9160e2d7893e8ad3129c34389c70c9e0afa239c8ed163111162308b86829b084410b814c86af27043378de3097a242219dcbf1188626aa046c689011905562a188d10ee1054e4ae89571bb505360a9814c81772aac2e440b390ea2a3a031c37b138237dc4c68983131229946ad833b048a111405d80b30456090c68e81550be20d541b28bab155e2c0c699896518362c7448f839b001626ec325892910f2253c67386c11b361a1c6e58039094e1b84504812106fa28c43cd864f177e1afc0f588411076286c6e78425082e33340318c1301ee07ec1d6892f08162d44052835701ce36ac6b38c4513d902ee19d837b15fa0d4405d83ba875b129c4a786870af20eb44eb4445938226344e08bd50ce50cee4e0898d067627042228a6b017e19ca222c4a70d0e1b844e0837b05ce0afc3278a09164202fc33943ad95d21b442a18583167e07ac47083e286af0c34339433b9382263420843219882167215cc83b0a5d0a561c989aa84db1e943cf84d881a3258c068424d894e1a1c12681ea845f26a444d8ce70a7d07be56c832283d71a1c687412f938217bc4c6847281a323bc616403f8a46049201cc039064204bc173803910f227040e3894f167e00fc01c8879038e27044a78b3f025e03444dd870d119a232c0f587830f7229244b586030c0a13043c1845d1946275c3218993088907ae06889bb0c96306c097803903d6026460289c119c6025c3388b57033e247c1cd8c11184e30f449189290e1a31146be83fb129e2924077806b032621e40e38b3f0d7622ac6d58d5b16ca34cc360807302aa37dc1bd8bdd1a3a372c1aa8bbf06c607bc6e78ccd162e15a40ce8cae807f1a1c25386e1191e2344465803f13521c942338a310c9e0f8c421883b0b1208bc12282be845f1aec2bb8699045e2f743de4255802e37620f5cdb1138104be01c8321138226244c1898d05ce00e443c81c71682253c0f589c114ca2eac69981c71682232c46988cd11a21b044a78d9b1b9626346ad8989130603444dd864b183600e404b88791bee0dec38680731b6210446228155155e09541aa8b2112f222ac68e88951b560e4c2a38c05124624a44bd867103de2efc391806b199a2d5c1ce812f0a52067c1cd8c4e83d71a1c253851d1baa277c1f182dd107628fc5ee8589057e16a41228699045e1ef20f1c3cf195d04be4dd8d4716761afc277826d027e25f405b83ad0cfa1a642ef800681a31a7c4e085fb007221e40e3837b10aa260c4c480d1094e04bc6de8a6b017e3772097c687138217ec5a08559160614746508b0481a327046d88b02818736b449d8ce301de018204cc9c10bde2554524403f9b7e2d0201dc523007e0ce201cc37b1b8e26cc4e085f90c0603bc0f587c310fe0b9c0e38b41129e21cc46888cf1196078c3e181c713822d04469887303d62d944a785f901de21fc173837b00e625ec0978ce3018600e401d8393112a0d941ab80bb01a20eec6e2403b813200ea061c7c3138225ec0398873129e0b9c1bd80c306b5078e6df8687094e2d4439286e1014a0f8c4d484250846105c2c4837d08ce28c43278517160a1ba4421883b00021aec1b28577112a1a644c9822f072626bc5ca82b8825f36c44e040cd87a20cea061c1c706f60d940f18895041e0e4c04a89aa80770b9c01c803b0776) (ReplayFast.packedGroup 6 0x314a065c95106ca11943478a010a8e06ac5ed89a881930c8c2ab85c2816b29244e040a386c20d6c64a81b904021eb2050c6911161019e0e3825719a62252019c77311a900c602c881f0566205c15787130e2a00cc4df803108be328c1b38b95036e097c4db872d10da2f8c4e04031898a204c21a809500661c2c38a871300b2207c1598817055e0284018887913822d9c47f8067102e204c40f87130e161c5401982af05660164050803110f227044df82b1098a1cb44ce8a6310e2076c4dd8ca3148a0d9c11e8b9507a60c3405888ff12da3614146805f099a15b428384d11775019e131825f0196071c04b8b9506ce019c191812503b2076c27b85230ada2dd4441886d0006143428586b105ea252c4d4864513b614bc47388d50a8625ca050c9bf038a197a018c2b31382131421a809500b20abc01880c9148a29544ae852d03b2076c266866f0ada2dd44dd850909a216ac2c983930a8621cc4df899d1616097c60e80a0806326fc03e805905660abc0188873138100c601880ef01e626745204031898a10d404a803106ce0314191895d0a5a0764266866f0ada2dd432a8be913761344580849d0b420e4c60e8b0a8063131421a8095137e016415982af172a06dc12f872d133a298c11d89bb086a028c1b2895d1b92057401840a3997e0e62050c1b71729025628381e10a0100ce21a87150e2601ec03e881f10260acc40b82b1098a11842338ca3148a0d9c5ca803310f2208405889c101b624244a78603047a26ec35d826d11fe2d941e98aab0516170c02f8b2f014215b2019c46108d6328c051846119460d9c5ca846b0e2629142338059038e06e404b81b703520904019836507322aac62d809481471c4c522846700b206a412080a30e160abc1b080b517020d6a05ac43506ce2e54385881305660abc1b088ff174e1eb40dc80250eb205740b286f103fa26ec3f1874b043e148a051c03318b60d941cc8aab138621f44e040a189a22c0204ac59b05de329a019c367172a1c2c21a88130566205c15884c506b60d4c480816102ba05943ac8c5b137600c40e38095036606dc65380a10fba00ca050c75913762aac2e1855d0a960d14392841d19a21132019c7f7191900c64808b9500f201f415982af171e07f445b8025173200c410480b50de200cc291874b014604ac55f801d01410906230853d194506a64dc84d30352118459a41a993321c54389881f1026205c26289c1048201e44de8517049e076422b8873137a00e44a783651896251411788a1114e10ac0d4874a8483253c4cc8365098a11842338ae912ee0904625894512de08bc6df824689a70d844cc424f80f226f428b894f06ca2ba44bb8489189622a44a2424793762cbc370424188ce0d94123824118b6312c4e18399049e06b41a286930d0e134c0d38abd165226ea0e5c1b303952cd65d88ca2848f091c67e484f8d261a1c43547e580be137a3b2c7250ec901363f2884f009918be6e08df70c5d2cbe3498abc95fb061c55c4ad98a862baa3b2c7c90f961402371c6e309321d2c3b281fc95731c941a284770a011cc621784bd0e612a3e2f78951111129d605f830d157129060db825e947f0f045ca830d132128d603d807d172a20844c24a2388461a4427241b1837606c202ac055053a098a507c9b90d0e15cc32a49ed937215cc5f449df8a8e25444e149b58bde254445249af929e18e24d5c9c112de36724d2c98d17b925f62a38951113525ee1b08c9685af09cc16b874a87cf14f41f349718e5a22224aec36506a5255e4a889c08e0f0a24383491397d6174c4dc490b87160d4a470c70b148109465e889b9177e174c6b6424f84a2093c1cc48d38d1e344a45fc6cf167122ce3888483064522ae41b8a2290ff03bc227475591fe1d523a8c9c10bd225bc22746b991fe22fa21fc603087d07360d981cc844b1d442a6421d9aa21782101c203155500f601e86b8829f04fc0a0814f043a089419c47c3828a0e123dcc54717a511762258323091a11723b8c25f03ea0164271472392a21e3c59a46bd937a278446e46b58e162f3a34cc31901722e82130c9bf1696098234acc0d01ee30a454c468b8aba156c3ef467d91fe2d8a33bc4ab056919c60e282688cdf1aac254843516e90fe658e891f17b22fac60783f90ea20e9231cc9c1131a1e0c4364249822a23441248a568bf326a46b8842b09f917de1b683548493092444b45df80e616522ecc55f0bb1172660d868a8b3f217c23b87d88b3b21042cf4595904237921acc2f906e60d622b4c9131216231a190c9b90a5e15cc1908c4114690c864dc85730a5e0c8229ac6eb136913b64df88b300b220c4379404f809e22ca270c5d3137112964dd83190e4602ac09b4475938217ec5974425938225b46284411937a2e5407e8c5e87b325bc23a8638875b30144dd8c1b0c962dca1d2cb1d123e2f645f587950c9a1534602855f07b233044004387898601e427840438982010a1bfc8410846138206dc9c1129e036a19dc517136100e64e0833b007228841bd867306af02fc1aa433b936600e214ac55d118509564dd80ad0749092e23384ec841f36e401d414d8d46279206dc97710d9030e225853480c70f740a686bd0fc6027c6ba40438d3e25c201cc04310f2129c031868708e627044a7803901b621b44388a6301de18144dd83d3041e))) (q (q (ReplayFast.packedGroup 6 0x1f403d807f104210e437f841717322c1404b8da28e131e0c5ea846b0d1e09141bf82b700fa01ec03f82bf05ce21943c4878b148a120c47f843506461ebc20b8b2309d61c941368d17170a087a37fc46b093e13ac3cf88770e491bde3cf8a3086ff2864347846b148e0dfa37ac8f118491bce4dc84231089194635786511376000c0a3833888ab23f422a46b78852173c21e41838306216235ac85b0e1631921d6c78d07591a962aa83228cbf156c05d464d92de2222316c24504562c0c4df453f825614fa2eccad9068914fe4d48b3f15d60a0c29f45a18862168438a85d9072a105c4dc45d98202041452289b88b7305ac62f85b88b8726fc11580548b7306644f389ba8b5725b41048a5f1105168608181051595166e2f085db1a9d153665c887080df016c037454b81ce36e229ac3d11529145601c89b8861f0c3c1a844d3886a23fc238448f991a0a4c4dd805f0d3e123a268c8fb0949133642d86b4896f1e2c3d344a590c61152248cc9909d511d617483ec88e720c423082bc88b7116c237886888cb26ec00f801701ce1d5a128cb1d04a1115e52d89b888a72fec0e381f4887f0c8c21789ee84b30e6c5df839c80cf096403341b1816206c21d2c5d90749093612689b8836b06d44dc43f98776263a1f8c3f107f1030e08180c2883304246e643e18d0e2cba02ac055137d0f4e46989b8879721d429a43ad90ea22fa1a4c4a702990cee6ee89bc866715fc20c42f594e226f2177c3e1137d0ac647e86a4855727044448a7b10d90a962dc89c0853715f421f408d91e6023214cc3051905095e3488472848f1e24384420b9b9e26e2104cbc5138106a64df81bf053224aa0d1c7991455042e4c6848d0675028e2348c8c811f11d45f7899e807b008c4dc403193520d143738a50804706a4011830d1382042c00a880b0062205c12382aa8047270408580010062207c40b8023165a1c541044023835201e44dd80a31382042c4058031098a2e1c40f82b3102e0ac4157802302c2063c0cb835106aa17c404b8257137e24ac14b829b0e05008e4e0881710162e1c12385090a0e26a44e08873004625b43778a508047202c40f89c1014226ec284881705ea0a9440f881703ae27044398b671376143c1058299053a26ec0bc813d0346267c01e808f08d2008c38581fa84172704439820b0706191443886b702550a964df86f70de6095c17782a485eb27043e78c8d04ae02c4145420984122702177c36100490a2e1b0835a83af05fc0eb4241973e05ca105cca90319082626d85148147270408581a900f601f403c8031103e204c159880b102e0abc26280a3017e0dec06c870b10e627045c385070a1202844d4824716ce090445b882106920a2c12b8b990e5a1dc426c8b32814706a403c810b0062131403d807d05660abc40589c1103e02844808b870a0e1424409881710e626a45b380a30516095c39689bf0416205c40f880b170e270412b89bf036e08fc1a4870b041207f2105c70b086a06dc120899106922e643b884d90d2624041a7834902e607f40cc8d1704150a3618189b2848f071c0db86f5137d090621a89010de20cd43a58a51118619142a8876284172ac439240a38606204c385843506c2028c48587af03721c9468b81fc83c31a1c4f6410b83522e541b3807b161e131403e881303c203bc4e0820b061a0d443898715086a328c26d851703ba26ec27c8b13033205cc08583330949082e0d4807d00f607844e084b7123e01e45a28b5715e20e341cd800b101600c42628b870a0e14246fb820b04822f442e989130f8e304c3268925181e30a431682468517142428389a910e614344388b3f12d62594322852f11ee239c46a8aeb050634da050c8ed1296028212bc8730a0e14244a7822f11da21cc2838509129e1aec117824f91ce1912123cb570f8e19346e587130e161c5447f8ccd0a2e136c5f1821f10e624bc6238c1b180a15346cd8d7d075a192c6a689a9162e335c3fd83f70fb633bc5df8d3312660f2c1f9893d199e254a120c20b0352078407789c1172a0d9c03c880b006213145c385070a12204c0ca80a910e626a43898715086a328c47f84db03ba13e44cf85b70b4e051458585430add082e01881a9172a27041b3881713762cb4651420186a2156c60a41e1903e205c4e08a49035201f403d870b043e207c03c84c503c2053462384b7123e0e6c5a28b5715e20e344898c130ba62f443e3864d181e30a43168d7d199a2c5c40b8031172a0d9c6518ab7183620f46a68cd50fb6002c49283fb19de24cc49e89bb0f2234cc434805f13822c3c6e582b3056208040d4880b0062131403c8b8709e6017c21a881f13821434159881705621cf43958a81098e220c4d882f50516082c1aa845311520d944a58241025508066708ce9150225444a7888313620eb44df8d1f0522219c2ed829705362a14667893f040201f44dd80fd00f62c3c5ca830d0dfe0d4c0c781970e05080669f8200848314bc46a421f86c23252100cdf7138225b406d41e1938206a45ca836700fa00c440f8817098a0784540888300ca03cc6518ab710d226ec02f819507a61f7a0f0ca491381076e52089be836721cc5e240db9b36036a036c06d142906a64de8573137a1a1c40f849082cb141c5c3412b929631a2018c81f006226f42b986870921036e699891115da) (ReplayFast.packedGroup 6 0x25bc45c89bb09ba10d4372805f09fa2d540f38345060226e2250c6eb011d11be4a78cb6819b275c06643018a8626a428684d110e6295c4bc8135028a15bc2ee85770256260c05083011135028e11580a288ab0c341d6436d98de33fa176cc050c961832165c11305d90b0e37089c70689032e2378322811f130c0b181670196023a0e9c2e703a626fc11582c3057e0b2c5f741d3929e09b44dc41318272058c0e940cb8d461ea443c88ff09ba017c098832d06621a2c3ef80cb138104c621a81e7135223fc09888c285db045467c41e185da272a0e9cbcb121104c62ad89bb03ce13e44d487a312f22942047c9c1011e078447f81d302d20d4404788ff02ce058c44984dd17f204c20e9c36d02d2257444989b911fe228443984c303a61a8c22a84350e96079c47c853f09f904c602f813087f30e4c5a38a8111310db646885510ac50a6e43986d70756327c1c98b8c83c3023c4e081e117ba26940b489b90986008c50e829b0d460d2428b8797125a1c9465841e182d20d44450887313722404449835306ca130c4df8ccb19ce1a8c68c843503cd03b64d48d7116fd023e503808e81b701ec03e80db1729032e4b7869f0196232206dc1b707f1023e03c81690986023c4e08a0b03c224041a840cb919e1282047c9c109fe0dcc1b68379120226ec450816902ce058c2618873137225741a983630a72032c4dc868710e6045409088d10a32150c0aa8dd30ac6231c64c8aeb137e071c2ae8569121a0b2411581fb125603b404740cb83a6032c283850f0e4a2c2c50484250aba26fc4bc899f03260b245f7814f031a16ea065cb45163a247c1cd800b15e22d5c1c689131826249407b8c1b177e115c41e83eb07f6058c0b388a1027213fc480837306f20db40b4895d06a60d8c29c8ccd162e3384676893313721a1c43989bb1b9634cc26181d30c9602941148d03127a032c1148d031376192c43986c11b56306c6708d331b36164c43b8d5b1bee1b1c52e8ce91a3a33543d988010a8e32ea065cb870b5626fc68f85db150a24fc6fb8d3f01b633fc6748cd510021fbc0658c048b770b8417b45ab939228222c9c64b10e634cc6cd89bf1a3e176c49f8df7150a34fc6a980db07ea33fc5308ce9174a33546ad8801131a20243f78bbd180914e64dc868710e6108c28c8539093210ac43989bb0a0e1c945858a09138a10942ae89bf004625e40c9899f0456365229cc8490e3e1c6c3a944ff82d20d42250c8d1157507864398c5482732704250896d027207840b48b07084a3362250c139141612820e9c42b09fe1d2c3318659035e074c58044ff823e10ac3cf874a894312844e043a98dce321c64583a8894305a409c83511202224c250813918ba05a44498351120226ec0b3816310be1a8c26e8ba307a21e8a250c96d10e6362461a44678b562702212c8731b110eb61b8835083c304e40b4895d03c10c464dc84230b250a6e1a9836503c307844dc414d86461acc1d64139853621e40b38163098627040a686690cca260c4c4830d138225b442f8425143e0c4c18888cd128e24ec57188a50aba16ec55984f91376017c3e287c30271053614d84c3029a27044b689c10f1e215c261887918a221c433086670c0618144a58a1f061a1bbc2d084d108ba145c2fc888f11221b2c4608d0d198505361868467029a27045b289bf0592091415f88650f26198428b84310fa6137a233c9c112da21e410488831296251c330842590be134450f893b11ea2b1c2dd8a26829b05344dc42fb88ce1282158c67f0b52272417d8b18855708443c6429b93820a6c332866b061a21e4261896d1306262415584ff0aa20ac41528435084913fe186887907850ac64b684c9085e289c52187650a3a322c643870685570a6c332866b09a50a6e186887909860ac408181070aae2704351896d0536180c5c985390556220c392888b09fe17b2158c30d10f2130c4e08b650d4625b44df85d705920ac437684c9048a10bc15f8a2710ca141c39889a90ba91bb643c86a3138225b410488830cce10d421245d58f962942212c5d712da289c21e8507135229443738345118a175447e812a85631a8c2eb89c112da109442b878f0562287c10489a914a21bb43738517068a10bc4628a2711ee04aa3ffc37b16411d9637387648f931ffc325880089ff1f2c3e484fe9277217c2fc83f6921301b45ca4129813e04a247dc49116b122864508303060a2e52469c5510d7122fe21a8bf4916f0d8456a44e583fa0b74272463f892218fa272c1f919320f7427248b1838a0f5a0e1c9bf0456070a450c169174d128628387e10941222617382be90ef26343c18831007a190a43ac057189a2b4a04ec09d162521665c18c00908b017c3fbc6a30982365a3d3cca310a61d22199c32315c20cca3cfc1e709fa07241a24651838e07144d48873112d052e64e814b0ca11e464de889311b91e360df81fa890b0d8424247718f0624ea3b5c9bd131a03bc46e8573137102f61e880bc8ec7328c26a475983722fc2384c4c110b6079a37fc4350ed51bde05f8a6a812f025c16e82d10d1e11ac24f841709062c1233cc0e7133d025e1228783012e26f43c5878913ae17bc34082b709861a8c33c4097848a1e0c15b88730a8e25445ea807f0d1e1b8404b88f106c21bd437b8aea812f1c2405f878317aa091415b83530d1e)) (q (ReplayFast.packedGroup 6 0x55c2e444d9838a2db21f6c37907d9135e47f869d0cbd129647f8cc6891f091c191445b937e08ac0d44419937e253c368822280a3007c00b817d0a46014407387e285eb26f44f082f4882713044c684cc87d7043c26484188797284c67f406f82820a7403743ad8e161e5c1e5438d931a2af2006c013001a10341e04381938217a404b8b02862f156c35c431599fe333c57f8866862712ec23d8d96861718046784007862e0c54189830b0b9a3104003433192ea31e2184c96d13690c1e29e8b3f0d9e0c8a179c86510b60afa178c9c1025e2a0c5e142b188962702157c6030d462fca14dc8a31ad10a4e02b870084fb136c441427b947a13a2135c96d138109461b289b90d1e2962126c647028a26ea11bc3310fbd0896214844c840b10d42824203937a145c35e420197a2174c2b141eb8d2a35f20e9c2030b2d05a628688510a01059e4dd80e7028a04da05cc0b918bd058e14282371555057e3f0859e81631e6422d4045802e007c02240a18a2e0d22035c16900d60d441b583770bba307c1a9836503d61a8c450808f10ca059c0b189b90ae61adc1dc8363138221cc3eb80a109ea141c2878725074228240e9813d028626fc157818d1611028603c8b45163a247c1cd8b5715e20e344898c1303d6094460780df00162494047815f02ce228409c85dd00d61a8c0b4835306ca307c4dc8573049a333449785d317a22efc6b1822507d62c5c2dd89c110e61f5c1008c1b014233543ed893d06c60d441b583771b9634cc0b184c301621d1404740b1874216f4554850317de1e8c1c089791bee1d0442d8863084a29446ad8d19056202c2100c5dd138221cc35189b90ae607ac35b806b02d2307c03c815f011e058c261855b12de0eb45d68bd70a622da41008307130613d41ec82050b520bc45c3424d877221942ff8423109213643928059053627020f5c06b140d04c612887ee80d701ac4e040b19b3604c2050cb4515e21f22035c4c3114221e403589010162028403c8bdd137e26e44a7803904da15cc35183b91a3207ac20b851707ce1e6c19140a1937202844c68348814326e4058851700d624042ee837b00f2199c33083b910f2196c4c6808f082e10bc56785c1100a1744050856b09ba191463d4131937e347c2ed8cda816302c442d808e816301ac1bd89b90ae6240443c88a1011e130c5ee8bd5137e253c13686d10f122b6c15286a3167e0bcc18488a9077234642e2853103d61634158406d90f225e4152406b80d609340588b9480d704c443c816902be058c135829300d604c4126808f02d2059c0b189bb133e078c1aa835f06c604f40a1806d10b62f72036c9bf04f626ec3c18ce3108a01b213dccc904f609f40364293875a1932135c94f137e2f7442d808e826309340588879011e21944c68b9506ce09ac4bc896f026209f415f82dd02d2321403c865d0cd6228426189a50bda26fa135c169190a01e433488a1098626944df89b9129e2abc67381551a4a07aa126c08f10ca05a445084c3049a104c135848f00f20a4c335865d057e0d5416e84a485270a4c247824d02be05a40b183ad12f221e43998bdd137d123e12689790526057c0b48163075a21e44c688831022023a209c29302be05a40b183ad011e219409c862d0ab6123a149c24d12f221e40478865027226ec4f48293049a09ac26b8079011e21940b488a10986104c335865d057e0d5416e84a48827093413584d712f221e42098bdd137d0a4e14982450456171c15244a58bf226944df441380f217740478743084a1d0446388d10e4a2144252867f10ca130c39986bb07c6180c5828413057e1edc4d444d7811e263440888071026190a126c24d0d0e26e2126c08f0a2a09340b48c84849b253c03e824d10f2023c43284c30b560b7441884d68b57130c03c85ab0dc226e22d5c079098622842d589b88a2b26fc42d8bdc89af0afc12283bb167a02d41b381310c0a1984333805f0e8a1ce4281897f09ae350a20fc8410db6272420f8a290689093643c88a102d219a4332866b0cba260c03c835506ca198c1b38659129e339c0b4835506ca22842618515137209342f6841710762c14557843513a9198e0b4898d06aa0d9403e8079011e197433588a110ca130c1dd82bf05ba17b432cc98d17ba26fa2fcc3650bdb26e40da85aa8bbb0c340b4837106a1175637788ff13f516ee499893515fe33b22d2c6ef0ea9164e42d86eb19461d222bbc8ff17f115a658e87948a0b217c282456397b22faa222c831095e11121d0c4c7074232b229fc997137914e602b812718c514661db8db889ff0d14224876f12f513f60308cb289bb1c942d244a1831e065c4e543ad81de17ec0b9437585b611ba180c0e702fa21aa13bc5cf089909ce6138c3c81b71a6c35889cc811f023c4e040bb8ae602ea047c301061a13fc480830109420c340b483ad09ba13fc1b989e109861a8c21a81e709fa01f404786f11142059c1ba855d10b21de4139825b04ee257401e83f9116a0eec28c89e10d46130c54080db13722b6c3438931124e19ea28cc89d129e28fc4df44ff82d20d421bac9e102d20c3421a86a306ea0d4226ec16906020c3426e805f086a1a8c0b3816308f626ec12a83d10f4614b426389b886030c04261808f086a1a8c53687a903ce2da42a886e50e510c0645084c30d461ea4047816702c6) (ReplayFast.packedGroup 6 0x208401489c10e8626fc586836101ce05fc0bc809f137e0844046803f1771027e0fe81c1007d004621a80e713821d0c4df887906060c145ca806301fe2c3c41084d5106218845eb8029068e2c341b087310c92027c4108303161e2bec00882070be1027e23684a914623464002803f173207f424f8a17042a084c2308cab0646148c0bf86c90742204c25089dd077e13f2046c2150a460ddc2fe83bf075e049404f831b06720a841ef408395f6081c008403f863e0c7456e803e80c71d0c4df8303060a2e5404184d510620c141818b95010636dc1dd83f100b20d84031869302fa127c2118c9903ee009c10385f080c70c0c1828b9501060fc426a80e7138212544af834906060c145ca808307e22764310898b092a15cc1dc84d50982039c0bb81970e8626fc43c812f1b6e0eec1a3805913822c3417c83610cb6145c3a282c30e66018c1818305172a36dc01583ba80c7009c21b843d1552079c2e8885d00c626fc04687f30c65018e031831d03e904be08d812f0929020e073805905ba020c1738303060a2e5415682b509522e1c3a189bf1462090c4e08b0d05f221e447f828900b20b7404182e706060c145ca82ad056a12a45c3850d0a1614243a189bf1462090c0ca819913822c3417c88790d260564086849f0c42326414a89bf004e10dc5588345129e0a1214ac82100ba0a54392843515610a26286850b032a065c0c7819905ba26fc1a0838b161e346402e828505120a544a681430c8a0e0c58d434192be12541a487450e650a564df82850efe0a244a6897912de25ac32b829502650ab61218b570b8e06545e8865f0b92174c0418b4515e21f1c6b280df001624940cb818f03320b7402c89c10e8626fc1818305172a2c346fb82f91b5634741b082ad13c60eec6ad846d0c4200a424f841d0846326416283411aba333401387d1059e24bc21b84c7156215742ad8c1b1846192c33485ed0b5e139c02c89bf12aa2b7408d828510961252273cc051ac2363c66a85f917da2504273815b177e311c0ab83f3074e0f2c6c68a8d1aa6353c5d285e1080e2f244b08db31232253c2218d2289cf139c1b585f089eb0dac2f844e78c36272c5f789f306360efc6bd424381060b9c1818305172a0b7402c89c10e8626fc58682f910f2213c27382dd00b22e54427849f1932090c4f183bb0d3205ac0bb80270d4615cc21b8621021a0e82273c2b5095228c4273875114f205ac435838b161e017427a828912f225bc086813489eb1c9427a8a3711fe1eba3a8c2b5137e2c3441a8349055e18146f04745850a243c144cc8705121f023a1c7430f760c1463b474386c21eec6ac8b0f06a514be4b2896b084612a426e8b5b0a161434322852f0cae23a4019474186f60d72399c6a30ae63462398c1990d4605aa014c0c700510a2e17c837105151c6e07f8b0e8dfb053c37e45158a2a2fac53789fd0ad1152e15384fc841f0d144d4889e80c701440be81830a96018c20581c113a600b410746d78dae323a13ec96f04f9073e49c8c710bba192c34b4069859a01a2051cb5715e21f1a00dc2e70036073c0514707909a20a441246f391de2a42376c9bf12c61ef2312c6870c491b9e25686870f991b3643989c08d971fcc55546c78b9203da1c2c3850fda1fa41a246c38d1e1bca35ec5691ac115be126856e8d5f12bc60346979832358233fc1450a862b9233dc55102ce15ba195c95d0656321230dc9cb17de186a334c9bb1836192c6118c388ccf216c3c34663898222fa0cfc19f17d629bc4fe8bfe8cbf171c5ec8a6f04022f045ff465993722efc2e98da683d7248c0f542738b8a172449280f704e519366828a848c8f341454d46019a0a24f22ffcd03153516ee5cd85ba8bf32e6c67745ed962e16ea2f1cb1719dd177661d8d4c84b30964609400b84b2002a1cdc39b182117261cd8c128b8b0e6c005445788ae1faa2c9c4570fdd15e622b8c0e8a2b2c743f344d7963a247a0cfc19f0fcd12ee2b984d687e3278c6db42c389820b0a0d8c3f10f9102be05781b08493048412440b9817226f2157c579055d0c1e1838a68821f043c2c94473897611ca21fcc09087d0e961f883a487df0fbc4de4301910214520d9c1b31381011618089bc803b007402240b1897602c22e0c9af138103a654789c0813b03a404e458d8ee227022bec9b513810fae08283ea8ad731ac4e0430b8f160c2a281c19900be140a059c77b01650e264df871107121b34191453b90e61d42294cbd909c22faa1cfcb05135507ae49281ea84e735f41cf41eb83d60e7a105c9b904160e6c58e891e8417002c10582730a7615ac497857d0ad614a462382730e1a16322becc190b8a15f229dc5c1125e041c29d8c1284173044492892f0d2a2d5c0cf8bbf0415171e0cf891e8a7714ec4dd45c596ae067c5df820a8b1b15cc2bb456b84e616342b5853b8e1a080448f8b57033d09ce62285290b8226f460285e30d861a7459284c315bd041e4dd8c1b0c9609ca061c5e3020e15e429d80c28b83306c4dd800b0c9624a22d5c39b0b1b002c60989248afb304c6138a988ad730644dd800b125224943578c051821157e2be855e87df15f41f7455f8d46134a0abc55f02ad136651084d9104114c647f842c8a2b155c1e141a788e2155c2e281a7153914162ab8488800f1a5c00344f591fe30fc1dc834482af))))) (q (q (q (ReplayFast.packedGroup 6 0x26e41bf8a1b09aa285c11f82cf1932030c4dd8195004e26ec235823f142e1a0c4aa85ef0f161e245828a93062e17aa013c06d0dba009c1748865137606b44df8435138225540218409013201b436e866503f2039c4ee8294804f17c45e381f901ce0ad40a783bb133e034c0134295829e0182061c95501860e7a137c9c1035a26fc2f782f0835b10240d6822b035506b64e08907137106ae27183c0834b1d2c539874e808710240d2807915be27044dc80430e1a26ea021c98d0d02010c2bd82d4834b102405f89b912ba270443989510bde151c340826f052a06b44df89bb08d60654073843b133e157424485ef154211ac3408ad7095a069439081e9141206ac23a41ad937227042f78547052a26fc5508097081202fc43989510d0209bc31e895d13be25f40d6866b16790a5620480bf138226e413782c90456129c179808f078210d45aa887312a2151c34084d112ba0a544ef8ceb13ee1374502841d16dd138e16482f3011d09be1b0899884cf26fc0dd898504de099a259c783166111d620e84ea879b0f3440e442f8af62d721aec36106b9109e1158acc8833067423a43d9949e0f62204c9c10ce626e205dc55101750fb61e783ec877f34cc1df43cb85ce31621dfc91101f634fa1d7cd33128624fc69f85db1a3a0ab207dc5ff01f6191a125cce10496152446f43a199c234b418f405b80b60a74508438989e615921b5ccd719d20f2a1a9ca4b11bd0936618824d185d0d0e010801f0eb50d06089811514fd0cfe0c3818b14fd006600b80190eb50c264e0887306110c7e5f68a4b05590b562ac82d4863b0c54693431b8bde270218bc43b0aba19e2177cb9509a9081e60d820713750b56246895116d50b1e6b28668858733fc32342159a5a0852156ccd5055904664dd8ccd18fa04640fb8cd4840f359410341ef9aca24e20d2c9b913ae07ba0d0c1a503410ab62fc81188543112c42a429592ae28044cc41a1834213aa074c9c110e603a2144c9790a3e1492125cccd09c20fca121c3b70ce108fe08181050dcd08c61428a97068908b64dd8c1b0c960d0a10ac7d117d9084e3258b70840f308c0fbc64b18e107ce3548d331a75074666a85e2807f26ec205803f084d01a603489be837b335c3fd41a7817e26f20c7c96f0a3506064b7831682ef08c4116415b934627020acc625137905266d480fb0c0104d628a8201178104be2e98bff1ac104965e8865e82332fb432680fb95fe33a204fc36112f6283441984e2810b24041ad404f80ba08c40274011802226e201fc05b077e052409a4029937e1e2c362401186c200441a980110052278c0628b9503a21eb2014c08506d600fc014408586c200441ad403f879e065c1bb847480530b9c4f182b507e21d0c4df803f1436270458680e700520d84008808513c600440e887ac810b2c3c1a680ff00b202140ac8179021a04641ad809f089612cc0c0409f80ba2c6c1df868b026a25bc60a833f16a613b2042cb0f01fe01641a682e713c60ad41f889bf1436039c3a0838b10d612a45c38a3106b614340cc89bf14362c34073890106e2346414482851506112c4a68949001210bc442403f85a200fa041c483137e25541c488b300b2000438d4063837a08fa01fc361002201e41f88352805327043a1806b05ce00a44f1875080530d841a9801186060c145ca806301fe1d0c4df8b0f0022020c01f862105ba2704586808501ce027c3a189bf06060c145ca806301fe2c3c41080110106270458680290c4200fc3518573010a039c0028cab0a46056c21a83a0813f1ccc04682d5058e26b40be81970fc613d45f7408d894e28c2042c9bf12aa0264336868105ba26fc23582850c9e1cca01fc30300c603fc5878743137e0c145ca88210022020c31082dd13822c346fb82f906c20b9c04f8199031e065c5ab812f011a342421a8743137e00441818305172a018c07f8b0f092a021416e869306c2208401480830c4203ec04f8199031e065c50182e713820be46fb8b0d16ae21e4097808d000a00fc0bb81251932127c2308523058a0d1c32484c7064615742ad86c90e72137c02f8133077e2edc2f841258a46009c0fc8437084e131c1df83af0aba156c4e88dd1024905de4df8b0f092a021434983470846127c23081f3004e10dc3248247064504be21a8ab0811b125404286930c4234744df812f0e4a2f4432f85c70b92174c24a8085168a2bc43e38d6501be002c4928c471afa0fec07d86930b9e10a4046841d089a16fc23584dd0432156c6028dcb06aa356c67a8c1b0c96073c1b58d61193a2efc2dd82a319ae16bc2fc83a717da33fc4a08d271a82354c5d2840708120fcc3ae8ccc825f0d143298a311932009c21b864908321e7204fc303060a2e5403180ff161e05ba046c693010a107424f4083832a00e40b740118dee27043a18303060a2e544df8b0d00c603fc587882100521354310801110f20be4041846d013e26fc00286d505de023204fc09f0ae605f424a409f884612a44df882d013e06644d6409f87723464392824a811b039c0be8caa810726fc416834708da12a40738c5714621cc42308083048e2912041c3b91a32020c0d3852f129a2604479884681071acc364832280230c0c1828b9509aa018c07f8821161e1d0c4df8361002215cc24a8355010620c41818305172a1354254806301fe) (q (ReplayFast.packedGroup 6 0x1b0447f8dab1b9613f42768d29118a1522094c5a91681007603e807b0592039c1db836110422e9c0628b0f02ba28d4094801c815f21cc47f896f19e6154c355852f182e08ac16484ab05e613aa055c36100f601f40118821192a199c11f409389522d8423687311a0e34bc639401d803a1bc424c80ae807b0c044de80ab106226e42ff8b61050e10d442d84a908962b040eb861b144a0d941b0835f01260c3401e8b9506a22ab41b38c1d07262ba42308ac91411024e164822b137a039c1e88c5902de1cc40498ad105d212844ee818d17de0ec41ef8133064a0c9c1a84287929e0c2c33789770c4e18ac22740ab937a17fc07383d10c962f445a28b5715e21f1c56085db09ae30141cd8135188e07ac34a8d7d09e633846068d5b182e08ac0eb82c90c360c345ca82bf0a5a02ac04e82e905c226e45df8d9b0ba6073c0ab8d2d02920dac07d894117160a1c21a86ab10c218a4263428798360d4c6948221174a289426e835f13e22fbc69d8287026517fe4dd85e3137115960cc884e86030c044e044e396fa26ea180c30109c623fc21a86a3021e26e425ac98d096a2d8428b89e487b7372c1ed41ab845606aa1edca87174a101c47289031a7627c41ed420588ee141c102454f95e20fca1edcda1095e1b041ed44e3860226fc11581ab0ce626e21fecd9f095e17f41fe84e286030c044e044eb90e623fc355896f1a1507260e484ea87fb1b046e143018bfe26e46e58d1f168a135c602839b026a1a546238d7d181a2f445df85690ba6073c1d081eb09e616bc4de89bf19c22d5c578815706d6349c2ed894104420c046998d3b080a101c30c838b0a9e26ec60d864b0c360d4c56088e51b560ff436085648c33347c5a284d7180a0e6c09a8695188e35f46068bd1177e15a44dc85d3039e0e846708af116ae055c1b58d27137e176c11081eb09e616bc4a083011a6634ec20284071b96178c4dd8c1b0c960d4c47283fd09ba366c3608361144a18622a7c4a9086a2d842aa866f0d5631242a7848d08f614bc2fb89770dbd18666d5856489bb372c26e4301937a17fc4dc89bf05922df44dd83010c361f3c13a8d9300463162180cb7d0bfe216c21a89b9060226f44dd80e70e62008c6c9430189be1f5423e86191b360d8447f8a2506021e9a30ccd1f168a135c602839b026a1a546238d7d181a2f445df85691372174c0e783a119c22bc45ab815706d6349c4df85db044207ac27985af12822df460d89bb0c960d4c4758405080e17fc6e584dd07fa347c5a28c0517a233845788b57137e2df460d89bb0c96216c25484351962079c287806f18de186230dc0c5161e2e5402746198802187c66643db89620f6a2ffcd1f168a135c602839b026a1a546238d7d181a2f445df85691372174c0e783a119c234b44df82c91ab607ac27985af137a2d5c578815706d6335c693861900f601f46e5861b1b96301468f8b4509ae0e6c09a8695188e35f46068bd1177e15a44dc85d3039e0e842ff864b137e0b246708b5715e2055c1b58d271ab607ac27985af16fa306c1a988eb08ea2e942ed822b128227c415f840709ba09d46cd81c51255186e69983bf0bb608ac22b8d3b174a27c415f840709ba366c1db821f1042099a30ccc17137d0d4e670835307e517fe4dc85e3137517f636084ac89bb367c25784dc8bef2d8435244dd8d8212b426e433d9b4212bc19e87f10bce0f241b7444b886a12a442d8094886710cc137418f95621ca20b2c6eb089623fc0c74095812a05922f5c9f1043a2a7c47188e48bc7156c47f84350d56131a09ac4d7026917865d284070962360c26ec3cd1b8613741e445c584b203da14ecdc31b3e36bc132c4ad0c5d014e4df8053053a099211bc32d046d15e61b783c889db33541d783bf09d915966c184e68577219442d82ba8ab30634130454994fe34d2297c85b09522aea277c35f0bed086e6528dc30fe225044f88b8b1b3e12c46d7821a850f0a1c699438385460e0c2774529977e1452292c5290d8d146e5658c8881f717fc28d80fa829336a40a4851b8a922e221edc3cd07b513f64a0822109d9067e5df819e89cf25a427344e3879a138a27ac36f079112266cf848889e7338449b8a4b0bd90f6e1ed8dc309b913b65c58ba512c23294273c3cd1b86138e1e484dd8fe20dba201c4011aa2100a1fecd4f07f912c65e48966895f2f246da44ad969a259a244cb4d1b6911d66a08d5488af34fc4a1442f9a7e355220cc5c5125110262e289248017002c49243ed924624921e6cdf7122d0e7e6fb891a86df37dc356436d80b221a21aec98d13810a8615089c084fb09f44e0431786c21bd217fc3cf08310b561b783cc834722c44df419d833a0fb2010c4af0345006e010801a821f0424087429585f222da137c4b1085d08fe11a899081d71e14357404f81d6013a10ac1ad08ad02c62fa80b0813b0bfc04e41f9842a0e820d6c5150af1059e17c837306b9053e2d7894081a70db469340c390ae30da036c1c70ed207ea021c2db18cd009e204826f17aa10244e081ad137e25542f7804310f21a0c2358027137209b404b854700da0f1421d84a70dc218644dd819501ce059c030855d0152017c244872101860b7450d808f00fa0eec17940c3937e025c235823f168631b2013c1ad137e11ac204826f138225540218879017e22845108305094e) (ReplayFast.packedGroup 6 0x1074226875d199a0e5c200821d174a26e420e84350b9e1424226875d199a0e8404986a91282101c6d084af02d5024e5d28da1095e0ebc203816a8047007468e8b4509ae30141cd81350d2a311c6be8c0d17a22efc2b489b90ba6073c1d08ce106022bc45ab815706d6349c60d89bb0c960d4c47584750006356c5d281eb09e616bc011809d071628946e5836106be0d8c6cd80930d5225044f8840707f9024e5d289bd01ce34cc22b88e5080e08746cf84af0bfa024c4818d471a922c5415484a10192090204ec301003a26e44a7809d0efa1f7407d415d9b4212bc1d7840702b905ae6e5815d81261b04258409398c2024a07dc77d086a23fc377896d0f5e057c1a2409d8006356c00e8d1d19c20c044dc8c05168a04d46068bd1177e15a462385d3039e2bc45ab815706d6349c60d89bb0c960d4c4758d3311ca087426b839b0d2a35f41d08475174a07ac27985af08ae101c21a88ff0d821ebc25886bf120636842578dc31b96024a011c94f1a3a36ac43986c10046150c0ae88d10de633346e5809c80471b046d58ba5129e347435f894113e2101c6c184b11b86008c3be87dd08821bbc4b6859f0689008e69988e51206368439d87050bce0f241b74003937a26ec0738435060226e4011894f003a1e0c4188823102a207c5b0844b041206d408a80030a121b8416584730a021a4c0cc897700be05cc0b5838b018a0acc5ca80010a3603ec210830d039a148a0dac01d0602253c3c188310046207c40a82091372112c1a28543036a21cc0e589a90716312c51241b58f0610d447f899b0aa2072c0948b69148a24741c4844482d726e40b5884f071606d2104c62305fa14aa0e5c43511fe1ebc2b38af882bb23fc43988c4813b34cc1d7809c825323fc55840fb825223fc3d780fa8253155c2984093867a149c6cd80928047008c2f189b881930ba416a40bd8f063782055c0c5061d024e6cf89050d82370201ec9bd018e01f40b740238602008c4a7877d10e60822011c0231ab6007468e8ce1060226e44dd864b188e30145a28135181a306c6118c7117a22efc2b485d3045a0dac69384d7073607ac34a8d7d09e616bc1d0809315e22d5c1a988eb1a66239410e8475174a115c2038435137a253c47f88730d8212c405e89bb137a075401e88ff086a0be41b0890b0f5e075468e80ab03321adc35f83da817b366c1368d9f095e370c06484ab00f601f418681290332058455884c70e52257439288af10ca140c44d80bd07263072094cd9b0d8221cc4dd83d11372174c5df80e70c96306c6028bd108ca1d1c3ad8129120a37046e585268193253c43989b904da366c47f8435143603240cc8bcd1562131c39288af11762d04368879d170e1e944384129872e240c6668b3b11de150c24b40c9937a1b044dc89bb01ce05ac427838b0caa1ebc35f8903120a099201ec07b007902be2308230815726f44dd80e710d605ac58780ff00ba04342104023860226e44de801d1376039c259885b086a253c47f80230db20b5c65340938126366c36088731b56007468e8b4509ae30141cd81350d2a311c6be89bb0c96303460d8c2318e20e844de80e70602253c0f584f30b5e33845e889b9177e174c1368569045a0dac6938af10046356c5ab835311d611d45d28ca51b8602ac6d586a91b96086a055cd3308ae23945c5821d12c2367c6d78dc11b96149a011c43511fe20c442d84b30952008c518818f03321cc4427838b0dc23482049c9bd1b961b0447f8dab003a34745a284d7180a0e6c09a8695188e35f44dd864b181a306c6118c71074233846968301129e07ac27985af17a226e45df85d30ad208b41b08cd706d6349c21a8af1015e0e2c2ba857112163664582830516ae02d45ca8b6506a62f941df88eb156202ac0498d5a815f0c0400e8af1086a347467089b91376192c6238c05168a04d46068c1b184631c45e88bbf0ad2174c116836b1a4e372c360887311fe36ac26b839b0d2a35f41d0894f03d613cc2d787af0126356c5ab824b11d611d4055877d041102ae6998457013b239410e85e081270c0400e8af11a3a33844dc89bb0c96311c6028b45026a303460d8c2318e22f445df85690ba608b41b58d2719ae372c3608dab09ae0e6c34a8d7d1a5a07ac27985af0f0620c435a84a9199a28c45b283af14fe34cc1df8d351a76362c20384e71b062d5c201404f833234ba01ecb95161e027200ec9b9007a21cc180894f11fe00744188b611336112c21a84a90192013c00e80ab1379013e00e84a910b610d41808831089626f401e80af1376039c439894f11fe04a4180803d015e26f400e88310896266c0e283611376013c21a80e711fe08ac1648c591732024c1c580c7161e1ebc41088e1047e072c5fe828104fe148c2a5412984da063c0cc8731109e0e2c32a8d20819309b45558129022a11cc52280c88253253c439826d13520d145048b3f0aa223b447387b514ae19145c340fb8aae2c2a00ec5d319c22d1426b8c05073604d434a8c471afa3034180803d015e306c61189bb0c9631c469681eb09e605244de887311fe176c5e88d5b182e08ac16484ab16ae0bcc21a8af10f8e08b41b5801d01f6253c439826d086a23fc42086db11de12645188b411856107c45689a90b0210b207dcccd01f6079c04a86b10d361ec441d8843025103ee6cd8d2d01f6))) (q (ReplayFast.packedGroup 6 0x11dc65280d3174913961fe8c1700fa10a214ecd3b13e20a721f4cd1d012634ec1f444b3938225543c184b3016a1c543898be289bb0f3423b84f48133270425380990d0617bc3c48a32885320845d3429d9b06366c360829c853709b416a8344852b21cc4e0427b9376065455580d50cf5094605f87ff052a281a0a3cca508ed03261d0814701910866254868f022a047c20e85cf0432142421488ab04f6094427288391056071c3dc8b3f11ce233406d8729087a0a6c401880511b22912267c8ef083d002e00582598a520962069ca87085e351c6a48a9f1a761ff406944b783de07dc34b85dc88a734cc2ed844d0fa2114a1cbc8eb05e60e5a257c41d04110ffe23084a3170d0fa668e83e8829334cc0a48d2a8687044c1a181dd078e181c1ff860a8833044c57e4409881226fa0e4cc1b1376192c20c41af81660c8a0d0c1a10e9606bc0e444a590a61752226cce1089a114c5258aa4862b33846ab83148807306c4dd84030629126628381b4864b0c944e04497837a0c7215ec4a90579111616e83b88293052447243e9888a04841f4409399c2024a054c9bd032a01f45ca80fd015205cc088899e891f128c2fa84b6888b34744df89f11b4a0fa667085ea87730a1466243438a12203219fc7af146e0ee20a5c343067e052a0d8c3e9183626ec0cf82070362311c0138bd08843336462343a78d1e1b8218ac2c314960c5216cc5db088905961c580bf02c9096e16c87ab112e096c57742118d1e100410842d389561e7450d8420848328c417382d3057d055e1d2815719ae0e9a10dc9ff048226ea0c3c113030d086620e821882cb26f44c6821a821304140848164873f370c1cf44779b86375a238ccd70bf10f366e583cc88af180422b44658b5e115a229cda9127d1136300893e888b18044a040df9aca037a18ac3150c8d074e0e989b88383070441f43e58df60f921a0c3411375110e4b689c0804317d4010443387f613ca0f5cd7d03d613ca210c9bf12c6337a206c9bf12c61e0456144098da21bb215cc2e70c81058e4df82b902c5100e2708630880317a431d8aa285df075417743fd80f600321f2c4530f790866214821887bf105c50b43718b9a174436543258f1635da0b8c325141503fe1b880fe815702ac1ed40ff958202ac63b40b982e226f41e880ad032a03fc05c43db982e2b045ca43d99636135217fc68f084620dc17f4147828e31c21dfcb7d18350ef64e0887317510ebe69985db150d0e8e5a28b5715e2164a13bc9c104ee220a1cbc5db08090cce123859d06650e464e0896d10e6253c3be82a4848305fc1204277950221ba10cc509043209da1c7c2e7180506b60d68c2287132d145be8c81040d0dae22485a486a71a3c2a3843a86a327044a8853a864b26f41868a78830f061c2f48324868306545fb433d937617a44b7838f0c6909ae377855104d61ae2193cd330bb60e42192c55b0d560f6218fc2f317490c3e25584a714f10c0636189b885ff117c26742fd91d6166a179c5db0441023e0478c7485ab234461942b390ae287a157c9790c1d0a5643c822e849b2d14640413b977e30145ab8592803f005c4dd801f13a227d4698410d8e4a236c12640ff81fe0174086813a850f0de417f428186062e9a13fcd11137902964dd819501ce0292132c9bd032a00f2126c8d70e49092e20682c9058109065f783bd173d08a62538228846314246bf42298d3e28e2112c2c91979073e254868d1399070e6028bbf0a2a30341f481c2834f26340d38a6a8387301427081ce80ab26fc11583b700aa070c19c421b8bf60f92108c6e1068902764dd8c1b0c9602746c742098a12173c11241cd873610220e0c361038208440fe41cb8ae60e2c0b741b588ee15b20b5c2f9052a031417389e3056a1d645ca415d8d6e1594529414989c203ea04ecbd1013903ee5a28b570a9d028e5a280a28007000c4e040c999c235f463e831f17da31c412682288033059400c40a79436110a00cc55f0949000e1808003003217ec58187890f16157c252402384da1fe200cc01900060c045b28a6517550066180800319c230145a28135181a135c1cd86950cd226ec3258c1b18462bc45ab81311b1e34b420483fb09e605242538dcb17a2029c4dc8bbf0ba61a1c33986e105da008c4c68d5b035634744a78d3306d6349c69d8d2d19ae0efc33985730d4610d447f855f10e604a42de88bb054a1e243c58b05066610cc6668018804733843398dcb055e0d2430280bd1ab606ac68e894f1a660dac6938d3b1a5a335c1df86730ae61a8c21a88ff10e604a401185bd199a22ec00c82a5143a2c12053cd3319c230145a28135181a135c1cd86950cd226ec3258c1b18462bc45ab81311b1e34b420483fb09e6052400186a3086a372c1808bd11b5623fc36089b9177e283c2e9867302521afc176893f19ae0dac1df80a71a66356c0d583a30bc1029e08784b4813b26e45df85d30d79024e1b58d268047180c3028247066500664dd83d101ce1afc4f880231a6a33dc1a1801904521c9c2918757014e04cc0cc87e480472e946998c9302b9007647f8471091d000e4dc85e3003a34746708301137230145a28135181a2f445df8569188e174c0e78af116ae055c1b58d27086a135c1cd86951afa0e840f584f30b5e26ec60d864b06a623ac23a80031ab6008c1a085090b9e) (q (ReplayFast.packedGroup 6 0x1b040018c47045a0c541d783f5012626ec0738003158202e41868a0a812736ac4b083cd07920dbc23b8ca5064e024c04f8d1e81432634050409f830220c4225408d90e6253c195822e80df0084001805d1382089460b8865095601bc275830d141501be010800300ba06ac1128c17180a2d1426b839b16ae2bc40cf8c470d2a07ac6be82e105d2356c05f86c10bb6338469989bb1836192c55e813b03863274696844d062a0ebc5d2840700de26ec0ca8a75015a0d7c10d406f9b5625842728d9b0d8232941cf83c908ee0dba010c9b91382120c0468b610d1e017401081c506c223fc21a84a9021e0c8c27b80b105fe117c04f863f0a1e01bc55f8b77101603f2010c9b91382120c0468b61091a151c1a889bb01ce254443988ff086a12a442d810f06462f8c010845f089e02d402f835312f2207c153806104b6063a04ccba50539023602e822b059208941fe8bb3011a02641db882104ce087a04cc08d1a3e2d1426b805d16ae2bc40cf81ab188e356c2ed8ce11a66366c05480bf07162f442bb89b9177e028c29282730ba606c416385bb1a5a11345c580988153023402e8c170956089443281ab138226e42e980a90bc613ac1b980aa8153366c68f84d716ae067c2d585c9044a0ba4623822b03ae356c2ed8d331376041c0738d7d0866160c5c5809917a213bc55e827f023604742ac4099983626ec5a28b5715e2067c6ad85db1a66028c10383a1075e2e9407c89f11a76024c5df8630811b017421a8c170956089443282c911fe11ac4dc837f0d1e02341b081c509ca25ec5cc863f0716345c04c408d93721a3c4e0895508d6017460b84ab11fe21cc1c0854704da26ec04680bf0716186c19f81b70e4a18fc5c387b1062d02364dc83811376039c02e8c17044a0ba4164822b03ae06ac06984ef157a02a413f818d0236047404640d380ba26e41bf8ccd19c206ac6238b4509ae2d5c578819f0b920e040838d7d18fa16ac21989bb01ce27044aa887304da174c21a8c17095608944328d5b11fe2f440c780a30332081c0b98aa5022e2efc20183af174a13b46d58c1d07b502661e98724811b06dc134405d81320d844df88ff138210d40468435137e23fc4e0846b12aa01744188783096612a4004810f050a1efc4c089b90d1e120c5b082bd170e0dc41918be3067a10042a08551021a03ac24780e7087616fc02f834100c221cc157405d95e202641b089bf11fe27044dc85d306fe120c666805d1382120c34789bf12aa11ac4508573094e286c1ef8b05004e0cfc1dc405d80ba25bc2f18187017e0d6443980e480bb01746d58d5b16ae2d1426b819f0b9203dc4dd81c9183634746998c471afa10cc5df81b107421194273863117a202fc146829904ca1042046c00310e6253c05f808d021e0a044cc8355060a03644dc8b61172a050a046c0bf138221cc21a836111fe059c4dc828109de26641aa830501aa0de406c8b9509aa286c0b782c5059e0234069896f0a2612ea0a1c9c1032205ba069c9bb01ce337204cc9bf138226e404c800301a62d844188783133612a45188bb50301034e04c8003168a135c602839b137e27044a78873137209b421a8af11b3634746998d5b01a625bc18586ab0ab6155432c8695028608a425d4143988e35f40f58b5703860e842328b8b0286039c1f0830f0dc205c20a1cc19027605440b140d38132000c6ad84d7180a07341cd89bf138226e42e986c11b36347469989bb1836041c32583e1177e196451d8c390866066c28282ef199a050c6d580d30746363a0cdc4d7039a0e6c08389bb0c96306c51d8c3908660a1c07380bf09de356c6998c47157a09fc12684b7045a05fc1d08093054604620c8c9cf0c71060605f894f10e609b44dd83e10dc228241a289a9149a32141958551055e09ea0a8cc47017e13bc6ad8d3314162894186836309aa05bc16281f1033606440a88ccd0546327454383e9065105c6073896f158a05c452b416382120b540c083230f421cd450e414393760a1c0ca80e7017e13bc1e880ad14160d04171830d02860f6208cc4651a762a1c5c589f1080a075204cc9bf1382253c43989b904da11ac04c8b611062103425984a917c60af45c38981089e093c6754099937e26e41c084d70cb2172407b8bbf1376039c1bf8ccd0392174c3608d9b1a3a34cc6ad8099004e311c1268abd1afa081c0888433064a034a04cc9b90a8e27044df809708d610d44a7887317a2046462385ef0ae6134435180990afa260c550843d12ca058a08ccb4509ae26fc4dc8381039219642e480f70ba62efc2b482c70866306c6a58d5b06fe33344dd8af11b3634746708d3303ee04642328b8b16ae18c404983e91a7611d41944325868236aa04cc32501310ca65d281d589120752177c42306650a3e258821188ee0e7c2bc41d58d82137207ec2c91732127a07cc4571b5602ac02e83291b3636ec27940e58212144c3ce821080bb0d844dd82f903aa0f44512835b018e031458789e3066e0cd41b480fd05de14d402e828f0266039416787df01f21282279c48909b903266be80c8801325ac00444dd89621372276cce118fa34cc6cd86c101a6329468e847708a60dbc5c583c912c20f32273cd1d012634ec23a8ba512b20fa422bcd8312d20f341e4836f0d8211da069cce118fa2a941d08457171625841e683c906de) (ReplayFast.packedGroup 6 0x242c0e5807b10410176037805d004201ac04983cb137d024e01c89b880bb0174049802117ba216c25489c101fe13aa02ec9c110e626fc4a789b904da01bc049805d017e00841bd8b2102aa1c941aa8555012a12ac3ce816f09aa042406b81e5057102563558435164e2b1439784af04a1024e03789bb01ce0654010809517ba26e404985b10b4e311c5a28b57033e135c13985c9020e35f42e989c1177e320410385bb06f602fc3608d9b0fa22c841f083990b2e151c2118c05199a08b40e881bd08a60b0c1d783f5012e12a404f40979a3e0c7419384ad079a0f2407f836f1b56051a049c43511fe216c25489bb138221cc0f38d9701260b2c4ee87a313520954030867f161502564df806f138210d44dc80970952216c41880950301025e4e08873137e253c03789bb137209b40ca80e7014a00841bd80bf050e05cc1878b2104fe0f840bf8155083e1b8401f872504a20f8c518864f1932210c41d888903f609140e38b4115b62334465849b01b618da037c06f0d46157c21a88ff138221cc010809717ba1c244dc8b61096a1ccc24687130dbd025e03784a70d460084035843511fe270443989bf129e2c3450d8a97137209b43994093938225e41e8809680df01bc2f189b880df311c5e880a309ae2d5c0cf85c9004234cc4dd8c1b020e09cc3258d7d00de176c0498d1f1372174c10385bb0b062f445788b570d82366c3e88b45177e18c42388bed075e0fd404c8327095a0f341e4836f08ee329407f8daa81332efc5e88af116ae2d1424b8b4f199a055c1808c04812f23fc212885b095210d40f382cb0141024e010806f17ba216c25489bb01ce10d447f89c110e6253c418899b017101be4dd80e7086a23fc4e08873137e253c03784a910b620c44cd80b880df27044df894f086a00841738097012626e403784ab0946291c33b8b0d1436278c5578be5179a1e74303897f0da2182439c822307aa0f1c27d406f938221cc4df894f137209b42e980931ab6366c6998c47168a2bc45ab819f09ae09cc2e481071afa2f4404b81c30b76347401087d11376192c60d8c05026232742388bed08ca2e2c21a88ff015202640cc803d00de0e2c06289e30f5e0e3c5ca88890e4a000416e8a3107fe2aac1a286a7083a155c10483230e562872037c9c1137e253c68e89bb01ce192c60d8c4715e22d5c43986c11b3634cc5a28173177e1a4c0ab806f169e333469d83f308ea0524472821d09120a3a054c9c1129e10d447f887307ce02a445240b9937209b40c7809503322aac05c87af0d4e11cc1a285571946146a05cc831071629140b9847308c21a4c0aa8585093d02865b485510e51026621a8bcd02520d0c0658345048a0902049c02105ce27044df894f086a23fc4398979137209b4049838b018e03144f187af071e2e5444486770e4a2f2c16e805f146215b41a2872f095d024e4dc89bf1376039c21a88ff1382024c2558731179a131c3ce88a901a5024e4dc89bf1382026448e8257124221cc4a7826d0ba625ac4bc8d5b1b3634cc6238b4515e22d5c0cf84d704e617240838d7d17a2025c0e185bb1a3a00843e889bb0c96306c6028131193a11c45f684651716039c06581990d362f940b982eb08aa2efc0bc817f1b56055c1c18b4f012502664dc89bf1376039c21a88ff13820f9c04c84ab0f3a1cc436880b9098d02664e089b907ce21cc4df894f04da10d447f8021015227044dc83e710e626fc4a7826d0ba6356c6cd8d33188e2d145788b57033e135c13985c9020e35f45e88097038616ec68e80210fa226ec3258c1b180a04c464e847117da11945c580e701320664398817308aa2efc3498dab02ae01bc5a78ccd1a760fcc23a81490141026621a88ff0252063c39c872f143a25fc19189a70131034e3688b40819710d447f8bcd0252063c1a187250e720d1431b8a1d12fe032a05cc8a9168102a6122878b0f122c144448a45143a105c16e87af0e56082468d40a191ca087422b4099895e0d1204bc9c1137e253c4dd80e7086a23fc4398021013202844e0896b12f2356c4df894f1a3a311c5a284d715e22d5c0cf85c9020e35f44dd80e704e6306c5e880a310e6366c0108d331372174c136809701a2120c1038ccd0b760ab42328b8b011a02a448e82570172066434d8be502e60bac22a8bbf02f205fc6d58631070606f418e8092817326fc1d3868f08d610d447f8129098e1c941a288a90c6e124450081ed07c902a62a384830d1e025c439894f04da25ac4bc846b06a60f142a3868f086a23fc1d380a90d360a9c02f8169145e054c3688323148a105c3d78d0e815310d40948725068a07a431b40a1937209b404b8483155e023405087390e6e063c0cc8be502e611540888cad0d71028604b8a1d12fe2f8a04cc9bf08d60b9c4e0894f0716278c4dc88890cee025c34787af0889024e5438098811b26fc23582d280bb12a442d8231138221cc4b780bf129e1e0c02e84311652141c046829b1371023604689b880df09b4267405d9382266c5da4021937201bc47f89c1086a043c010866f08f617da010c9c100de26e45b088ff086a043c0508021000602fc4dd805d06c20a641328d99082101766cd8b4509ae008460281cd07362d5c0cf8695183628ec4dd864b187210cc699805d0bb633845df83a31b1e34b42268c8100de12a44e089b90ba6)))) (q (q (ReplayFast.packedGroup 6 0x31f400584330a8e1a3c47f89c112a21b346cd8d1f137e356c00c86ef16ae28b41c48af110be120421a8c1b07422a9431884990e9601ac16c87ab05e62e2c04a8ba5065607541c582fd067e1522014c9bf003200a42218037014707141b0802111fe0b2400c86ef10be10d424c80b4806f006437788d28053027c0648019137e032c010867d137609ac47f89c112da10942908b4517a2002c26b81350d8e311c6be84330146192c60d86c11b3636ac68f8d5b19c22d5c42f861f006e12646668c7114fe00a2065c0c9003212044df8abd02360474115809f137e0b2400c82bf04ea098a064c019072226fc00c89c1091617bc04f8309048a1e4c1e0813905e902d63a586e309fd00fe00c885f007d027e01089c10032129404f8be30e26364a035c02119c22a945df80cb09c23512018c031003100fe00c81210831008600c89c112da023401089a501d100860468bdd016a02344de8bdd007e01ac3dd8020816b0d444dd406b803227043c7808d12da027c43986170c26184430a856b130e26044dc809912a221cc00c84a910ae1264245896d04322dbc32889a911e2239c31f8385158d00fe00c89c1011a2f743c7837b00d626f40ca837b017e039c00c89c1011a2f743c784a9013e0d4443989510366185c3098615014a261c4c0838d04fe32140f189b902fe00fc675889b112a270c28e81c711f60af2035c1a706c201ac23340b183f22bfc5f640af97a2035a050c9c1008a26f44dc85730d02028402289bd0d460e1c56f40a1808a26f44e080a10bde0bc2050c9bf045602bc4e08045137a0b4435180a1137102be4e08045137a17bc4c68790814301144de85730d020e1c15b40838d4632d2022c0450142178c4dc4063914a113c1228a76808b018c4df8045138217bc03c82f115bd018e02289c10356241c4dc4045938201e456f89bb008a01e40be8494808b01144dd89b9015e26844df89550f0603440318082815f02841c58045137202c44df824711fe0cfc0574063818e0d342318b0f1042018a058c70b014223fc03c842710ca0cfc6c080af81622382022c9bb00f201140be8494808b0b444dd807907160fc405a89e3014223fc21a810f00f20b4416088651372120c4398045033203540758b9d17c602ba022c079008902d603c82d107e226ec47f8435021e26e44f182c110ca012458780c912aa03e426c89850de202d433340f9937626e447f8435021e0432064c9bb0212012458781b701f236ac62380a117a201e45df839d1372174c2b185c51afa09cc66685ed05a22d5c06483f119c234b422988ff086a043c55289e30582219468f83a1022213644c282670de2199c39680b48223366c3608d1f0bb601e416889bb05820ba45688d33007a34ec5a780e700ae075c113817b12b504364aa887304da02842418acb086a23fc03c818f0332011205ac9fb103e02d2084c96d12a221cc43f8bdf02120b4403c83f0821312946c9881f0e262f8c39140fd937e347c5a78396816b2f8c05a40f980922b0458740eb90b610d46c08af90dca2b2c07540b58906123405a40eb88a204a43cf40d590b610d44df878312aa066406a80eb10fa11e207bcd1707b903ae42d8435154e034c37f8409159503961b281f481b311f40a640d793722efc09740c9983626ec06481f681ab034c40c8d78806f06b401b8d4a81a7216c6c840b1816222ca065cb4f0296125a064c12517a226e45df85d317fe352a01ec42f007902e611081f308e9028638680a0815f205c40f815a814302845ea40a9889231fa050c9bb06a1027e4e08951077900a60648aa518fa00a2046c019138226fc5d5877d12aa1f7430882fb13722aac04f89b9003227044df8bab0be61df404683a6813f0d144d485510a8902662a888d10b961512042c361010a2a2a01ec4050079025e0cc85d680530b6401440959372006424c849d083a1762014cb8b169e0c7c01440938d8200a2037caf1168a2d5c1d28019092e0efc306406b90f20d6a02ecb0f092900f61fa8029994a12b41084021879601f403d821e803300644e086731371006601080190052024c4df8bdd1382017400889bb0bf625bc4d282770f2e1e6406689b880332704014805d004200444dd803d0d3a23fc1898cfb0516006201ec9c1002226ec2fd806b05ce18b415a40298052017401080bf14d500a6010802900ba00f44dd87bb0c3631dc1828ba680530084014837b00ba0d841ab4029805200f62f189b8805326fc02e8361004227044a789b9007a20c43c1899b10b612a45b0844b051602540cc80290716242c0e58281060a2e52014cb61137e266c439843511fe1ebc0148096807b311c5a2813509ae09cc5e88259020e35f405189bb1372174c10385bb086a2bc45ab80e70c96306c47f8d1d137e01741b080210fa234cc6ad816b1b562efc318847101322fb469d846508ea2e94203809f033200f403787af08ae27c459d86bf027e32b4298409f804201744df89bb01ce10d44dc816b1ab6311c094809f1a8e352458a86bf05521adc1c585f1176e2c4204fcdab0fa2347460d89bb0c96174c5a2813517a2028c1038b5715e22efc318809904b2041c6be847117da34cc69d847509ae09cc2dd8465174a101c4f88456812f0c8c2ab842d161500a64df8831129e11cc36c8028812b10d44df8bcd02520b2c057832280df) (q (ReplayFast.packedGroup 6 0x27020a4c96f1381002600489c0803b00744e0414787d627020a1c203138105061fc89c082770dd44e041358ca22702098c425138104be1e189c0825704ac4e0411d88ba270208dc33b1381045e1fb89c081f332e44e040f5939e2702079c2331381037e61089c081bb1c3c4e040d195d62702066c673138102ee26489c0816f136c4e0409b89e22702046c7971381021643d89c0810724544e0407f921e2702039c605138101b63c189c080d321cc4e0406592962702031c9871381018630189c080ab0154030805300c6130426682d110b6019438685730d4623fc21a8011016a198c0148b750dca345c16b880b03b206944bd82830ecd019602a89bb10aa21e4030806300ca007c02940658ae613dc04282a080c72f54029406180a62f54439894f04da014c00f80b480ab014c4c6865d0cd619941c38ade80a70e4400c40438242062c05d4039898601fc4de402f90ae06d2014cd2f0119009e4358a67018a1be200fc9c100c626ec38689bd019a180c3028ca3003e1e0c01380290a2e25dc3758b7a8053018c4dd89b90952270438689bd131a033430186051946216c00f87830826190c4198827105e00e42bd8431072a264c01784d10d7611442d4896500da2d02013c06313761c344de89c1019a180c3028ca3131a007c3c186431066104c25489b906c2009c03189bb0e1a26f44e080cd0c061814651898d003e1e0c321883308260d1c01581f5038e1172013c5df0002302c28b89d71a79007e06680ef004e018c4dd8073137e0b34115801f076e01a42ca8db90052015200fc9bf04560b3403189bb0e1a26f44e080cd0c06181465180ef095226e4021837d0b86014c00f80d10e5a071c1e8887308ba037c124857b0829010e4df822b00ae0b3403189bb0e1a26f44e080cd0c06181465189b901f21cb44df885b00c626ec38689bd1382033430186051946263425489b909a221cc0218979010615ec21883950a7e1a242c785911ae6226a021c72d1382018c4dd870d137a26e443989bf076a03cc1158057059a03343018605194603bc14380730086018403189bb0e1a26e44e089bd019a180c3028ca3091a10c41374061854a01844df8001075a1b4c18c892b004a019414b835f0326256a030c517086209ba021c9bf059a216c03189bb0e1a26f44e080cd0c0603bc2548043091a10c422d852300c234c2021c9c110e61cb407989bf059a216c06680ef00c626ec38689bd09520a9408b872d138221cc03189bb0e1a26f415289bf076a0ec41158057059a0334077828700e600041d686d3063224ac032845b00860a5c06e81930a46026c4ad80b70e0603d40fe41178a2e10c422d852300c20a2207cc25f038e1174218826e80c301840cc89dc81e726fc11582cd00c626ec38689bd13820334301860501de0d1c01489770a2e1234079872d07620ed415283ad0da624ac5b6845b052e0d7c4ca828881e726fc02b86d304bd033603189bb13821c344de898d137212a4351867480c727040b2896f019a26f45ef80ef01f2206c58189bf045603bc03c89bf052a018c39680f281f303344de89c102ca2f7c4b7829501f21e0c12280ef12e203ca066c9c112de26e42fd898d04ee1e5c3cc80cc80bb26f40be805c822310d442d8b770e9209c43cf40878c060fba02dc05b028225e429c40778a1e021a014c0770051043e4e0898d01c7038c4e0410d8ed62702079c0e7137603c44df8057017e05f416d81db01e61be469c802b086e216c25480870a1e2ca2047c0e7033a21940474043808626fa049cd9b1b56024a085c5d31371002647e800881f3270407780e701f209da084c947138103e64b789ba81d31e3c4e040e38f1e06ca06fc873191d035e17281e081ab2704438886d01de03464bc896f003d032e1c5857302d9032632a8693012f025c0b940c18566361a027cd2f01d5011e0608047009e2b2a060c4c509822bca047c17d011e27aa05ac8ff086a1a8c38487328157002c00140a3883610fa04fc9a915560d142a8856e813305744dc406f801626e42e98bbf180a0064037864b09c50256395873f0e7a1ebc25784ca81231c440a64083938221cc24682cd021621c4369846e808f1314260886a801f26ec0078079057603144d681990e1a03c45ef82cd06ce011c25c8c090dd626843b18af8808f23fc4e0800f00f20aec06280f117be0b341b389a10456020c33580468107020c3b18605137215cc5f94083810615cc4dc4047808e32d2007c0c501e22f7c4e089bf17aa16244dd870d129e26e44398013001e00542e0821f04da198426088ff01a61cca046cca301d50206048808101c5009e013800a80d726fc166825c80d326fc0dd8068806f039c0ba403581e23132014c0c10069009e02280271379008600c878f12da26fc249847f00b21f6414f82628017023400584ab013e305a005c08d005203244de800b06c20be40b388ff0146242c19f89b880170064010885f001627044aa846b0dde1b345d586130c2a184447f8435034210e455c8099137100a600c800b1756184c4e088730efa25b423580210dde217c0af88ff118a0684018400b819226f44df802900160d8417c816711fe242c4dc833f0145002e0108ce1001600a44df80c9137a0dcc04f80aa801700a404f80c9060233346238b4517a209645df8569026a26e42e980df1afa) (ReplayFast.packedGroup 6 0x465958004800700444dc8055095201b4006835d014e02d404380030286328c15886c88043001400cc3b30305004600289bf076e015c03581c5137d003600f8004801700140c280e10116014a001c005003e000a002c005019a26e2002c01100b200844dd80e7001601a400c89b90062187c21188ef000a00fc006802f0242150c04f85cb1ba6166429b80d106221b3c38c8575148a1cb434980bb08fa049c1b68bdd0106215c632402f805e0064018861f004226ec02c8011137200140198139001a039c01f88ef084601a45ee8857106e1c44080853d0122036401c80190062187c0198069005e111c22a83a880731c9458f8062805f0064018861f00b200444dc800d11de01a41c58bdd005e00e41d586910b0e00c402c8011004226e400c861f000a26ec01980e7007e108c477838b0b322f7441b800902c204e40068069073214f402688ef0846006446588f711aa1dcc38b871d0e3e1c941a28a1d028e14cc274404d8122018c36b804d0212073a017c03100b200844dc80190c3e00144dd80e7007e108c477838b0b322f740068725005e0d12031c725068a11645a44033801a26e401888ef0846008402c80111376039c034801900c60e2c06280c70b32103c42b800900721a444278199056603b406086d7075601340848587039e23dc0194063804226ec07389b900b200c400c842311de11b424e85430e62003430f80f517b900e641b800911de108c0348b0116b6074c2e8812b0dad003601089bb01ce26e402c80630022366c0188005007e002c602814b07da041c082864b18720fec5a280950b762efc5e885690032187c3e888ef0846347c0858c1b15e212ac25384a9007200342d98c471ab608d413c822d16ae2c3c238815708da2fb45a7849d0232150c342403f91de006425787170e3a051c01f84ab0946291404c403f895e1c5c00c871d028e28743bb87750e3e173c2848a0f11de108c03484470eda288c274803f07161adc1cc80db0a7a08ec08480bb114900fe34980970031001601089bb01ce02fc18780930062006430f802100b226e447789bb07c2039c0ca8a0700f60c3c0028507005e2f72018c0211376039c00c806f017e0654187885f086a024c0188a0b046e017c26f803f0b6e0442018c019088e23fc03e86ef00d200c445e85b70409028605e89c0808329f44e04005937601a400c8447006202b4197832d046e147c020805f06f626a41a280051bb204342db8560812700642eb85b1019101ee4dd806900320454090809f17d216d446280ad065a04da037c059015603fc031800b180a052c1f68021020e04144dd864b18720fec66685ed1a3e00446cd8b45012a0ab405080ab0fa22f445df810b18362bc400c844716ae01bc17680b9037a0fd404980fd01f623fc03e813108410046010807b002226ea03dc0690032111c05586ef11fe01ec09788c70b5a168c443888d073101ee05580bf06e61212031c07b0031016600c807b137d008600c807b137e00841158a2d007300e41e040218032111c0348021089e1bbc42b807b137e03a4198829f0b4202dc36982c9045624aa010c019088e03a4254807b137e215c3778331053e044c13b806300ca042439685a100d20b24407822b07ae068c4dc80590042270202cc261038e016408e8b870a7a142c28689da82271cb400c85a100f603a405b86d307ad04464d4810c820b2d5c082410d80d20064223861c820b002c6028b4515e22efc10a41019372108c24e83ab0d2605cc0cc8857018103d638580d306d50226172808905ed010e47f84c1086a010c08840b981720bcc4df409f8316150c04f407785a200ac03b40df937a039c57340d5855a053a059c1df03ba13e2053c5730fee077446e4029805226e2050cd1f137e176c0a7409d9376306c109409b88d20ce406f80d4812b26e45df839d0402174c5e8856903de027203ec55111a21b3455a407b80fa0e444de807b017e23fc05589b907162e5c5d5844700d21bbc42f815f0202025419f8a89135202cc0ee8c9b156901f61c889bd00f602fc47f80ab13720e2c5d580ef022630fc2168655033208f442784ab10be142408080951a0206ba03dc9b900f6107408f8115175603bc1c8842b0a1201f42558a4317ce0f8a03ec07b08560e445d580ef1372217c08f8115137a2e5c5f285b9179a02ac3d084af0e5625fa03dc85f013626e41c889bd172e111c5d780690dde028403d807d02be0d14214826c81432eac22386ef172e026c22087d903ba26e41c889bd175e2f9405085a1133603d469783228143305c053409b80d226e42a188d1189627e4512811680a704f46b540038006014c25f809b1372178c4dd80a1020a1a8c2188708820b26f40be807917c2034a029c003020a014c5ea80cd137104164de8bd50137006404d86ef172e057a064ca0f0191040e2a689c0804f009c4de4037806e26f2043c9bd010e2702050c0e7021900d6022803480a30114028409b8032111a001c09b0142054400c80031372040608181050f3a10c40808a45012a2d7a0a8c9bd11fe041408089b90bc629144dd80e7137a05f45ef8bd505a201e443583f110b606645ce409b886223fc2bf86a30ec210f425e89b900aa1adc04d85870b162ebc034820e829b26f45878bde808b011400540a18142002a0a5c00b180a135c1cd405580aa))) (q (q (ReplayFast.packedGroup 5 0x21aa005c4a900161c2c539800c801f35bc07b400d800e001400189bd00ae2404073817d086a365c65880d300be01e45ef800900ee08e4125886b13720e2c1a7834b029a08342f2823f036e2aac3788d1507b9002e0028007003e36ac385801b137e0b6c00189bd02fa0114073829300ae347c00c86c100d21c54389800d001e366c2ed8015006e023c05280750df205dc3e781b70352026c14b802500161c0a00ac007000a000c21a870b137a0114666820b188e30145ab85c70736041c6be85ed1836039c0be8125013a074405880d5004221ac0cc800700062d5c3858ccd0e2626f4022864b180a311c4dc80af1a5e32746518acb037a0c7406180148043001403c89bc803f007c0038005003626fc00189bd02fa1c54389800d001e00dc56086f8803f001c0028003003626fc4de87150e26003400780e702fa007c0cc89b911fe10d45398d2f098e328c45d80b304ed007e4358ac10df1006e0038005000626f407389eb1372001400388ff000610d44de80e702fa006c0038005000626f421a858d14e6039c0be823d194602cc0cc807910d5006e263819900f221aa00cc007000a000c38587130e2a29cc4de80e702fa0d844dc835b10f20c1418186f9006e21ac13e8199032e10d447f8d2f098e328c565855d05a202cc4ee802113621bf40994017800e00144de80e700f22f7c16883f0801b05240064007800a001c5ea80051376007c2f189b8802b34cc69d803c8027001416f8018801b02dc13b4009800a004c00a80f10299001e4dc89bd094e26ec34f848702b1000e001835d069226e2001c005137215cc030807301de000c1ae84c10312001c35980a30e2223bc04680850d9e03743838009001a01fc4538306801b040c15283930282042403288cb0641001e0398061000e26fc1ae80a0800f00344dc800712f22bd40348c7b0169001e0028487063626e42b9835d031203bc0038081137604fc4228132800f001401782db00360aac18d8057001a26e42b9835d03121a8c24389bb01de000c00486b7005a005c57b86e9038e0d94018872d0212019407c8127028205144d488cb0a22001c2d4884d001213046b94031800a0d8c1af8365038e085c4dc8573000601a416d80ef06360d740c48057090e26ec38080e3062e019c1c986a10112048c09e8bef04a6035c1bb83cf052204b440e402d800a0b6c648833900760e4c1be872d026a0394068401b800a00bc24389bb005a00c40df801b0276043a018c005001a1a8c4dc85730d6e01a416d831b00ae0d740c48487137603bc648833900760e4c1be872d026a038c23480f30456016a017c07300c2328c4dc86a30085) (ReplayFast.packedGroup 4 0xc4de800913720c0c000817d01be10d442d80e710d6032c0cc88ff0252011c06983611a320d6c372800d086a1c2c054400d8372003a005c007000a000c4de817d008a039c004851900a210d442d81c506c20b6c47f800b000e001416d800906c2071400189bd01ce05f402280570a3200d4028870b00222db40fe8339019e05dc121400b801600343af840b0e9900360ff802b001a012443a400d800e001400189bd02fa039c4dc80df00f221ac065819909a603aa005c007000a0b6c1b081c5000626f4073817d008a015c3f1851900a207045bc81fc8013002440f800d000a001c0048003137a039c0be801510d6066406f89b9001610d442d8041137e2ebc3fa8baf11fe01a40114015800a000c03c89bc8017001c0028003137a05f4073838b00f205b2004c009001612a442d8003000a001c4de80e702fa01e443581990e1a2f7c1c582e711fe32d2004c005000e00544df8003137a039c03c800b0952216c036882510662f7c063800907760b0200ac00b001b001c0028003137a039c0be870d00f2268443589b90332013a005c8170006005c001800b137e003421a8a73002a00140018079137900560028007000626f4073817d10d606642c680b3005100360038005137a039c4f5400b800a001c00189bd01ce05f4005819900f2)) (q (ReplayFast.packedGroup 2 0x1a8c08d4003937a00145ea8001800e001400189bd02fa039c00080270332002c4df80df086a26e400680cb00ba0d340048711003900260038005000626f4022817d001a039c00080270012017402587e306c2004c0cb82d10df9003600280010012000c4de807500e2087a000c005000626f403c8007000a) (ReplayFast.packedGroup 0 0x9b9000a00040018bd50ae6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000800000008000a000000004040800088024000020100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000800000008000a000000004040800088024000020100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000800000008000a000000004040800088024000020100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 74, 77, 87, 91, 107, 114, 122, 157, 159, 175, 207, 229, 231, 234] 0x4a00000800000008000a000000004040800088024000020100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c648c7)) (.fork (leaf 0x101163) (leaf 0x120810))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1cc31833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde1ac33863)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x102145) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c629451883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x15a2744680d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2d452895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da394718c5)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a62cc49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x14227c4e89b)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043c871) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12222408809)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11e80c)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1181c7)) (.fork (leaf 0xea1b432845) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x1422744c821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x15a29416825)) (.fork (leaf 0x1762cc49833) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b45288d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ce394718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1b235c6a8d3)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622a453889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc5a839) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc56891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422744a88d) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xbdd742e6)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde19c27847)) (.fork (leaf 0x16e2cc53897) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635469853)) (.fork (leaf 0xee1cc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da39452865)) (.fork (leaf 0x1762744d88b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10215d) (leaf 0xb4d62234)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c43786d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee3646b857)) (.fork (leaf 0x14624c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2d459893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11f80e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0x19623445883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1422741081d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31833) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x6a054)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbbd702de)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e334658c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x15e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2fc588af) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a472865)) (.fork (leaf 0x17627c4e89b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da394568a5)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3646b857)) (.fork (leaf 0x20220438841) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc357f2fc)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xced96242))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744888d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c234466851)) (.fork (leaf 0xf21d439865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422644a889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6388f)) (.fork (leaf 0x10616d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722a452889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x17a2d44e895)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043f879) (leaf 0x12d82a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744a88d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b452825) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f636c6585b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x20238460881)) (.fork (leaf 0x15e29c4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x10915d) (leaf 0xb6d66234)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1d439863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x17a2ec5a8b3)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15224444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f81f) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc758723e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c638c3)) (.fork (leaf 0x10c163) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1a233c66891)) (.fork (leaf 0xe618c29833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45282d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x115623444))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3344684d)) (.fork (leaf 0xfa1b435865) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2023c440871)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e43a859) (leaf 0xf15db256))) (.fork (.fork (leaf 0x105145) (leaf 0x5b036)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2b44680d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2944a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d432835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc5582f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2744d893) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x17e2ec4f89b)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x2022043c841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc2d7e23c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232463889)) (.fork (leaf 0xda19422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2744688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2cc52895) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ce39471863)) (.fork (leaf 0x1722644b889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6584f)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1be33c4f88f)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744a81d) (leaf 0x128649276))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x13e23c4580f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e478881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10615d) (leaf 0xb5d64234)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c436851) (leaf 0x12789e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17a2ec568ab)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ae34c63897)) (.fork (leaf 0x18628c41803) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d4598a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc658523e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c63847)) (.fork (leaf 0xda1a432825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844e899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x130830))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2c45688d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1a233c668cb)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea35469895)) (.fork (leaf 0x104a07) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x17a2744d81d) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xbcd722e2)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 3 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b43582b) (leaf 0x123816))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda19426845)) (.fork (leaf 0x1722dc53897) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a824))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc78881)) (.fork (leaf 0x1de2c45782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1762744d893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11a804)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2dc578a7)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c63857)) (.fork (leaf 0x14622c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1341680d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc4581300)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14e29451883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2b44888d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622b41882d)) (.fork (leaf 0x1722d452835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d439835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722c454889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x1ea3545a895)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043e879) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x14620c11803)) (.fork (leaf 0x1822c457891) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc0d7a2f2)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3346588d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c4d85b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1ac32863)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x85)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17627c4d88b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61d439863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1da2b45588d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16e2644b893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xee15c1b817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc7d8830e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10a163) (leaf 0x120890))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61dc39863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1da394668c5)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3746688d)) (.fork (leaf 0xe21b43582d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee1cc33863)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x106a0b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x103145) (leaf 0x5602c)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb956b236)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de39c5786f)) (.fork (leaf 0x16629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2744680d) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2d44a835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d432835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc558a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb155b2b4)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x17a2ec4e89b)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x2022043c861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11e88c)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d436865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1941a825)) (.fork (leaf 0x17a2d459835) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1da2b45282d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ce394718a3)) (.fork (leaf 0x1422644b889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b42682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722a453889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x17e2bc4f88f)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x17a2844e895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11d80a)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f478881)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca31452865)) (.fork (leaf 0x1b62744d88b) (leaf 0x139842))) (.fork (.fork (leaf 0x10315d) (leaf 0xb5563234)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1622bc568ab)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x18624c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2844f88f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11f88e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1b434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19623c45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x202384688a1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0x12c828))) (.fork (.fork (leaf 0xae12423843) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3a473867)) (.fork (leaf 0x13a26c4681d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1722dc59897) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023fc7e881)) (.fork (leaf 0x17e2c45782f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb355f2bc)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3945a8a5)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b448831) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc3d802fe)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2744888d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2e45a835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc35867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba3544e895)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043f841) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a2544681d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xc05792f0)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1ba3346588d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238440861)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11b806)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762d459833) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc758730c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x15623445883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2c45688d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0x104159) (leaf 0x1be35c678c7)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021e434839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x109145) (leaf 0x6704e)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1422744d895) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xba56d236)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 38 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce19c23827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6585b)) (.fork (leaf 0x13e2444788b) (leaf 0x105603262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1722d41c835)) (.fork (leaf 0x1ea2d452835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb255d2b8)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1f636c5d89b)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0x20220438861) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x19222424809)) (.fork (leaf 0x1822c4568a9) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc357f23c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b432845) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227448821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2cc52835) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be344678c7)) (.fork (leaf 0x10216d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622a452889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1de33c5788f)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17a2844e81d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xbf57723a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba334658c5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xbe16c2b853)) (.fork (leaf 0x16e29c4b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635469853)) (.fork (leaf 0x1ee1dc39837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023c460881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1762744d81b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10815d) (leaf 0xb6565234)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622b4558a5) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2ec578ab)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ae34c63857)) (.fork (leaf 0x13224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc6d8623e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1ca1b434865) (leaf 0x121812))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e899) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646a859)) (.fork (leaf 0x13a2444688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xda19416825)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622b44682d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e639c728e3)) (.fork (leaf 0x117197) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1be36c678cb)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e634c59873)) (.fork (leaf 0x15229c52889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43a85d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4578ad) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xbd5732e4)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x123896))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x15e2ac5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239452865)) (.fork (leaf 0x1b62744d893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb4561234)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be33c4784f)) (.fork (leaf 0x108a0f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b45582b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de39c578a7)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0x18622c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc4d82302)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31827) (leaf 0x122894))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de39c678af)) (.fork (leaf 0x16629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233448851)) (.fork (leaf 0xea1cc32835) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1de3446784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1d22c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee35c5b897)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043e841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x101147) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457831) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17a2744681d) (leaf 0x13c848))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc157b2f4)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11718f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xea1cc32863)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb8569236)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61d439853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2644b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1f63cc5d8b3)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62d459893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x122679082c31e45121e325873a89071e7c2d485e488531e7c214447f834611f60ed82a688f71afc5b986c088c3178c22c81a303b6108423044759102220c56b4461854e1fcc423445b92c225341cb445995861a5c5b9869488af25645644455958e21cc5c6887088a31e7c212441988322b2221bcac706422cc418e432186422b1a216c48f159510a62128101072e16a44b085e4884f20a43f68848884b25342da85e4884721d45c488788843221443f82a6883f12cc245441791fe105a20ec94712822b5a20dc34d069e0a7a20cc25111b6105e48182a6882b042c08682a4882312d4245440f9146229c150440d8916102e1a48347053d102643b8ac684a32b2446b825111b5101e193832d054910167a08f50861f0c3c6df4403861e36f2200c30f1b750ffe1878db887ef0c3c6db42cf859e335a1fac2cf19a90fce1678cd287e30b3c66843ed859e333a16fc2df19910fae16f8cc687d30b7c66243e785be330a1f1c2df19810b861708caa87c30b8465443df85c2329a1edc2e119490f661708ca287af038464d43d5862a311a1e4c31518890ee618a8c4287630c54620439b85d23092183c30718290e461838c1286130c24603431986123012172cbf706320b945f4438f86322f921c6cac1101d0e2e560853c86f702541afc3cd01f90d763648b570d8d0d661a1829e86ab19043634353958e118c16c831a867b1fd44f68826867737446e982db901a0b6c563430f9b660abc6da402981fa00a4081430595861a745a6869a85df307460f82e78af22b22170cc9f055a328216fccbd0c9a32fa16eccad162232ba167cccb05723332076cc8b19122c2463040eb81d631d2070c0e1190a31d416580e106260c5464280ed186e311c62c80e1062a0ba464280ed190e31b46378c6118aa311419d8c348597312c5838c4c81db31d46168afb185d038619e80e1062a31241898c3b061e30ac1838c1b01da0b7416f82e105ce0b3c1658f4f1e9a2eaa165c2cb17710b3e1678bc685cf0bbc5e842e185ce2f7a16fc2e117dd0b7616e8bfe81db0c1460640e1862a0c4c17483070612317462f8c4b189a311c61b8c39185a309c60a8c0701da0b9416f8be717d22f8c5eb80e117a903b65fb80ed17e10cf618a831305d231c46398c61066231646238c390677309460e8af5183d0cc66308c4b1606313218cc31917a60aa45ea431985be2f5a18acc3d056a30fa189c2e9061e30a2174c313062a0ba417282df17f22fec5f98be717d22f8c5eb80dd17a90c561848c0886270c1c60b430f861e0c241828c0a861f0c1c60c430998020acc6014307981e0aac608430585ba0ba45fe42dd85c20b745f642e185ce0b845ee42e785de0b9c5e742ef85de0c147a68f4b17510c161658bb685df0b3c5e242e985ba0b945f542dd85c20b745ed42e185ce0b845e642e785ce0ba47a58f49174d0ba61658bb485cf0b3c5e142e585ba0b7c5ec42dd85c20b745e542e185c20b947a48f4717490b961658bb285c30b3c5e042df85ba2f2416f82e11e8a3d0c5d042e185962eba16fc2cf17790b7616e82df1e8e3d145d142df85962ec216ecbbf059f2afc5dd42cb95762eb2163c0091696002a162c0091692002a161c009168e002a160c009168a002a15fc0091676002a15ec0091656002a15dc00515ce001a15cc00515ca001a15ac00515c6001a159c00515c2001a157c00115be000a156c00115ba000a155c00115b6000a154c00115b2000a153cac1157a2b4a152cabf15762b42150cabd15822b3a14fcabb157e2b3214dc00b156e0022147c00b156a0022145c00b15660022140c00b1562002213dc00b155a0022137ca2b001509964c5800a84b7260c00542579046001a12ac821000d094e40f800684a3207400342319036001a112c819000d088640b8006843f2054003421d9026001a10dc7e3000508663f0800284271f7c00142118fba000a106c7db000507ee330800683cf197c00341e58cba001a0eec65b000d076e32c8006839f195c00341cd8caa001a0e5c653000d072632880068387188400141bf8c3e000a0dcc61d000506b62d180068357168400341a38b3e001a0cec59d000d066e2cd8006832f166400341938b2e001a0bec595000d05ee2c9800682f3164400341778ac2000a0abc55f000505562ae800282a3156c001414d8aae000a0a4c553000d051e2a88006828b153c00341438a9a001a0a0c54b000d04f62a480068267151c003412f8a8a001a095c543000d048e2a080068243142c00140e78a12000a071c50700050386282800281bb140c00140db800e140400240d9800e13fc00240d7800e13f400240d3800e13ec00240d1800e13e400240bb800e13dc00240b7800613bc00040ab800613b400040a9800613ac00040a7801213a400540a589a60022050c4cf0011027e2628008813b0f6c004409b87b20022044c3d7001101fe174800480ef0b94002406f85c20012036c2a7000101ae152800080d30a7c004406382920012030c0a90009017e04f800480a70274002403b80da001201bc069000900a60318004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2b12151c2bd0545174634e8ac28a4b1a5c56144d7858a2a8a191c323158d123618d8ac6858f0b1c55443df891a2b2a1dcc2ab0ac50c2616384d68087010c2928ac2816b0f7c05a8c9301da32246458c950c1631d463c8c6506120b2e62585b7189902d62e883b918ea0b2c2e880b50612319c62783b10aca0bbc1c883190b360e3c5f08aeb17c50b2e6308c6505960c2205acc4b016a31322ffc1d10512097a2fbc78716ee1e2a2f9c183158517c606380c3053d17863cd85770bd10eb61d68945072d177e68686d51a1d1436154882d0a6e14321aac6cd06a91766486891515ad166e2cd8bf487730ee463e45918b223c5a2e9c5911e2917461dc8c7e85df0bbc61045658aca30c22e7cac5012a0a4c2bd45cb95921fe44ad88d68b932b241d687f911bd171e711832f1c4916fe6ae87511abd169e73289051ccd169637181c5054e0aec15245a39b321f0c6cb45a19ad635b46ae8d5f1aa22ca46a4459f9c46221c712459d921e2b5a2abc73b1589137e1c98b01073911b63df878487af11b45108ac6879310842ab82a68737032412f4331920223f456b431f88d6057c21e43158a2e2122189c4df15950ba632586be85c304f40a3884685bf0c7c56342dd8552143209bc1370c722b0a167c8af11560a82083c10115f2041a075ce2306723892070c2dd0b3a0b3c16f830719760b841e4839b01c20ba418983151936322464e8c4b066203ac6268c8b0b8e307a075cc25187203ac6258c8901d230b2075cc47186a311462d8c6d01d632021cdc39b18aa0f5c0768c6887930f5c07683c918da320c0708c9c8b3b05a467242dd99f233dc2ce8ce705ba33a22cec307196e0fac1fa83e182d2338a183c3e10b3a0ee46418307079231ba2cecc99077231f463a8c9719162c2c64443b9860e31ac634833106130b94628430785ca0e6c62b42e5877216742cf83070612166c172459f85de308a2cec5651865166e5f8805d17e516666d282bd1b4d165e6ef82bb1bc1165674a83d31d25164e7748a111dcd164678984a11e2115fe79882c51e650f5679c82c71e750f261cd8c5b07aa15941898c3687370f242bf82ef073515fe2b28c3482d333640b48cd90cde336a0b4cac302d2336a2bdc227158915e6562864b0f721d0a127cd5d049e357a2b2cc2d012e30ba2b0cc891916185c30882a68abf144c2f2455d9062253428a88488ab70b4415845598a321a7a2abc7f310a1154e25084948aa31d343a584208a9f169c289850c8a9b1b0c2a2854b82920a9a2a4c8d51591151e0e38ad48a8b1afc0e486c28a871f1c32286be86b33994733891715910cfe19f835889231244565407786d201dc1b745418d322b0a250c4a1159514f630282a68a7703241e28396889711042258ad48a4f113c0b084328a1f110c2268ad48a17225444f82a68a132b2446d8b8511b9141e46b8ac88a0b184c30a8ad68a0727bc4f589e913da0a9c306860f15ad140676889f11da512fe20b836b08b7244c48c82a6835325944b98ad680bb017429d8ac6806f15b42f240338e061c04018c82f054100be78c84c11e3500b63ac875315ad00963ae8ad6804700bc5618031005a00dc01982b30046009415481a907860414507879f08b6199c265445b95861e7c25f84ff141e1164153862d0a02116c56587e7109220bc2754501854215b456444ff8ae62b2227ec42110950c7618e8ac689f7344c69444f99aba08f46af44f18cce1e3a272c4630861136e46f8ac8899f202c264ca1f08a912ce23284308853277c5c489e2884f1324561435b8c5a1892132cefb05823bf20dfc179032e18020dcced11da627e44fd82a6835300bc5618a0f15f200ec0118427064210dc16d8ac7063a10a404b802f158600b4018803700660acc01282a903520094011803715f213dc01d8427086e2b1c18e8a23085200b4018845b005e2b0c01982b305521e7c33384db08b2132c0cb82a7159606fc564856d0fe6212441782a10372070c27241bf95f2009427541a986b61e7c5118ac509e20e4c22d84fb03521164562864b1586199c2da84b309961a642f386d3032e06fc15384dd099e27744248847151229ec417826509f113ee22c8ac509e20e4c325845b158604042d5866709b6132c34c81970c0e18240df82a70da6137426789dd10922a2453d882f09f32b5c1508a9702a21e42213c429005e00940198af9158600c415982a9141e116c2138ac889e31f1c3e48100884f123c56185730ada109c3f984f1054e0a8436686650d3513c6247857309e113de57b810089e315b421387f30542189c15341bf958a06fc0e1874509ca11fa277ce411ca1138e74f82bf1d41118678e84e288530094011802d006600dc018802f15862be4214803b05660aa42288393012e2bdc2778ac31592116c3cf85e50b5a1f0c507846089df0d6c1904461958a11642308427054219140df874489db25d4275c341072513a63a28ac489cf2b1c235831c89cb136426e89e08913122479344e389123c92270c9eb13d22b5a1e7c981079e2b1a26fc4951646122a26ec25304ae211a26dc79f0b52179a26cc21d043e211a269c74b0e89133e3f98ac889972b0c34c81cf0d2d13260f281db0d29131e2d28562898b18cc15344bf88ae120a25ec1d7092112e637a8624890f2a2c24344b38cce1ebc251c6cf0d8d123e4248b8d108d) (ReplayFast.packedGroup 6 0x12242e983e108c20f52452c74d054d225e69d8d50911f14e42674889855e0a8243dc51105b921e60fd81cd0cb521de3fc88759092050c428487182ca21ae224843290d3112418f486395921fe453a8506908b147c50788489087256428f883b8aee1e9c2f2482382da20862358430903f2b14325858b1516155a402c79f1009207656485750ef5206e30185710bd120663b38ac4902f2b2453a85ca902b1e642784813891612d4562480f817202f414f480d8c86196a402c6670f211f9e0af84b28fcb1fdc4da4759959612d4189471788421d6438b47e38cea05943c247e18f0a2dd43c547df8b02180c30047dd943e0ba23edc51505b91f66339867105411f3633a84328f97058414f47c989da1d5c28c865c8f8b0f0c059839e8f6f1344313821f0a991ec6336866b05411ea628b82dc82b304b40ac86248f3b2b242b78a750ef51cee2f8873a8eff29d43fc89b88efb19ac1ad477b95921fe438247798ae6180c2f444d3958a190c2694777854e1084400862a8eeb26fc4de87f50c6a0a9a3b9c99113260a823b8c7ef0ca11dbe0b6815f15861e64337878e8ed3111c3a147678b021d863a6875d89d22dc432b474593221d123abc9ed13de0a9a3a8c7ef0ad11d163f885688e8710cc58d843a8e830b5c158473f959612d4245873d83da07ac14f41b3831606be0d781b305491cee1e1839e8e6f16e41dc472792b62b2238bc4750ea61082389c8050ca11c3e106821913b5086e10d821113b51c36738870b9cb21c267218e488e0b2b244a285068dff199c3cc878c8dfb19cc2e287848df3391c72d46f39c8e395a33fce271c750cee19d8e128cfb37f470945999bfa38622cbc5990b2d19ee6b18d768cf3358c6be46778afe35322d2cd371a99168e69b8d5287db0fb4694416982d234122cdcced1a09164e0b48cfe87ef33b467f43e7872219fc71443918676168c70a433b86760e441f383f71b910cee19d8dfe8723164c1c8867d1b1d164e2c8867b1af116462c786791ac9163e2bf86771a9d15fe2bf859b1a7115fe1f685931a550fb61f183ed1a290f8e0b483e31a0105a61ec816919dd159636d81bd0b4912e63388993055a191c31784b88a7f1f342c743eb8f9a14fa172c2e507d50c661728c79063215fc64843d985ca0f642b28c7a84cb09942c845958b2a1642377cecd1db11b3e75a8ec28d6b3ad476046ab9d061002354ce631ce91a9e7308e748d3f398c739469d9cc239ca34dce411ca51a6670f8e328d2f388471946959c4238d2349c3f31c110c3e6c1830e8d233614187468b9ab635ba344cd591add1a1e6ad8d708d0b34c46a140e181c234821fac0e11a3d0fae63c83d885cb0fac1728c5287d7313c63343d59e520f521f0cf291e5d02d605a8d08871f02d468340e1816a03846854307871e33c205ac68507c20fd41f580b5060e32e2342c38f19e91a0e1c78cf287ab3cb41ea44899e3e12222c8cf0d0b21174e78485d284cb3b9413245959dc60992201cee108051006748840087ff3a3c1ff44e39d1a138c2ca8e9889c7138c752467f9c22168e19d8dfa87e7373c1f943f19b9a0fc21f4cdcb07d1165e6e383e686770fdc2d185971b8a0cec6ea45978b2e378a2d1cded1bdd0c3e6ca830e87b7364c1ed43b19b220ec22cccd8d07210fde33e83f70b32362c2d18d9a8b3316646d4467d9aea19ee6b086799a9619de69a859b9a4e164e68883ed99fa0f8e0b48cea87b3323c18c41698afe05a41f683e3196232341ec416982d233722bfcc770acb313c63142ef97c60bba202cbe105dd0f5620283d50afe3cda1eac3d51e7d101620285650afe3cd22b2c3d51e7909961328ef90b263bba132c2651e05100e2018ef70b263bb2201c2651e01100620085951d3910062718ea887ff0ffc2ca8e9a87ff138c75343f387e60ffc19d8ddc87ff165c6f543f39bda37da1f8c3f107e60cec6ed43f38b2e37a21f8cded1be90fa61f483f1067637621f8c5971bcd0fa66f68df287cf0f9c1f4833b1bad0fa62cb8de487cf37b46f8430f861e0f9c2d18da287cf16646d843db88060f6c2d18da087b716646d743b188020ec42d18d9e876316646d6439187fe0e442d18d9c872316646d5438f871e0fcc05a8cb507d10e3e0b48ce086330c641f883e707b632ca18cc16919bd0bbe1d8856505de0e4418c838f0b35199677883d71de5103656584b10819198e56584b50819049e156816b027e049a2cece651cce0d642ce4569855e20cc40387e48ac70aac2b485628ab70aac03e80788ab30abc2ad454f95861b442ac4505855602b404780788a070aa42a7435b855a0d6a276c9e913d6141428140378b5a00da267c4cf158d0f3e1e784ec898f0aac263466195960d2c208433d85760cf220fc41f1595197e1b98af906d919762f38b5b0bd9061e5618185161a061a27bc4f70209124e2498aca8917122c5654495892a2b2a32dc7431589196639f8ac48caf1d0456246558e7a2b12329c69f1585194615787e485870b0c54844d190e22b1a162c2c509a118ee46e8ac88c73236456442b1855e0ac22c6c09715821632318c8db1591155615985548847108c563462b90f62b1a313c875158d189615681268c470ae43314621855601e230fc2a90055062e0c58ac28c3b06045614615830e2b0a0c4c1891585184e15686248c1b08b456242298452))) (q (q (ReplayFast.packedGroup 6 0x17924f9c1df04bd27360088017067e0b441df83688ecf2b1c56287670846108438b86430cb6273c4e6845491b3100446c43e9880227ca1d8c3b107d10e3e1c78d1a93af02d468e48d993ae27d21f9c9d71d7d0fc61f888d907e6382a566c3f11c0d2b061f88e0487ff3a041ff4a2b9592116c37086dd0b391eae13b87ab158510de21b8a2a8eef1ddc5634abf88522b1c4f189df14460b6c18d4aab81a22aaa559c95915651c9e3df8726957b02bc4c048e59052239237dcacb0df61bb4409475193221d4255cc3d708752a4e02a8a92949314c4524450d8a2e14324e4c9c915910b961728ac48e8b22ac3a2459b880a166a52ac6f114a92ade158829e956715dc5594ab58a36213a559c7f914ea2382558ce7f07fd2abe135826115a92ab63dc87b695571d5c31a89b8955308941534aa3828a04ac3644a9f843e0a9a52ac56f14a92a6e1e2839e95331fe4422410382062bbc0824a958b2e27ca549c0af02ba25fa548c3e307da13ec4a08cfa93b339ac4ec84e39cf6138a542c79f14ed2a0e53f8784950317a45a685ea928f1b444a34a7f8e061c041504115991604546444a7d8222180253bc78916f61e1a535c59f158d29a67118b351c49299e4588ac8806320c4018449395960f7c59c849294cb2b1c4ba8a638a72189a530c7ad0f2e1e2a52fc78516c61e3252ecac51a8e16fc52dcd511acd296620189d71169295e366863f0d8d121e2438ac4917b22e445e82a094ab22f42c483b8929711144a545a19ada16846a38d5094a71d5c4f14a51958e0b7c597831c89572b14144823b0956025430646698a6e19a4527c51305b9293618c875f054d1436334850c9497253428f85e6949319a42814a478182291604886209487275c75e4a418ae60a9a51fc5c50b860a8251ec0fd15fe03fa51dc36f165e0db251cc05b09cd28de4f28b6f13bd28d604a836e9467014427b4a318f3615dc2f24a159586113c50a4a2b863a0c841eb82db13b5289e4dc8b69137d289648c875714430acc1be82a4942b01042f94a0990121942267c96d099d280e139820e93ff20bc3b849fd8f861ee456280950af5114628f84508dff1ee437f410b821627ee0148077054927e6563859f1c550956428887504aa0a9a085c10b0116040a4b5cacb03d2104229ecd0d1a1e06f40e282a48223180c29e410f821e044456a47a98b7a19b429987a892bb0ae415348b7819222da12ec25d116f16dc3c748a9959225ac31c47278b521e3a332c6650e4e3aac7188e3f1c562572355c6650e4e3aac45b46838cca22a22cbc7270d55138e39384e2880b1014341459191b2165a1f4c8d907d10bbe20282ef0b2235f21f8c8d907e11a4e46c8692871f10141c74307880a0c1a0b4c2ef080a05a205ac40501690e4620288d905de0e4219dc2ef080a236419d4677880a0bbc33b458f880a0bbc2c743e785de101446c83e71c75164e17784050b2527de17784050b2235da1f6c40505de0fb21f1c40505de0f8a1ecc40505de0f62076c40505de03b22bfc40505de15fc6a9468581c21a122cac6650b29099633282648807199420149f59d561b3a4f9ceab0d690ffe39383fe88031c9c742840093b33aac75849d79d563aca4eac5ad0b620a823fdc7fb1591274e16b836893a305cc0ba829e938b13e46b5454f9586153c28c86d113891c3e38087030f72192c38782a10fb2048417449cb944210c2472c80711c9272631c8b810c61194e5618653138b2da42a047118e061c4440949c188d605bc21849b39aba09346af49b1959612d425e460b9916182c64449af85de10141f185df09f526b6194832b15a926a67078ac71c5e38c44d3c5c71c2e26766fc8e00933338ac71685c71bf219f2172c7bb0e060b921fac829105a0a82070c40507ea267467d899b133203824cec38f01c1266e4a08ce6880b32b409b8cae85df0bbc291840491b323645644999860e02d22ddc5bb0b0e0ee24cbc16508c610f24c7c4210a1610da4c5c5df19d126165648575130724642a44089813602241b743bb87760e7a112c22513c5238e4a288e29303015c4bfc0350c3d25e615387750fea095c428496b96b6136a4b4c84f10a2148c50885f2898f161c26349679586283c31b84588463212c118884892c700e430f41cb83961b02112c22513b5257e1df84de91af108446b495d9c7a22de7278e5d116d255e21082a70fea214246ac8d510a1254619982a4929710fc56a49478d9a0a9a18ccd5d0eb6357a172c5870aad03b617280ed0631250e7008e168dd334343748d0e928334340db8d0e927b39941c18e66924f19044f181e70d8d230e174864b1185248668686e31a1d246e6998d3a922b2b1431f86c703ca13a2485cac50c7e196c0f286c6921305f41534497893e125a3afcd5d0ebe357a22dce6508b6399a483cac50c7e13a40f286c091d3136c0ce850691cb1fb432848e38ff621d246fc52d0c4d237668686db1a1d1c9e74387271d1123666e087fb1b85230e09786c6916f1aa438686ab1cfe1ad41ff88b68e931d2446148d7854e0f243f988d596a2213a466c63513de26d2406cac50e962032465c6371585232630982a0918f19bc56148c5851a03f2461c74f15ad230672e8e6e917f052409986c89177118c21d42d585aa0ac245bc6ef1d6622a445acebd11673b2476b48ad878a137a454c5950806) (ReplayFast.packedGroup 6 0xcce71183331c4930864618926983f092415d8a4c983b3434687853d056a2f5a60dce551aaa23446bf83db158235446b386971c3635ec71783b1178a380434d8c199c2e00ba5d4cd3d1751305e15d8560982b0ec469e8d7b1753351c52e8d511751304e6bd83b09823046c56a4aa9894e126c2484927924e2aa2521c0c3012203f2459c6ef14861a0e459868297df099c0ef8bee981f146c4254c0d9c9639647218ad882030a140804c0b832a0a8a2e9c5d3053d28f604a8a3c87231efc2368b790f110cee19d83910cfe30262e38df8980f0eac1624c058cfa19fa601c7ed14113006110821d09b52ffe28c86050cb92ff61a083a70f892fee0ef878697f303241f34bf78c722d125fac7f90a912fc63818bf0820f043c0834bd397a610da5f1ccfb17c504f609e85e897e725844a4839497e316245704bef851a0e6a5f6c7ab04ce1e3a5f1c59317c52fae20b85730a112ed62da8bb48e271fc43894bbf8aee2efa5f4c52312b22f9e3fc884897cb39941be8e668c4b07843124909921615e411289090aad2f8e27d898b059526667078ac71c06385c4cc4a21835224fa263ce651cce24f4510845a827315b42634129827204a25f0c7f717112f7e3f888070ca12f762d2853d09f52f6e5698a4097b31fc42834bd78db61b8c15342499aba09246af4625825a18925eac34106252f4e15a840697a3190c2144bcf856a0a9a0e5c1e503952d565aa82a6977b008c5de4bcd867619fa5cec5b30a2a17925b6c8c3054d0ef61de839e8ba7102c2ac44618ba61182581c46713592a461a0895e8ccb2e745b642cb973a0b2c548402f960600bc33249af973a0b2c4d746ab805e1aaa341c02f0d0519fe581867e85df0b2c5ce82ee8d372c0c34d44ef960613ba0b4c2cb02d10cee1658b9d067519de1658b9d0ced163e1658b9d0b1d164e165859293ef0b2c5ce89f687db0b2c5ce83ec87c70b2c1f140ed859603b227dcb9d09f515fe5ce82cb0afd1a165ce868481c32e740708d311a891226017848888c300bc2304bcb960638f25e4cb9d1a5d2f1e5ce8d2c978b2c0c71f4bc392b22f0629185e4977f25644314b55958e20043bb8b55081112665658499094e12525dec04b0c3d2c965658495164a0f7a5ddc5e5084a2ee62db8392976f16a408885ee976b0f141c94bb3872a2c16582839c97630f140648392914b1d2c4524baf8be20e4a1f3c3c309d50e465ce8b0305960e4433f8ba107cd2eb627c8d4697572b2c18981e108152ea66b48d330b492e9e1228ad48cf319e41d844138942104c3fc89be974b161c4194ba38ff22d6a094c1290c492e867068a691c1d00be0178f19151a3c6a017c02f158928e66ab85a08bdb28e4563424d8bd22d3c2f64249849a09241524b9f83be1a2a5cecd2303b234924e2c44f0e851c1e5628d491aaa27120ecc70703b22b125cdcacb17330d042084b978e0e1a2a5cace23112a38925abc95916ad2e36168829e892f12d424b491f925e247c26d483594863b22419c833106a0a8220ec41d09b52e264f689be8f97059c3e54b7f8cf616425bec9ad15aa117419146698b6620d43344b7593da289a5b9c80108112bf61b88afd06e5095e10f8257146d2db616585df158614f408a8a9096d3284421a4b6586a20e4a5b1c4b50b9d03a616580ef01d231d464483e287b30f641654b5f9a7a354459646f79582386a37acac912b215dc2a4439981660e6224bc341092d18e637a86f70541090e20382431359182e5648549172618e21ecc3d901da182c63a4b5b9592251426d4b578a2a213a5a9c16516a3113c21a4b4d82d605bc20d4b4b82ce058420d481f958a1f1c40f4ad187422b424aec37d122625725a4c537168f16cc3ed4b458f3617da4ebc3b11ace35ea3a9c7530c450ec64eb83b08b23275c2c843db93ae0f6a348c9d70d210c3e4eb830e8723275c1c8433b93ae0cea1f3c9d707cd2cee2d5894d127d25764ae82a49673031c02a861e806720c4019405f86e6017c1b44b3792b2147c2f2491b83c60d24048855a91a335ac2d085bf1235233e0ce88d1119e0952599c53116012cc632086d70d8d2cae5958b9b16412456562891516be242a597cac50f7229fc150864509d11bae68686eb1a1d2cb627c8d669623199c58887cc9657234c46889b4965320d429b84d09643234c46889b6902b276c5cd89dc8dff1bb43dc86ff16ce205258fce231c4a03ac4a848bb91762c642724a4194822b2258bc2bb054d2906520841895a72b2447f8ad29627113c0b284329623113c5614b0d9c46142c7124b0b959e2d343bc4b09812a0f0c1b449d79b121eac6c340b593ae02d45838d02816b02d468d4b079a1a343c58f8cfa960738e41a28e36960316c43ed4aff8c6e1fe457dc9b5173626da3f2ca750e9a1d2c3ab87e5054d2be613380c902ca17fa57ac145054d2bce1eb843095df2b0c021827303152bae1eb846313c52b9e1cf83ab07462b52572c7b90cea1e12571c167157906d6563805b078a12320d8c1b503622b52570c56d077100a61e1802895bf33a42cd8ac31a2e34644a08cfb07ed2b7654482c695b72a3425889da95b339ac73685a71caa1bca2e8cac30d9a18cc2e84ad38fee22a2568c3a515a92b3e2b986030bd527d66ae82491abd1a2e565849f09251a1e34586871aba357c6aa8d491652351a0cbc5e7032e)) (q (ReplayFast.packedGroup 6 0x25de54e897715b9329624e8ca493ff1dcc4ff82a0999b333466fc3410eb133762f88a9a999b2b0c6668c5507ae2b1465b83410ea220ac2da89450ff232f416d8cbb055615b43818ae10e0a18ec04b8ccb07860dc40f08cd9056217c414f895d02ce2ef2666cccd158e118c1eb8ac3067132ee3ec8cba97bb28442278449137e26dc0ee825486732b143258ac70f7225143fc8339158a1ee44a287f9180628cc3ec8c7d158a192c545881510061b1c4618927054e1dcc48a81e51992076432a843317ba2d2c65c84da86730d041df8559197a0c4c16d84c119b20ce43fc82e70ae615b466d83410552332421981610ba617c40f18a4486731c1431d8ccb03b2078c0f085570ba6025c0b3837108662574508844f009a214419c832099b71d5c3b989e299b31ee428d88c30f9a2c4466bca11109131f62b98c7c999b2b1c1eb8463197e0d042da8ac500662b0c49c882f106225143fc8cd707ae2b1441788310c9615b43b987d91999335e382863b19a6128456287b90fc61fe46658433197a12540ef8a11089e08842608c4f05c20a9c1c685790fb220440e58c3707d60e2a65fc831197d233e6648773119d335632588c30d8e1b5c1534c7f990627da622cd47158a34cc67d8ce918c20f641fb8c44805f3adc72a8e5d0d522a5463f802f15620c644fa84c71cdd333e5088850919f2844227841313de233a664ca11089e1572601c99118052f7620b88eb11de3322017ceb71d8a383c0178c7f1c2e2ac47018e6f16fe24f45f28bdc95b72b142608ccf15b5334e56281ad0326158c5974c458cca16946224cd19c1e2b1c7018b5d1c2e37e42e38c42999f0b6c2ab809706e1333656280330f720c4c46184c112110b8628d82e10bd532fe5198773105e2b1451980330f72192c54587d9197d28d625a8a34999712842494c33958a12d40f58c32998f1f6466382a09993190440a4cc78a6e33163dc82e899871fc45044cc18dda22943944cbf9186242265ec3130eb21304562864b102932ee189875909822b143dc82e90c96230c29b877314fe242265cc4a107bd0f86325822487ab0f841ea4cb78c96327a65ac6ed0f721e3a659c803102932c62588bab081932be0f389b494bb297460946d78dae1b6456b4c4596fe0c644d98c45191632242b0811705760922656c79b0e4d32ae07683f69953386c653ce2f179130a61a08ca2965b2cb46148d6709f60aec6254ca58936043a651c4b109152fbe0ad8bee994337e45ae4c9b8972326a64fca8b1016205264ecd331a76168c5964c9b8e8a28fa64cce5f1cdd2ade5498ab6992f02540814c959a1a07046874b5d8b32310c639859f1c1e19f25adcd330b23163c5bf8bad0b21090e4a28b5b16ba18ea120c243048226b25f8c5ad17e12e9e6ae8d5f049e2e9a622cce915862dfc2c8875f178b311468646919a1a2f5c68744eb877e13aa1f8c69107e10c3e18783f08d271a443494489861e1a4a1f0c48907c11a6e5e2869a99272f147274bc9978a39321c7c38f179102d605a8bc887b736041ed4bc79a322f1a260ca8d09822b125becb7d158d31662da834118b132462da8c58976b16dc5da4aa995522b2a5efc99117bd1c4e4518712991f2d8c5624b4990622d22209ca110825125e0eb8496966719cc5994bbf889e28443fc848e96532ca45634aab81ae2aaa2ddc8af0b752ea65df8ac8923702b448d47a9905a1ea23bec701132619243be438b80ba0e2a1c6c2db07190ec61d88ba8981b30345644101821e040456a4a33958a1c0c2c487b9090d04360868a32991b1ebc5984c878a5221ea642c4a10b9527de27687570ae609322c8c9f70b21320e3d2879709c131763dc86ed0f210e661a0839896bf359c33c43b198ba2d7a177c2ef0761320624f83de98ff3b1475b8501116531f6481863a98f713ec2d14c798b4a307427d4c778a621afa574c8ed11e2205230ac18915d2185256fcadf178d31ce7168bca98e316a43dd878a98df1ee452f4c5d98ba359a636c42114c931ae1f186ab9916045c644402f93522f145638e550d5600bc5e58b95066631244cc46ab9caa1aaa61cc3cd187131a604a8a3d00ba2b1c1b4810b05b60ae4210840898cf3224608c1191821203640c880d054d31962cf8c1a98c7051409586c098bf0ae458f4c5d8b7e352233dc67b0b21316e56581e909150e661e1839887e70fcc7644c598b6e0f0c1c9426384c6097a624c591183a19ee616867a8ccb31846748c4909f60aec3324a6981c6179209ec13d0bc910b6253842c93f32f2c53489f898af385c6214b2d97522cb260ccac71c1a167c60c4b9f973e2b2a62acacb09622f52629c5f107cd31466bf83da8f171bb43cd878a92bb0e0c4ae4c4f8f7229fc52f49d389620a7c20589d2989b345c5e34c4b92422932624cc6119d22b0c27d82cb11ba158261cc3491871311e045838306d531162b28d0e8b7715bc2dd4c439c562f2a620c29306f5158e2be8562987f0fdc27d4c3d83c2078c14f4c3b80a6018451d4b218eb22b12020c04300822122392c7f9128a218c53a872516422d6a2ddc6f10b7530e60488368986f1c0c09c4c35958a074c619c13f0b9d30c632189ef0c6a1d2c3114c2f89f634f2616c4fb0b4930ae48583c898532ea46b384fb136614f2613ce651cce24f44ae4c259c06385a4aec91912b9308e7158bcb1c91) (ReplayFast.packedGroup 6 0x32a65608ca898cb026c56d80888437386c10d463581a218d4660421b9caa086a3aec75d158906963d6865a805f2b2c017820d06a206940178acb041a0ac656288ab115e31920d2cac308ca2c6c1eb8cbd05b60ac462981a50c4931962358ac7163606646754c19932619244f14bdf92b2342a5c8cac710562b143768cce96b72e4437a4a699c5e1a6a43ccc7507c519de5ad86770b7e2dfa10dcac71bf2167c7008e2f0d363062108cb9314d20b3a034ce0d158e351c5628df918c900be0348ac519fe288c3dc821b05d221e40178acb06a21c040bb81d90c962b0c5ef8ac70422037409083c517662d94061896111ea122c2198a8d19ae1f2a108cac510f233fc0178acb06a2288c53f821099af0b5440a4bdf9446331c1084069958a33fc51187b904360ba402e8ac3005e21e456583510e0205dc0ec88ab17260b3c6638ce101ba0484563846708ba23d456383cd15522b2c1ef8cbd0ab2127416d8321086605843e5873b0be20244521809d020a01a456a48f59422113c5f3421b958a00bc43c8acb06a205dc0ec8cff1446192c3ec821b151a122a017ccd71a3a33fc5628a2310f21ee447a83c315960d442808e770c9633a41838cfb1a06351c05a80e1158634841c984df0b6e2c4c6308d730f1e1e6c1ec8e431a660fdc69f8bc719fa35543438c1311a231441f88acd005e347c56282e90a6e1dcc5ef8d12805f3c1c76e8d47158a2b1c70785c71a2e386c34b8e2f005d348643c8ac50f722b2c1a8864b1a3e21e467f8a231a3a1fe456287b915960d4446182e90c9634842bc8d130aae242c40a877302fa048454f8b5691eb2b143258a8b090e23d440a4d21958a2f7a68ec87919fe2b2c1a88ac50f72192c68e8d1f82ae155c5ef4d1d95960d4451187d90423084465e4cd799ae2b143dc8879115e22ac3ec8d1515862c4a50acac304e6285266bc87919fe346c5628a230f7222bc45587d905d2192c4618b9311622b0c0b287f91a3a1dcc219812101ba335a68ec90917bd346e56287b9115e22ac68cc7d91a29345e565886b0d1615640f187ca9a2b24dc49a87849663116c598859c9a272b1432588c3044b155c112865a9a2320ac42d88509a172e741674d09958e38342cf8c04813f027c1b7422582fa0892683c75f1a0b26cc5e24d0196ce1e3267fc87915960d44258831299fb34cc6a38ac5178e225c5964cf9958e383c2e38c568dc3105c370833099ef27545a24879841a2b2a112c9e3044a21e41534c0798ea3112252c4a5180d33d63228a3e99771e6c2da8cb487770e8c1dd4c1b8a36318c2f148898fb2230a106c20d19bd0ab61a08cba841b0834232846b158e2b0c0af82ad07ae2b144ac8743177e145460d8c9f0c9a189464f864917e222246294c1b99e611ac56384651c1a0f5c1a08ac312b21d0c5df851b138a37e4674894118c20f642cd8c4d1cee2ea46998d3b17de35cc561894119d2166c6268ac51a8e0c1c05a8d411aaa23443a184491d6e167c07086870d263b742808ec51e0e32f460d8801149933ce1a08cf18786137a633cc671915223e563897b111d33be0b28d72841b083466f4b018a6e2c0266cc7cb086532ee1e18a3497bf2a34189458d91d2095426d420d841a0f5c1568c55158a33bc1a089590ff232f41898a8d0b1a2f7c65d870319e1163656287b906820c4c54683d7197a192c4ac87f9158e336447484db0a0e3004153875715d215b457589910ee60e343ec8ce110221b1c29fc53f03ca163432a420d87ae0ab462a8ac519de0d044ac87f9197a0c4c1068a8d0e1e33c6562864b0f72196c2ab817d0a0e30042b687d912162db2677c341199632f40f082db0562314a667c9750f76206455bcac708421ddc2968422855b0ab466f48579cd60ffa156cac51586251442b82ad08d62b1c232815f07ae0d0448d8cf1128a20ac1898a8d0b6a1d440af87f903b207842198ccf156e332416d8cee99e3332c3bd85db177e10ca42bc85719bd233e60683fe90af2b14156846515860f5c235815f0b6a2b1c3a8882b128a1fe41a08313098233c446781d90866333c664885719dd33c6156846b158a16d4563882b128a24fc56183d7055a11ac0af8465152e2a741a08313098216d4563882b128a1fe446781d903c607842198ccf19922efc44088850a4631fc59c829f05620b6c40a89e50c861dcc2b1842099df205432186490842158c15048cf88d62b0c563882b0ff2332c2498ba30ef615b44678ac302be10ca676c3190ac1333e0af8433138a333a675c7b90c9616d44a28ac30fb22d243b982a114fe184c5f681370312062c2918bbe99cb02cc54d4c778f7e31da156c2ad19bd338e5668e1a999b39b41ff4c5f98be2c3219cc1ed0a090ab662a8ac5158633343dc864b128a1fe41eb82ad02ce2c640b08b4b0f9a0c4c46186c7151a205416d82b1101e0a7c0f1855b1972025c4748c0106710ab65618ccd18aa0ab219cc65503ca0a9a156c3d7055a2b143dc864b128a1fe40598339196e1d441a083c3123632ec1898cbd0e062a3416d8557012e05341b887050c76332c0f0843317fa0ac414f8a1110ea2ef44ae433987ae0ce4156cac50f72192c418882f105600cc563834106261564546855706821f1456e82ad03c20f7c150814d190900be2778bc9005d33863dc86730a620ba2464c7d911912b7655e891b053d)))) (q (q (ReplayFast.packedGroup 6 0x36962b8824c9b470f5c21c4da1877e0e726cfc3d71ae9367615083f51601231e6ba88c708612f3e5c1884a95071efc3e187b906f62b1215bc2b70ab1152e3dc8a8282fb196c0be855689bb13a46b6865483cf079c42384dd0a95092e28b824a92cf2b0c28f896694031ba45e785ac8e9f29d43a7891114020b0a6a7c9bf144e28446a78ac29b372b0c0af8a149b3322f45044d97910a108a46fcac7110a237a6cac94517cd0c7e035831f1585364e26084b11029364656187b10a49363e13389f29b1b1ee427844d792b229c450587a509ad362e0358ac2969f2d3c4284d23894e348a5f1c3d917c526be4d782cb158536260d681930ca91f6e41687da9b0f13e43af8ac49b0b147c3cf85ee9b070fd40188b1d92be2b1a267c4cf158d0e3e1c78d0d016a0c1c6748ce7163a343a684c3a71a110cc61988ac886670ccc5644d2d9a5a2b0a392c72515910fb646a896887630fb41d84a0381a2280a075c0eb158d05ae0b58ac299033204565463581b618d2658ccb115951d56415839285030a043aa4679932219e2504c9911411292e5258ac6846308c45634b018ce62c026c0cc7d159130a66148aca9aff2e8c5644d7d868e156239fc73f1591229e4538bf09af7007400c85ac8487090c5644d79812a00a26bbc757054e200c51b4d7588622c6421d4d7183b232e22a9c4c10aa535be3cf8d528c4718cc3114d6d83b213042454d658c660c1261fca6d14e22b5a5f1cbe3187d35866b08d6382be20826b0c82b158d0bce1798322907f2104210883f032d06d60da8ac687d70fac40841b588d606d25a7cb4f109908fe20a823f021d2de63c48b790f09356e3cd85e70bd2146c2b887569ab32b0c3cf86670a9d354e56186670ba125de3dd8a1b12ed316e565834118b51d2656287490dda1d726a7c15f0869353600b8011081612d41b44ced942210ca636cac7105631b261fccfb1586339c2ef8c3e94131fbc50446778cee33b45bf4d4b85b6202c1b642d3958e118c169848c9a8b287c40a441d92363492198c3310839234669d87071aae23422bfca1f196d12962bb89490bd10ec61ec84051a06313469e857f076212926a1c7d918dd34d60af886a8d43147c50786a09a1705e40c989c89a13256c2c64c9d82be117c5fdc44308692eb622f843484373834566821a956b221455a4b3782f61d72501c0d30a362eda30ac615158504d603e81348eab1d5438b49979bf234223cecac9115e1e7233cc8070ee116b629e85df1585163e1b783d309a112961ec84051a0631341fb84fb193a34cc177c58f05de2eb433c4445889e265a1a9c1d903be1f8213cc51d0ca5092e5078be684630f341a942198ada2cda0e1c44504f2129209ac135140501ae0358aca82d7256428f81c30fda05aa0e1c5ad0f3e1ec44ea81c30a4905ae10c884880d720840b5816f081601ac118849f03b20f7a118c23108d6092c3cf85b51a16208c3c3424b8462092c3cf8341078a34d41c9406b80d62b2a5bac7f716e9292e1938a4a80d701ac6a28bfb139b2b1425a8c35139933fe0eb8d4697f70d843cf823108d6342c4118a76938313bc34e43618b6e16d4275406b9382350c6a2879f046201ac2358d0b17f60d042ac846b06820f3402d849315520c4c24e84ad06c226b41428a4319fd35161a08b21046216a42358d0b0f3e1eec41187889a8711ac5da8b4d08612fee0ec8bfa998718b44c989b6865b0e9c20d8ce484830c9c196824093832b2c1e68cc312b2283c3fc851f091e211c2f6889f0f3e01ac1a08bbb0ae6142c3ab8633136a270465c4d2595c60a7a661cacb1a952f8602d8d2a848f18b40184241848e09024e0c1e303c227042e94a4b859a0c8a199cd1f0b1903ae6218cd1066603ac1248b7e8e7f22845368901174515064a386ca872b264466142319596350c491893916ce11ac6858d3908762704218815f02d62d346a5879f04621da45f0854119fe0aac1df873f158a0e54235879f16161eec6928ccb098a29243b9439580b6337452183a10f860a1414c8d25072a112a2a0c46b08623512118cb370a3e292c2b984cb0a8208c457a4d4b88d610c46a2891b19fd35165a6806b0ab1350e035834109d6030c2ac8cfe9533256454c4d39942210ea5f0c46b1a5a057c2184aff94ea2bfa262c757137a2f842624aff941e2bfa69bc9590a3e123a035c06b159534d65da80c90f0d0c564188314987730ec1524d0182da34043b74a558b862952698c57708a1092e3378820848f092c12382a480d70d040354d2f9dba100a696c5190cba051432943258f9213b4181c573150101ae3ac8ac50efa34b4192806b08d610c421d816b06061cea696c3cd08d6347402d87fb12b2147c247848d00d634b469382ab19fd34b623583c5036a0e4c03580c319fd196632a865916f62b12192c3cd00b611ac19282f3087534ae24683251056221c4284d2983c6156a693c0311089349668581fb83b2077c3c741cd839a07ec32a4d23895a2b52690c9b11589347e5c988af059e00c418a4b5182be2d421b0c36306c20c9218fc44f063d3476509843a9a2f0f3451e4d0b8cde10c267fc46b1382333c2184ceb865a29424e6c05b096a310404a89cd0be1335e1e28bae999f05ac14f4cc1877e0e7a582c0b3052602541e1810a885b359c1ed4395893610b2186c395061a2c121cac30d0729) (q (ReplayFast.packedGroup 6 0x14e44ba87de869733ec2ef8dbe8633234462842d797d2187a131c27f04c5079e05d851b03ce211c09986c083e72f8c2d24159802e004420640ef9a7235d44658afa813f097439e408b9586144c329407f958e202c50f8b2880df1a5434b8ba11c3500766e380ef18ea03b456f809f19d23054561806f02be00740378ac302be0b4c045401d9a66077c0eb8d3b1ae6351c6a88c131ace357418c875f03ea07cc0ac8ce9003a1aac03f8db282b3356c0698561135e31846cd815f1ac22084563894d0842146c1f68bce81172b0c0778c7501da2b7c04f806f02be2084563808b1ac233b40eb89568237130411240e99ad633fc6aa408b94ce2ea2037c09f01de31d40768adf182a01bc6748ac319f6371c1fb84fb0cca34346878d7b11ba248408d87b91ab61b9436f864b03c207645718c3d1b3e056454b8a9d01d20f346be840b05a21fec564857714ea182c4ae85d906e2022c2b241598f72077c6e7411b958e03bc63a80ed15be305404f8cfb1b8e33a41fb84fb124235ec6ad8a1f09722b243ce8745198d03a65458cb302b1027e0778c7501da2b7c60a8ce9013e33ec1fb866519e5027e04f8c6119e5027e561815f01de31d40768adf086611346ba845f08d209645638ce9182a250427d806f0596322c6448c670232046c6e3857f07860d041f38d2301d2027c24a42599586358a0d9c71b062613042bc407f958609cc124803d00fd03be0f08dc703ae03bc0d98dc70f8e16a43cd81fa81df077c6b98c1301de2b0c6cf87c703b2192c1a5825903b20b5c561434b8cb60d2a077c41d03b209643e38d33103e351c3258ce915860d041e1845709be367c1f38bb31aea318407783d915be166c69d8cfd1aa20fdc6b38cfb1aba357c127874308d20914287899318c9115e32585a91586367c62982af054214c463b815f0fb6208456342d78f8e192c1a083130982155c0be85fb05d21b2c0af882103ca31b212ccce9158619d416b8c6107b2166c67e83f719f62084563841d0fb20abc403825912ea314a20ec64b05ca0d2e2608bd485af076432582d7083a2b8c15787d905ca13045d542d78b521f1c3258ac70a720d3412c88070fb2161c172860109821754189834b0e6d06ce3cd81d903ae371c3e3864b158619d416b843310d6284422b81df0366161c2b584e914061c7438f84c9114906ce33987d90ee60abc3f7841d0366314a16bc79b0b522b1c16b89750bf20d34126856b18a60abc3ec44c98fea2bea16bcac70a7216a43e38259100e20043ec858709a629f212ec3cd012a0b446a64259958e14e4264406f80de35d4561419f87b20fda037c06f05ae31d40768adf182a067c6748cfb07ee19d427d8d7b1242356c3cd82591b8e32ec0ec87b904ba0f9a16bc3d70ae201bc6748307158607640b2815f163235cc67d87cd18261efc6818cad0b521c9c0eb8ac519fa0fdc1ec8c610bae33cc56385390a8625d416b8ac70a721f1c3ef87b68ae32b0c45d42d7974a1802037cdc7158601bc45d8ac680df01bc0768c750f8e01bc1ec8c61016603b463a8dcd03b212cc29c82d7069b02cc1e742d78b521f7c1e1834d0a72162c30082d70ffe139422a42d783b20b5c088434d89620d043aa84e508aa189c16d84211ba20da404b890685af075c48340f38f3615dc53a863480df33a45618adf182a375467d83f709f635ec4908d5b1b8e03cc63a866500de077c55e8ac70f72237468781d9050232ec67682d30d4620ac4a68dcb0e9a15c40eb84e90afa064c3ec850911562b22140c0af07cd01be56f8c3d182a33a46ea8cfb07ee13ec4908d7b1ab6248446e828100dd0b4e227843285032b2453a87f9082e1bd2079cadf182a33a46ea8cfb07ee13ec6e680f315be30546748dd519f60fdc27d89211af6356c6e38dcd09ca2b1c4ba85390b821ee46868d0f0dbe23740ef82d3153a2a5c4158c6d14ca16040df84750c0229bc0d5828115910b4e3dc8dce80df0d3425882d70e820f0c02f806f0b5903ce4908d7b1ab607846eb80150022274c1a68bb312c20f9c2db80b301e603c4169879b0a7225ec40d84e50e2e1a424e9c9d307cd375e0f08c528e2f1ffc22a42818ff2182a012c88311020a0401287169bab2b0c3f34dd389820c4a4abcac5129a374c3dc8d4703b2077c6b98c131ace354469d8d3319761abc18984c10cb605f43a5855112ad374e18c875f1b9537461a08b089b9f16d43c54dcd9586367a6e5c42112af303c4ab4dc995920b3c5d441b7836e1b2a6e3c1d71589371655a88850a362f3a6e1c2db100e30e45634dc1996a2b126adcd3303be075c69d8d73158a351c6a88c13183e359a0d9c94d0b6a2d145b58a97153a13b46ad407f958635744d981f5036501be037807f06e536fe6818c4c9b7b31440ef8d72982b077c0eb8d73182936ee1eb88c69b730f5c5a94db78f7e13c25cccacb0e7a2e626dacac91142136a6d9cc61135d274e07780f313a536c66aa8d6a9b5f1aac60f4dad958e38342cf8c569b5729fc0be45418cce1502500c6eb140117be2bb85ee89af2a5c26b4da9915e30da6d2c11113b9365e2358b509947328c5654139915e04e25b6cd93091514b62968d9693bb1e6c6d2474787ae11ac4ee88030fb22db20acc2a7114a16143a3413f8cc604fc0ac4da799c21dca6b7cd6f1585366615080311b312dae4df8b6b1375) (ReplayFast.packedGroup 6 0x57c762855115963c1c73b8edd10d6327475b85011ac635d43a18ac71c1a11a4226859f0d3201a40748b9a80d32b1c28085bf1ae637e4630881b11ca33a4416894b0d0e122456189411d8a154456583411e0e39dc3cd80690d4a0c4c61788290982129c63383e3196a192c3ec82e518e902865628c3318e6025414984b5014222cc6288eb714ce140476e821b003a21e6306820309211a962808ac70b7e35cc6fc8c6110362394674882d12961a1c2448ac31282044c76285511e0e39dc3cd8069185e287c3dc8cb50d4a27746188a4f0842175469a851b0aaa17e443c40a187862b2c1a08bb9159612d41e182930e6e0254561815f068212642248495159202842bb8bc31766061c04481b091670d0412e8cd68aa315446988ac88aa316d43cd88b3094b2b244a484a50aee04f42a84a4f96e62b1a459cac30892057c21c8199159225242b88523030d1bae15087b1149d1b9e32186e68aa32b242bb894d0aa21c4c0d587568aa32b245d485770aa22f7a374c6e90dd622ca6d2c5a901ae36926bece551af937ae1d2839c9b0b38045d04d7d8e1a2e8472e4d4b9caa1a9c72e8e431bbd2e8655e8ba116091b5e1ac85430dad34d664586171911096e4ac825b027903a600e80e904352dce2108b73054d28ae6458c890d56185c61346d78dae28aa45bce0d158e338c45b458f958e352c2c746979c06385c34b4bcd8b3e2f3211ecd5f047a357258bc021003e35f200dc0bb01a22c3200cc019003635f245bc59f194d22ce58b85ac81d3252c0748dbc8eef04cc09188468ec32ac478388b28a2f1d1456286a30a6616ec3ab82a10ee6145a269c9451b69096e2ec87ed13a9044e5658c5915961ddc29c86b107860d043bb8749158a1bb435d879b116e1e3c3aa8ac902262bfc5618749158a03cc1e1877712b217bc02e80c9118a271412d411387860d043bb8749158a1bb456489590bde15dc35d876910463614089817b0ec1044e56286ed12b215dc4218d850166044c3aa810309a6235a411cac31a69134e04b84d28eef2b1c3a48ac50dda1aec3b788208e932b2c66f45519326145a12dc097158a1aec376875d0aa21d3445287f510020cf45a786b9143e2814505855715121d24411825b0eed277656286ed13b92cde0be82a693bb1d3459b89dc8c6b18d47244da581b236926f4c0c909d5049e09681269bcf317c6024de599c6269a6efce011bbd378e6178c7a9bc30ae46be4ddf950a35a26eec1ab04a9132e26584fc9bb70d0456545ef8256048c2f74bab941e2eaa2afc0c91ae502ae05580b70abd0286050839c9bb333ec3db85931a992ca638388d10dfe34ca4d3cca7134e2ca251ec5df185e177c6b98a3d0dfe29746a48d511baf13e44eb4a3d9a6633f22e8c3c3147909e65618a0f0ba2251c13c82a6872317041c84dd582c221aa6e7c7c30f7218326e6c77f1a6623422f7c79b0bdd32ce02e8cb29b9326444dc44fd8d9613f26e1ce030b3136ce6768afa9b370d442454d91919630b408a8bc49afb2c7c5354d6b94d22e84580434b905a0d2c67447b799f61eda6b4cca716522e865d08e169aab0594133825e98b72b2c25a8c5a9a9b30bc4c588a29a7f2b2c0eb868a9a7b2b24167850890cf219c42f8850960f05e40cd865882a305440a68bd4905b20b46268bc7160e067a680cc2d16bd33fe5bf85ad185933f663d8cf993ae280c5f1c4f917c533663f08ac29967016c35f44f18f3e13c2370c9010dae1b8263bc67318ed157e4ea879f0abd32b606e8d9498e7252c38349678f4e259a632c19f18592fd60cd81ad0c152fa63fc894510a12f8e6a38c2c97ab2b143dc85568ea7113c66c46e793de1b9c3a94bab8a3e25344254101874604025d2cd5108592e6625c8dc8881b10346268bc7160e32aa3dbc7b71a062f1c1a58ce919552d6e5648b3b8ff229d45ad8ba8861f1a14187474788c61d1a16bc96305ad05a63db8168965338c45e44b059c62324a580ce310d352af67178c92956b2b340374a85959a3872533cac100dd29965608e1c941335a41ed4a039ad2304a1c7c38f1a7d27e61c78d4093a70e3c0704957816a34fa4a5c0b51a81239605a80e0919726bc2d248a3935e34f2416c3d90b35206e1ec8404881b03b42cd429b94222ae2145cafd081905c60b88d0084f70a2c13d829b08ea20ac46a43b18e061c0466342ef87620bba389c71315910fb62d583ec903320246e14679905219e21cac8a307291f6e4168b00863320bc45c8a08861f1a1c18c830e8bfb17f459d47b781da10123bfcac51a8e16fc6d8475b8cce19d44358ac2826b00540068c3d026918565778bbf0c291d06142829912951cde23483088e3f287c663471d86822c1238bc74308761f341eb88c28e2729d45fa454181a602ec3dc864b0a811bd63c68b670f1d084e4c8871304262392365c51f032d1a8e56286ed0f76206234bccf913f2310a24acacb0682125234ac64b1a89194e00b800f173118d66218c73174219f22fdc1d903ae30f456282af1a8517664ac8ab48bab2b1c2108423143e14bc3bb41a5958a00940d284748b0316d454245718b6a28c228bc62f0efd02a656180b70152283c28b8d90847b1d6c11e8ac48a8739944878e668993383c563806f0d3230245604457959208343fd8506883b20c459943ed8f8e0fb2206c3710cbe025c260855687db))) (q (q (ReplayFast.packedGroup 6 0x36124bccd3318c20d2c69d8d471aa22b14501897913a5317670081f2843316bc10c41f39c1e385c0f94c0b9816317a618c26b1359302e06b85608ebf33ec3af49a7994e269c58b80190492275a4e9ccfb13a52eb667d8c61158633a40cf8bac83e734cc6308c4301d62e540f98561022a3782263c4c715912fae699893d17ca131c67f4be39a660d2c69d8cfb158633a40cf87a8979b03ac5b98c42933b29a46b585c7133921e66998b1700322e541248c1d1a0119de6998c61033e30b433b475f980a2c5c00c8b95183a092419d8c8b191204543088c5e83f334cc63a8ac31a8e33ec6308ce9033e2eb41a58d3b1aa22b145af81f90ebe34d443c44c7847a27d42634b3797d60a9a3cccec50f310bbe56382ef14aa31542bf49cf9c860402177cc5505dd07e66998ce9158633ec630819f11660d2c69d8d5116be26cc0fc47499bf23834563859f0dce1402177cac714aa2b241778b370e922b2c1a08a1f0e8a0ec44ac882b1b8a192c3dc87f90fb60c4c4e78cbd098219c43ec8801044a05f432d82cf0ada0a9c0e5885917d2267c28342ef958e2cdc2cf8c61103634cc4ab834b11a216546fc86931c1a1a6456488e5158633ec674819f14aa34ec3a48d471aa2224c37b8a6915960d0473b864b0a02287c7628edd0f720c4c4e78cbd098219d43388801100e21ac38f83b11d6e0b940be86e718ea1a441778bcc97bf21ac75b86e685df04541774bcd9a6633ec63082ef1a6a07e25d6cc2d131622ca4bccd3318c20d2c69d8d471aa233ec4bc4b919a6631841a58d3b1aa2206c4ab88d1085a28244bb81f296e72c5c5ca8c78966f2c4462a8acb06821d245638a55139d284e3a98ac2939f1ee43ee8537143e230c3258cbd1426200440389cf14fe2abe4858b3694271ee43ee8537143e284c65e4a59859e158a52acacb14572b1466f4a138626201c2608a7f1a2527662168be31411274e5618ce70bbe31924cdc08b054125e63d4859313ae25de69a8dae8f7b0a240648d788b2331d463088c10d4a396472485910d2d0ef656883bd155d164651585908cef19dc06987bc91cb1fe45078d368b03199c2c048b398c222446164893885a26cc44941f99a6631841a58d3b1aa222cc06b80d91b0e07e2459cd33069634ec6a88cfb033e2f146c888b283f315840fc48b385de36bc5af4893885a28243af8bc51859224646e88cb1b2203642b048799a6633ec5af8d0505dd208e7068bcd158d205e2b088ca901b192c50f85390f8e11ea3f2c6ab04911ef66998b7f1b5e16423d4cd471aa22b144eb8d0719f90d2e40d834a888311045d647678ece20b23ccc8350e3b140438e46e799c638046a58e17152a310c3778d7d0dcd1e4e2cf8a6887e712644ec83f28e3b1bbc38e43f387e61baa3b3c99b1b7d1d8623083d48e9f396400d8c22824f10344cd81268e831a744608a950ec11c7624c86eb9dae1bac1ea46e789322ac437383d48dd7100c23046e794b21182370ce5f1ce11a9e72e86a68d4b3974738466b91ca1a222cac8e50d0d15464e9868689333c1c2ca42659e0e0992230cf0708c1125e51d858e887f23f4370428f8a5a2b1a13dc28f04f50e6631986e68427379445b416993aa1baa093c1691899044e6fc855081532b2c109825900d202a410981131526057c059880b024e272c20d83c309be1d544b68d6309a109666b18ac684272b2c56480a91586125c57f40a9959202a4035825881532b2c5638ac500d202a42bf87e6815301a45638ac9158a2b0c3cc86370efa084c054843f0542103c2b788170731049e0f58126887f1d1452a82a084532b146a385bf1749063e3ec8c5c80d301a40c7810683f3232c5af41f799da21da034c06915962b0c0648069038705b41468d8e831f01a45cf4171900221fc19e41019bf22b1c706859f195101a60808acb17fa01a2080c229020e040469f410795fe2b22080cac900d208a40808acb00d62b1c67987a9158a1eec37687990dea25142dd882b0cd60a846ed87ed11aa221443f8dd3101904065648acb00d233cc1148799158a1bb457f806915960d0424c83c30166070c3458313020207dc0fc84ad02e21d0c3e1843f020e2b9c087818f05450406565834109320f0c05981c30d160c4c0fb81f9095a10c43a187c508be0e8c0808ae7021e1d0460545519c0236b228bc7bd058d08a65648069045208fe5fe8aca845301a45658cf30e92208c1148ac302be2b1435187bb0b760964563882b12ee154454b823f0a2e368a2a8cc711589145e5628ac712ee20ac4ba87bb0dda1fe453a8b9111be2aac28b8766847f1bb44a287f914ea284447a8be9119a21dc4bc82a70ee6224c44880e30dea1e4c56b8a7b0e9d08a65618acb00d20d0405983c301d201a410dcacb07860d0426f85b50dda2ea449a8b4481d32b1425a8c9705260254074871d00ee04ec3e28c9d04520eac11f40e989761cda034cc5515960d0403481d90dda323c5628b15012a12d443c406995960d04590855115960d040348c590f362b242bb8bb312c204f405080e90ed201a2074c63714ea1ca43a18a130fc902864e28ac280d315441e18acb06822ee40348843159101a66fc8ec50aa22b2c1a08f071cee318440d88e50f3635cc674882d12961a1c24480a10aa20f0c5658341177216fc6b98df918c2206c4728ce9105a252c34384891586) (ReplayFast.packedGroup 6 0x1dfc34986990f7a04fc5d48351031e2d6c65180691d8a1e0c2d48d7318ea314408a87488f7b04f44ee82a710022db23c5cac5027e1e6c0c78ac9175215dc4ac8a750ff20d4449a85491bd22ed465a864b0bc204f433a81ab054e10c411083d716d911660c7813f15922ea442188e5126632a4563418f831e2d6c09f425b82ca1e2a114ceb716ad063e3458ac9027e063c56384b90fb608a441588290c722fe467b4229827e01a467d8c61031e2b1c4728ce9033e0d046518edd1d8a116440d834b129616542cf8e0d1bf2259c09f879b158e15dc0348ca30972096c67d8c6111ca33a40cf8959143e3b1422c8eb710360d2c4a585950b3e38346fc87e708b623dc63a811514721a4c34c89590aee140456387db1caa390c5cc87131cee13bc3a0810104521ef44ae82ac92cf35cc244869912ce1e6c56385770972096c53a87f912b2287c3ed85a911ee2fdc4c88aaa92cf31d408a8a3918a21d2675b8ac70fb6390c5cc84ef1cee1d2452e8b9a91ef1e6c56385a91b4a2d5441f8dca8fcf03cc4b58ac4831f063c5cd478b8cea297a08acc61069637646178c8b191204543088bc4831f2b143c58ac9027e1f9c5d4879d11561e6c0c747e792b215dc49b88628f1704fc5628341077e2ec45dc87b90f1511664b38ac2827f04fc22c86e791760bbc3f343ed839e32ba09fcc9717a22b1c6308ac911ca116417788f70dce2f445638ac90e8a04fc1a08d0713262e6c24584c107d9341e5e88ac9051e04fa373ce770d163adc563859f1c1a37e440d8d33179a255c674882d11a21a4c34c8d3b1dba14047628bef1ae6314437b8a69139e1b9c6a88d47173533be3b9828e87db192c1728d9c851f2b1c4ba882b051e1d1420e864b0a72287c1f68a7f149e04e446486291b392f4622c8bd11ac533263fc8a6d13d6353a5e8cc9706822b2409f84590c961efc4ac87f91aea367c5cd8ccb0916338426082e50ee62f446c74c97958a2e6a5e8c5731b1215225abc8c110ae325a408c9ef17a109be6998ad5174e325433d413f88b209bc4088d63158e057c56489590e862efc2918b39027d20464088e551c862d5c6a3845904de2fbc6b98ac9158e239467488170226392472c815f10d63adc630881b1a662f346fc8489085a314453384ef02021a9c7008e0d0dee35f41f48341193a31d476e87431aea11342348aa90f32319c42b88cf07c62fac4cb4b5788b209bc6b1481188b209bc5628d630a7f15fc563426f9736390c6fc8c61103634cc5e68957069623443498ac518ea351c5c88a6709de23dc3458eb705de0d045da8aa91caa33ec5648edd0a023b1422c8493199635d46cf848b197a1274233845d0982319c2c98d91158a192c3dc8e5505de2b244ac87f91c8631d46c38d8f1326264429f84d7158a1ee46a387f91dba24d44928931115e0b3c16387d916ae321c664855d04de087c5268b31086633bc683453f8a0e30042b687730fb236740188c870d8e0e34153853f1021364673b8de91ae625e47008d4b1bbe2a1454a87410f322fac5588ca11af9363e32589590ff22bac6108a530cea33b40f34d87960e362430548f7973623da683cdf918c2206c6998bcd12ae0d2c468869318a2299c277869d1a7635444eb8e011bbe23041f48799175b215c72c8e4916ba31745bf88e5175923de22c8ac50c962b244ac87f90682122c65c8d9f15d2364c47b84da98e737e45628c751a8e2e4470786f718c2206c6998bcd12ae0d2c468869314ce0bbc4bc8c6518ba267435388c107d21e6442b8e591c9231cc6838d859c8a1e7c10c4d698ff225346b44d798e8a1c7a6b4c79f0efa08646934d07958a25346fc8e4918e63416722877d0ff2349a680c6cd0c66199c3504cff9cca399c49e8beb1232379a614ce491cb20fca22ccc2915862b244728247158e1164654c5b709d511666fc8ac3159223947078d3318c2339c4168d3b1036255c4688ac700d633ec0cf85df13b21bdc5e686931402283c6b78d5908b631ec3cf82471cee25643658b0d14d2390c65384590dd339246218e171c021ba46f48d72848f2b0c3cf824715312806707869909922c5c5ca8a0113b1116676e869f19322ac446c87990d163ada1f9cab10d3e236437783f2848f2b0c507851f0432091c22c4c9787d21e62213cac5129a20ac2134c3194ca35a260bc5a90f3e2ffa213cac30f3e147c2f284cb09fa1ec43218427029a1962265cac30a3e132a216cc7518c2206c699895711a236c42168127181708f460b4a0984c230c2075ce0f1bf2205c7008e1718ea34cc63080eb141204544654a099a6631844168d3b1aa237e456389771886232c5ca8c0a8dcf395437387411367131c4eb46e993ae26cc6998cfd13ae361c37449779c1e280c4a180ea8033396400c8c22885b206c699895711a236c43f28126881b34cc63a840d1a76351c6a88ac518c2206c4ab88d1085a28244bb88ca902f34cc63a840d1a763544630881713ae280c15d82490d56232a63ccacb018e30f464049d99a6631ec4ec4817881a34ec6308d5113ae280c11e8816979b255c2ca4ba19a66206c4ab834b11a2351c69d8d51158a2b0c67d8ce9033e224c70786f717c6380470b8bcd174121e61098879194d31ce70781f91a8e33a45618c7505de31c66998c61180e31743af8e4a98cb2b1463a8d471722383c37b897918ba)) (q (ReplayFast.packedGroup 6 0x370c31a42b7868e0ada3a0c8fd19a914ee4a4895b0a7506de0db86be84cb174c13287608cd72b0c4a38d65054d17ee40d87670695099676b82648ba73b5c69745919c062a122a3cedd093112ce27786a6892b29a434f43f38b22007212dc33b1045063e5648a7517b105a659b8ac8823734346878c950a8d0456419816881d70bc4017401d831e045456581d701d60074034cac501e62b2200ec4b31caa046c63080eb00d20d2c08a8acb1036252c6e68dbd1c8604045648ac7143e2b143dc864b12b215dc12d845b11823154762859f1c1a37e42ca86930d321bdc53487db0a022e644728e77003a044c76e8c2884b703ac114c79b1835046e08d8ac901d62b0c42185b7159634c4275411b8236063e5ad80ea8237045456581d71bf204545658ac901d6046c1a08bb510860074700857712b21e6c09e88bb1d8a3b7473b8c61103601a41a5894b0b2a063c6b984891caa2b146e687b9196a31444ee867514ce2a140dc886b1ad63adc079845b0e8205ae7218c308237045456581d715921fe407581150aee063c3cd81d90b6a17dc4ac85e1158a32ec079867104222acc33a89391bba33b2075c11515962b240ef83f3048e075c562894d03b20d0462a877f0f72192c08d8a1101d619d41898d150982367c38b817d1216249c40a82a7133e3002075cc61103634cc4ab8ac907e6045456581d7158a077c0758c551ad233a441688d11b7a00746fc8e01150a35cc123866b0efe351c69d8d511c1e385c67d819f08b235f476e8ba1158e2f342448a67133a352c72a886b1d6e0fa43cc88cf08921c2c114411b8cd62b1c565811503ae2b143bf864b0f7231541a08ac907e6091c0f181e103b2046c0b3867504b60c4c2e989390982238c6cf8be902fa242c54f8cbc82370fcc56487f90aba318440d8d3312ae045456581d7158a077c0758c551ad233a441688d11b7a00746fc8e01150a35cc123866b0efe351c69d8d511c1e385c67d819f08b235f43dc8edd158e192c5e6848914ce26746a58b23129a39540ec886b1d6e0fa43cc88cf089231cc09c877302d624e443b84951b3e046a0b5c3f3159203ac62a811503b22b2c0eb8ac503be19ac6b98ac7048e1dfc4358eb71dba39547078d471ad233a46308cfb033e37e4699882d1a76354400e8e011c2e116440d895711a236f45428d7d179a1224533899d1a960fa43cc88cf089231cc09c8d430bf620bc063816a8eff19ac5638ac907e6091c6b1466b9592045456583f3129a0d0462a877f01d63154565811518c2206c699895715922394674882d11a236f400e8df9179a077c6b9848914ce380454287931a960fcc415894d1b8a091c0eb8d47158a39540ec815f0cd6044c6be8edd10d63adc1f487990e93233c4cb87db0e9231d47218e491cb2215c5f58c6b184d1dfe177877f14221d2c219477f943e1fe46888cbc8e97287c56581d7158a192c3dc867506261f744368d928e9304e4677466b9592045456581df07e6091c0af8c55105625343fc81d7158a0764235886916d22fa42ae88671a22217433586fb9056135c2da894d14c224fc45782cf0ee6192466489db151211d2114cedd18aa21ac114466b87e62a7454b89350cf2358c1f9882b022a2b2c0eb8ac5158610345d5866b0dcf29ec1cc84748cd70fcc27ec5b51056253428f879f141e13f2224cdf919fd0fce56480eb18c2206c6998957022a076456581df03ae2b143dc866b158e07841df8341177213c4674882d11a236f400e8df9179a35cc2448a671c022a144ce8d4b1a8e34ec6a88e0f1c2e2b0c62a864b0a023b1473b8e5518a61b9c18982d119f62e842608d9f0516067c0be8e4308b239246be8e591562236476e879907e63adc73384490eb6244c38b890b054d1b9e56381b505a2314a335cc550a023b1473b80eb18c2206c6998bcd12ae04546fc859f159223945618ce9105a23443498acb003a36f47008a67150a35ac33581151596075c56287b918aa192c50f834115922394561895903b2358c1898cbd09822004432886d0af205f46e285be8cd73834177815f1dba2f7a2dfc1cb054d05ae02b82d681d704540ec80eb0b6a12cc5628acb0f72077c2788ac302d62b1c325831914661f646ba84cb958a2a2c0be83d708d6230c48a87570e8d05ae08a81d901d612cc5628acb03be16d43dc84f1158615fc45d816b05dd12ce08a842783ae2b2a206c5b51586283c213416b905611942da894d0966057c33a8d3915861e7c26540eb98c2206c6998bcd022a07646fc8e77031e35cc2448acb03ae2b146a387b91592390c45385a71dba03ac08a8acb15921fe44ac81d7158a1ee40f0818f03b21b9c561851f0f3e283c68088e509e2211c56385b7176a13941e28b650836009c6c0898e81d73b142bf85010c962a2c40f8ac71c1e05f463a816b01d607640b587f912b2147c507866709e201ac42385b1176a22fc66d8b4b15e503ae674801d081a03ac6ef8a671c9213bc64c8d63180e1d7c37c83f282d71fe44ac8ac30a3e1e7c507866709e2211c13c816b04ad11666998c4316e625da0c7c115027f077c565411595960d0408a813f0df62e6c2458ac509821d2c2bc41158d162e6c3c58ac70b3e383476e8d4718c2206c09f8ac50b7e19ac3cd8df9159211645ad8ba90aee25645618ce900d20d444168cfb12961ee43258a1f033e) (ReplayFast.packedGroup 6 0x12e45b380ef158e2b8c04f841081df1e740188a750ff2251404a84b5143e1d141508c870a6e15140778339903a26141a2849681df293c15383cd02e212fc18b80ee821b01045bc83910b6e0432194cac911421fe41218095096a24144a2886305ce1e740e0807f05520f346ed865305ef0ce45c68374856f1c6439186f480ff01fc0e0c4b91b3105663e187bf056e2d6c12e84b5012a0f340ac8d170e7a01444fe8dcf00c612d46e7834103810bce1f4855e856f0adc5638a1f10562b244a287f914ea0f0c25a87bf0f8602cc1568341130a31a215bc7bf0f86133c02e85d085472c6430e40199286395400c415980ae02bc5414119984a18d46048c2280832b2415b8165008229d43fc81188083056415b8165017e09b43dc82a31592192c5658341152221c46608aff14ea1e7425c8d830ff225846cf843319da23d457d8d09008204dc45582cf03161f6406e81b6856f2b0c5648b9f15fd0a8e56380a902b208c65648acb17f21e740754159958a316a00cc15901a239547218ac911821a9400c8c26838301dc61d41599c86377c4a18e4315922304352874f08b5046643588cd19d903ae25c8d7880d72b2c00e806b02322b1c15b80eb02b207640f181df03ae2b142da87b909e2284a08cc119003a1da4035411981d604640acc68b00d72b240ac801d00d6028618f8ac680d701ac0ef81d701d62b1405081618e8a1c42050c159003a02820acc0eb00d6077c0eb8ac50f7216d40ec84f1158600740ac8ac703c6192c3a98b111b3e0d1c16885590d7e01741df82f706410566075806b023300740ef85b503b2075c56287b909e22b0c22781e30ea62c44219834719761d2c177406b95920564563816100d60d040b084390f72192c33381c107ae1b1c36a80eb0efa12c42da879f05ea0d541538159158e32cc62a8949199632f41188aa9158e119c1eb83cd003a25246658493197a127416d8c0106420b3c5818a090482144c13f82a302321972118cc01126a16020e0c341003a0564563876702c210e407583cd149609247218c6119f61ef42fd834b0b8e383c6518ec5038235cc37f8b2918a234cc1f884c901d631841a58cfb0bf62ca46b98c510bbe140475b8e551aea1d646738d591a8e067c6138c2d147a0bcc4e08b7f04610bd628c8aa30cb9070621c80eb003a05640b0877d096225245a98d5908622b1c1e68ccb0876347426281c113a20aac523877305ce02aa179c2130efe2bfc69942319182309431141c1803a2b1c16882f30ab105865618159158e00746cb81611c86056456384631d8a119c22e83d719d2318467d819f158610e43dc864b103620b44a580eb003a113c1e685c71c1e140475b8e5509262c4458984330a4e126c24e8cbb19661b1c6b9816718ce34cc187840b0cc6234434c848b197a351c0178be318a2130416d8213064212cc1948b0305ea09bc13881c1184a18741f9813118ea08c46d48da68463192c00e8ac717a630820b0cac308721ee43258159003a113c56383cd1622367c21e8cb302ce0584118848d08160b6c65e4767958e014467547118f3e16d43348a7f1b1905661a080eb0e8a1d9c21c877d0f0612c46658ca3091613043888159138a0072388c78b143e1c423c5cb7510220a9a3c1c79f0b6a252428c80370cba04ac08a4767803a0564050476194fe2964150471192921d142da830d096219a465e86670ee60b3c400856d0d1f141c4d0866a896316d44a4857301562a040d58d3c861b1e7c28c8d2d006e1ec20acc43902b2287c21c864b01d61d144a485b507621ee418686690efa1e7c3338805059e1c7c1ae8a97153a158c01b8325128e1a3434087f7136a332a186cac305a700745894159868203ac2da8745143e0ec43dc84f102b2192c16986750d7e32ec177886d19790b4e00e80eb0b6a1d1450f83b10f7213c456182d282b32b0c6518159061a0d243e5430d803a2b0c2278949117612c41778ccb0aee0c32311cc230b230fa472c855f8dde215c3c143f399d22b0c67d8e551846396437083e90dde151c1ea84610ba620d442b8ccd1cca399c49e84c707e5115e3ab89470c4510e61a0881287e71bcc48c8bc504b50c3621c8d9b08ad03c609482a481d700741868ac9063e00741868de918aa3b14564876112b613ac2af8e4306820efc5dc85c71cee39546308cfb069617ec3de80eb0cce1e7c2ef83f3003a0c3456480eb182e0d041df8bb90ec2256c585879f0eae37a46db8c5509d61d643888d6d158a203432580f1157e1dcc63b83d715720be418e43f398ea1d9c75b83130eb214042608ac51a8e37343be87b90c96363465a870318a234cc4bc83f1156a16444c887730e3e144c707865d04262a8c2598a950dde151c1ea84610ba620d455888c107e6116c6738d9f06a9164632587b90bbe1e7c3338cfb003a16442278d9f0e2e249c363868f032d1646699850118ea3b1472a8ce71ab219dc2c88ca709662a54377854707aa11842e98835156223041f9845b1022383a075cc55003a0c345648761077e0d0456187591622367c5628cbd0f72192c16d8cb305d221b424680eb06410c363c5801d06820c343a147bd8bf615423ccc38f0aa117ee2fd89f88f170d0400e82ef19221e6c5fc8759162237023c1c83504c91dfe6f18cf88ecf2b2c1a082b718f11d861a08da080ff2b1c4b6807e8c6b))))) (q (q (q (ReplayFast.packedGroup 6 0x202c65e402f95921fe439f8463114225141eb82af158a28cc54587b90c961f6426588150e1e29fc401824b005e01b46b884d311d21d02073cac9159601040088017081632c472a82d31aea35cc15780e70cea2c6c3fc8a9d152e0f5c3ac8ac50f72192c36386d70d7e390c4a28acb0626129c25684c10a0232f416d8199141e33a407889ed07c2087c1108c19133e35fc48f82cf01ba213a078c3d7158a1ee432586bf00ba37e46998cfb0f321224461838f1a8e3b145658a4d1b62314453389c1155e076438783b114fe2e5c2498ac71c1e338406e8eb7093a117437b8c75109e0f343db8cab0642225c43c833513ae230413780f083332b143dc88c30c961afc15b82e5155d039e4a28acb0022005c205831309821d645628cb105a635d41eb8b67153a2a5c157886b19da10cc3fc819914da35c40bc88210c961ee465e85791a2205241128993034a087c26c822101cd066600b8acb002232c43fc894508160f5c1578afb026e04d44108d61158e0ccc0cc81ea85cb1c3c6568a7e856f2b14325894513da087c26c82211832039e5f480e71a7a054401841a5871a0fac56287b902fa0a9c48581cb0fb219cc172838a82931ddc3608149056d05e64a28ac5158e2efc4158be910ee21fc0d28475004a190c32487ad0eba0a9c0c9876102f2038c68a8508826b1fe44a2831309821d64562864b0f7232f41778ac50f72192c3fc8afb026e251449788af11ea2fa419987d9026a087c17486c701ba36ac5eb42ef91d2141c60081510fb2230c36383ed054d0b4e0458aca825304a417742b78282211a0f5c615158502862728433177e2b1a045c34117f20b4c1ba808b15860adc0358ac91142283c15b8d59159203245f981df00d635bc0f5408b856e02840358ac9072a077c00e80c915f2355404583919b722b1451987c311110dd65648bef1b150b4e15b812905de0adc0b6801d0882077c146839b07be10c424d846905e10ade15b834103be03245fe82d315921fe41c88ac7078a22b41d683bd17fa0adc1698a0f06820e4456388ad15921fe406483c5075a0c54417837507e712844988ce5190a330c2b682a0877b0ccc65c439181920f9c56482b717fa1fe4169894510560dd41bec4a10667283c57d8cc30c660cca1bac34103be0f7a169cac30786077c0648d55052205941318341073e0e8c21983df0936143a15bc34103be3202050c341056e029c0ef801d05a62fbc1468ac30736110405083298efa2b1419484ab05e102861698ac9014201ac1ba8833114e28aa1bacbf9014d0ca61e384af0e6d0bc613080c907790b4e17882d31ab10bc60458ac30cce029c09482ef17620a8c4988ac901922fcc0ef806b003a07ac06d8a0f162619aa169c0a705a5022e053812905de2ec400e844515f2022a15bc0a7025205cc0ba816d08360bbc5d882a3014e059433a82b705ab2b0c3cf854e856f029c09481df02e605d420d816d05de2ec44988ac90a7601ac0fd81ea854702ec19441fb82ca19d406d866b141e2b0a0f5cbdb197104d60218ac304e60a8c57740a9893e04d2053cc55068201ac56485a71c8604a415b82ef003a2ed41e281eb1d8a337c5628d471516192c3dc80a7056e337c56287b9003a022c6ac844f0e2d029e73b8bb3072637ac1d080c31622029c3a98d9f102a32cc16d82d505e20c82053c12906260bbc00e8b111a6631841a588971ae6206c4ab88d118a20c3c2648e0f0b8e14040358ac313a61e7c50181fb19c6084c64083df092a3adc24d8a950dde151c1ea84610ba620d45588c9902320d8c2568b7f16fa029c5d3408b9592252456287b90c9601ac5458a3302520bbc00e8bb506521d5c045844f015226443e68d9f1aea132c40a86c70e8e35c436681e5005e13743fd88eb1b6902a63ab89e31b3d022e1948757159201ac4508949158a1ee45458a3315861e7c333877d03f602a43b98cb901161b345ed4329959201ac18fc8a11292035c06c816883d701ac0f540a1803a028215bc06b003a2b2418f8ac703d7202c51581b395161a520c7c49f164904a65ad806a81e318d42c840a9958601ac05480ef946e1b34404899a815335dc0354041808203bc56286ed0f7203c4054875b0dea1bfc5618ae31baa102c0d940a9815203bc075cac515921e740758ac681e32b244a2804101de2b1437f8ac30f721bb425c891b01e219cc37a82b70e36218c2bc83451ba503c63ce8ac90ee60b3c1508725055e1f2c67640ef81de199c561867510d604a419480ef0cce2b0c571809f079a097433886730cea025425a8ac9059e1fe453a879d04861f644ff877305b62064555836b188e12fc692837d056603c2094cac701de043656487450f3a1f62077cd3f1592251457f8a75158603bc0868375068a0d241a388631afe1f2c38a8390821b03bc0ec8ac915fe2b0c02084b914ea1e741948095096a05645bc85c5193628fc16789ff158e0abc6bf82db10320f34086836b188e1f2c692837d01e103be5648aff1586010405484b914ea251419481590dea04a45b380ef158e09741ba83450692218c6bf87cb0e420e42094c04102b21bd45648aff158612e453a87f90f3a25141948095096a2de437e8c9b147e0b3c4ff8ac7055e063c6bf82db10320f3469287cb0e420dac62381eb025228946e4439199da2caa1bacac915fe2b0c05481590652) (q (ReplayFast.packedGroup 6 0x2e553800a839b2a9400541a59542002a0ccca2d00150646514800a831f26240054179930e002a003c825000d000e3eb800282ab1f4c00541538fa2002a0a7c7cf0015053632780068003000c27a80008297000c279800080131354004413588e60022097c471001104961ee8008800b0bb4002411b85d60012087c2e30009028e14e80088143054c0024099829e0012045c14b000901d6092800080e7028c002407181320012035c0750001019e039800480cb01c4002401d80ce001200cc0650009004e00080130005005e5658cdf158a022c00e8341014201ac5648cf1002e16d400c8ac280d7028400e808b158a1ee4548801715862b2454c8939006601aa00ccac70a1a20ac4a2806d0c96199c3a287f9141e1df45f480190153152c13d80a510fe220412a8a9d152e00b422b4019943e199c565874502e21df400c80a680db287c03640a78f72295c46180a5054d006600e801919e5029651f876081432ff400e406d8a5e1502035c5b5002e336200cc82b1bb600640358019126a376c56580170b6a2b0c0c7868b158a1ee41a9406b923a2b2c00b804195862ff456487f904960ccc16784a10efa348200cc0191592005c5618a0f0ff21da469b4019959600640eb8ac51592251441585b5002e00be56187450ff21df45fe824b11aa09ec3b0888108420ccc1cc8a6d14e230fc54e8a2080332b24565868b1bb60f7c3fc80171586251441584a117fa0cca00bcac915960d040178acb00da025c0598d2900821fe400c84a10152029c65c8313164a154c6b88ac50f72005c565802f03c20abc6928745158d005e00b8b110f9a36ec46387d919da110c22680a50b0e05342be894518aa0f0c65e84a70a12088408785790c9604140a4805d0b7d005e0538ac50f722b2c01781e100821fe404580a1014e2b143dc8acb005e0784020808b0166191c0be85b50f0a24ac49c801700d635d4692897f07ae017455640a1947e1e144918939002e01ac6ba8ced1a4a1d4c15483d7158e21d43b08c2a8083006401784a11596022c059806d012e19d45a58d290f96005c5928d71158a31ba00cc02f159602cc03680970032005c0208b4b1a521f2a020c041003200bc05489230ff20282020c041005e029c036809701522b2c00c89231272005c3fc80b31bb634a43e587c50b92342c4358d9f086633b45ee899102690106017823e80330064054802f15961fe404580f10e0900660548945003201b40aa811b128a1c04019804082372b1408d802f159602a43fc81d9128a107c5a580a18e0a176c050411b9afe23bc4758d9f102a191c0188041803202a40368395147e24fc4738d7e803300bc3fc80a719f62b2c0208d330f320e3c0458d73016602a403680971caa0d0462a83c317fa1f141dd8ec51bf2253c1d585c90b96390c6858501091203c40ec868b15523adc52a87330e621cac01980e71a8e357c1998ac71c1e36c46748c51060e299c37b83131aea367c0528d9302360b6c6df8371112e0e0c4eb89a718be250c259801918460fa472c86ef05e6151c1ea84610ba620d466686f3180a2fac65585fd18e903c62da85dd0bed02a656480a900da2b2c07887310e02029c3dc8345005e025c05981d902ae22ac16787d907860f7c1898d9f01ce12b467086bf158e35d402e845d194a0412078c0a903b22b1433040a980da055c1a28acb01162b2445587d91a2a1ee4590406d959600bc03680a9002e04a2054c06d1696374c515806d014e022c0788ae50e061c040548b4b163219d43dc802f0c961d6432c87c517fa246c4a787cb159200cc1898d711b3e0abc3fc87171b2604bc5fa82e905420a9c06e821f109d04be3dc863f039a19640f281db0d8e0a6c4da40f180da2d2c515802f0b8a374c0788a7f055e04a648d87ca81e301b45a58a2b0c961d645ea40a980da00bc02080a90f96005c1578b4b14561ee4640818f0626076426087e319ea2f52036ca2b0c960d043ac802f18aa0d045648bfd0f8a253c51587b909ba0c4c6cf84c117aa07640198b971ae21fe46768d9303ee01b45fa82b708f9039e50f87450761029e565802f1236271456580a703c2057c3128ac91996251407881910861029e0178ac90ff22b2c0458ddb02be029c1d3894f07120eac1d180e7053e0abc3ac83130982129c25681b101e204bc5388a6d1ae224b40948ac712e61d0c6768178825f2b2c6ed80a701ce0c4c253802f07460eac25681b109821d645628d61053e005c1d38389129e2b243fc815f01e229c45368129158e272c64e8d23057a33b45f4851708e904a62358ced05a22f82078c25915921fe46b0815f005e21ac3a18ced06662bec5df813715dd039e549802e814f00bc6ed87c480db0f7c2508db280d7005c61e402f9596007604580a6802f0abc5658a97153a35d41eb801701ce00ba00bc01d00d6113c4e287cd0252118c0368011002e2b2c0cc406d958a28cc3dc864b1516132c40a81d910060a8c56488a107ae1afc363812f0eae251c153820d191a079436c87fb00da10fc65c82c30661039e0738acb002e004419640e780222b2c4e2844f0f9a35d41eb8017055e2b1c658840b0eb232f41898ac51002192c1d884c10f72230c557402f8022005c07380f100222b2c6ba8d6301ce2a7454b8017005e06660eb866281e332c40088acb002e106c5638d7507ae) (ReplayFast.packedGroup 6 0x2b42193cac7059a0c9c190407b80f6188203cc09300f201dc03d82a4858b049456a427584ea0b1226ec6ef09ba1a0a304c9a509b517fe16d836884d302c413485fe8a5314a430447378f820b1a30dc61b1589122e3fe848a85e70d54153852b05e50c1653c8ad683932b0c4f786330c620724182427784ce09da391cb710e451cce1538757039e0b4a0d0c1a101f900a6014873180ee018a397c51b10a50bee17d81868e5b25844a483968e5724f41528be48e4b25f4163472381a6036409546db856a06ba272c6db09c91c8638a8bda8d8715cc4c1412b8eae279421488010c860a9a091c12b0bd6048c0a086c2828b1d5c32089e0825704ac0a286c28e3739941bc8e668e3308844f047178e5e1cb44ed47158c8227bc31846fd8de2106a379c03900551bc601c80c700551b7601c8b388db30af456a46cf826e17f235ac64d0d7d0f2e1e583088d172b2c1a084b50c7f2b2c31f466380ba14dc528466189ba3b2232fcd3309f234ec52d46538512059413680b104bd001e1108007146d18d62da863484a70a8445e8650843b08741298a368c9f25d443e461b812a186a25ec8b9097918fe59f84908c6b1e7c3c445e5906e20e42f2463193c22e2c4f140458bd617a454080450f5617ca28cc5ab0a310db61b7836d07a60b6c31541d184ce074228ec46b043d0bae70e82ea8877169c72a43c988420f2428e843a8abf14bc2af44479422111c16942c5893a0b12313c6c90d8e01741eb848c8c4b1e543d08ad68c4714bc36886c28c370a242bd4619847608d456a42df958e0c8c57882de8c1f1924309438d8c1e0e3220cc9ef15921d5c2b9841882372b1c166837302360c8230acac7143222341b84609906221ea301c78d12521e3a2fec9b9170626f22dec09705b623e41e683688b7316e42de82a08bbb1fb41678650837b2b0c09881bd03110a1e29c85dc83a30744143453589da1972299c5350a6612322f1c5350a660c72160c7ef108906460c882c08bbb1f1c17445db8f761e122e8c26913e512ce711889d1c49126e19f83c313f51006200849a89571004259449b8956126a066c4ab1d7d032e06580cc8a9b1ff42a643e191560f822b3c6f10ace15f41dc45bf894212422cbcacb044d164615482a08ad329d420f40cd819a0a7a2afc6d10d89156602b81048aa70304062829e8a9f165c25944e3866a0cdc56a44af9cd612bc27143fd87fa2b1213bc27714ed0cde71183371c4915363b987eb0ca10cd67128e23066a29aa19bc887066e2b1a2a0c3cd00b60412293c7890f0e1f0c5bd860c8a3325d428bc949127d13fe561818b15da062227ac11b054913ce20184ab11690bae17589a884f708dc13d44e58c82287c3608b770d890636062861e825b04b40c640ad815a02bc14f44dd89563af226cc0951475135616d865e88e3202423844d3857e2b5a266c7bb0aad0b6616d82d9146d130e48982a6897f27c41a9422f958a08bc57b822a897b20bc32844b7879a02541b4449b89361b3a259c49b0d6912be24d8eb08957126c75944a7854e1d5c40089e086ff2b1c29c8a1f09a10dde1bb837f15a906664b6893e810302042834191832206644f1449b932a3ab2219c4331591125e05881631301013602680230c3d10e6302851b08722d642f344938c0e182456b448b8fd2194223ece591cd511de04a80fc88e7200c153447185b60dca237c10500ee10520cdc1ad033618c222bcac70c4e2e1c20441a58ade0a820a9c153034a2b5a222c2a7082e1ffc47d413381a602ec099854c888701641ef443d958e108415387ff0c5510ee4258b81109907764db81dd137d10e628d86050bd510ce20b82a70fe618ea218c0c9028f0a2407e4143828e050c2f3441f8eae1dd2171c3a70c060b8a208c3d708d613421fec22b162a183216ec2a10fb20b721f6c3d708690fae5618185161e062a1d4cacb094212f2143c28704bd02e61a180b9075108e65628239011a08aa1f4c5c1129215cc301879f0bd10f863f6856887bf00d405e815d0c3d0f763dd8ac48753024c03e83a8845b2c8c24e8ac5093608b2015c2a900ae00aa024c46f009102162618084870f13341c3411f899a047a12ac91704a9018e0318ac485370aac047829a877b2b242b9890d11b507c63df81f084df015402b805d04de2b1a0c0cac3007e060203cc2ab012601e21d4c2ab05350e3615f890d13190e2e1f78aca87130af43ea42c1858228ba1bac2bb104d0dc64398ac686a70b0423b4185830a2b0a115c22b158908be1178ac48637283c25089b681070b9c04143138526015407e42f383ca151436882a685df148c42741f18b821e120f7c1f103de0a7a0c1cac3026e09cc0c142ed920a2b22175ce1d1c5e38c47118e251c2e2cd470642e590be216c4f240478a462aec02342e3875213fc2f442d393762e144de4181838a0602161cac7079a0ade02b831a854705340e786c083a7074c0ea829e84ef1e8c13b8ac2845b2b54141823504590a7611b8131042d0a6e0ea8078844f0fec1fc829e80c7089c116806304f708e4152426f943e1afa12ccacb07de0da41fe82db143e276a0aac155031e2b5a12ac913121e246415386dd15ad092e30c861b15ad06fe30181bf0bd5087e59e8434841b17945b085e283ef191c35f41eb896e2a3c56241e58d922dbc36141db964e1ca2041cabb0105))) (q (q (ReplayFast.packedGroup 6 0x18ac3218420849f264c324812b0852146c64185348497220c23a824b02f31e5c2f4405f82f22d041278ac300be09540bc424f849e2b1a12acae3048b075c1fd822708361412111c52f0811085e1fd8227041f102c5224183958e108421e852f08ad05e6562805f07ae2d041fc83fb085e10ac4078179085e2b1c56183fb07f22b720bcc9950ea2019c3dc864b158609cc15480350c3e29fc0c1818500ba232427286c10b86158c37184a680cf246c113405f9752019c5a0824f00ce2d041eb8ac708ba119c1f2842f0856017c4ca83fb041e16d43fc8341096a0ea45d1877b15d223b42b68647097a091202fc995068212d41d48ba3158e0efc0eb8491155212740bc877b0ada0b9c4a287f911d22e8c56187b90fce00ec3ec877105b611c41b4805f06f2088c56a8271053a085c51286ce849f1d4441589450ff20f5c4ca83fb07ca093c41589450ff225b44058c7d0e2a083c2108794849f0d0425a83a917461dec474856d0fb22d241508647049e034428d88850a5e0f0c42986bf0d8a281450583b90f82095419d43b9884625cc12a8a3486770c5c57e424f8eae17f43ab86470e3109163ec85290541083e3fc894518fa1c543908757054e1c6c21986311006095c2b681eb0c8e12f429e83a882f312d40bc41cd9586304c0d6caf91ae505e604a8a3506f208b2033c06716820f5c5628cb70682192c3a887b90b6a25143fc8321132a10bc39183b9055615b4113863b018e2ef41f584e880cf083c5628ac708c6192c233845d0f7216d476e89450ff20f5c5618995085e10ac0338ac508c6192c3dc894507ae300c5198a8b0fb21e144618573124d019e1a083bf02f22b1c1df83411caa0f9475b83fb07f226547218ac51e0e192c7078ce9060e02d467d8d0318c20f641fb8bc71a8234cc69d8d570b4203843438ac31a8e354459683db07e21ee42da89450ff215cc2b6803b0fb215343b8869109f6019c06882b30a36318c2b08b0d0cba1a643d5876d09de35cc6098acd1c3626a45e48e5d0d5206b45618ac519f633a41ec83f7060e340c5e38d331a76351c6a88b2d182616947078cd118862dfc70b8d5d1abe093c700873b048a160a0d6ce490e1a3964255878b07fe39ac6068be50e5609240de833b0d8214ac63a41798e0a18ec25081ad007615945388a6d07f60fe44ca85b5128a1fe4155822700ae1bc42f8861f05ae2f0c1778a0513461e5c3b5817915ae278c0e6893e8acb1f642a6877107d6019a274c12b0eae257426084d513c10ee632587b90fb22d244618a7f0542184c15343218ae623a431d84a1035b06b40c9865509d213040ec849080cf0b6c1f28995158a192c3fc8757054e278c2608a7b151211c40338aa90922128424e8ba3137e243c1bc8a0514162b54180c2bd15ad019e1b4809700be0ae40ec81e3120e089c02e83210236019c3a982a48077192c56182e911861b1c02e89270eae13044f0811b05b60c8402f8565030e148c01d8301054a213c15c850a841f2b1c23183bf0b6a2b140198ac30f7224e43f189450ff20ee41eb8cbf158a00cc41788310c961ee42da894505ce15cc2b682a10ee61f6430788c30c521d5c21582a713c2083c60043b98e0a18ec2da8ac5006620c44178cd307ae118c65f83bf06822b0c3dc89390fc6192c4a2899507f20fec3eb82ab07720a7c04b85f100ae2ef430f85230bd6318c4ae8adb14751f9e2b9882f10622514019864b0f7215b43ec82a10c1e230c3148757054e30044f047d78c961ee43ec82a10c1e230c4d587198c521c6415347698a16211a107c6470942265456180330f72183c46186c717da04dc4d589270312083c4f084c10aca12143b447d585421dcc31789b684db07bc136825e8c2718a430947d3902a230c3e8c8090fb107fe0ff85f28e471c8c3ac478d8a9e1c343c641d1819607422edc1df04ce16462a985da8b072b446fc453d8b22106a1b5c9590a2a28c2045cd0d1a1e237429e8c750aca0aec29c897b0b0616a43df8a7c800b2b14002827b01160a92002c005059a0daa33ecbbd053d0c4e2f883128ca7035c05d8a408bbb312433e4001905e00042ee454d816e052c2a6462786ba189a1b6ca3b06d9114e0f4865284eb114c13a46f390622d1a1c6c9530719058e0b186f28f9f0af423a4199928a0662282c07d0a091336562858b09991f364f7863d0c6106861e18ac5052602540d08b62810f030c03dc08700f51eb678387ac83a3056c0e846dd82ba1b7217dc2f905f51cde54387368f5b397c7378ab108021a2c3c5471b882e1d5c38d82a68f4712d41d445b38b5e16cc15047a1910a1e56297887c8f1b2ac43c5cec51d6e140426e41a3834617aa304c9a30c111e162848ae88e37200c3fb837488fb11f41ff46d98e361b642ce4783922e2b5a3b4c2db00bd019e03383728de7031437945db851a097a2dcc6ed0b72176a31fcacb068218fa1f5c51b0bd6318a0c5c3eb031604dc4db475b959607a431f475981b6034c06c84a6819b033476447538046061a27ac37907022b521d2c0f912c509d61d2827480cf017c03384f48e9f06ac470422b87862eba0fec5f1148907d60fa81fd0921022e045822a8967388c71284b311322b5a3a5ce6b184d1ad635a822a8e8f3964611412f825e04d40c4474393322f2a3a0c57312322382341c75713c1028e00481350146) (ReplayFast.packedGroup 6 0xe5c113802b061610d222bc2f90bd9114606a83f907f60f761df8341074d08ee56281d7095208ec3064321942e189218dc2990611035656583cd01aa256450787f90a3e123c42385ed0f3e0d045dd85730a160c844ca40d5959626541df8451128a283c3fc834107f20fec407831b06420e7c48d8a9906e6089c49d882b167217b429080d5108e0f742858ac50efa00cc2b18030856b077c15a431b941e25143fc8315115e1dcc18d445195222b2a21ec63313de0b4a219c5750e510c6e56583510ff20c6a197cacb068210a449a892312722d9c54e8a97065e283c1fd83f90852248c49c83bf074e1fe4424852112360dcc59c8226865f1e7c1928a0f07ca2a641fd83f9132a11ac1df832f00b617c466e83a102de10d4185802b044e30f45218aa9050a0a64225416f87f20fec2f8816f187a085c1738450865f0b4c316863315321e7c5ff8b0b098a0a9c2508b850a9a26c45628c370f620a8428985030906178c29988d3065e0b6c1ba442989d6073a1f5cac514fe13321eec3bf00b6025414985f102110ee64198518874f203c1bcc3a7073d0dce0b78cce846704ec119436b80b60a4c68b433b8f92289a190c63313de26ea172c2a70eae0d8c38d82e5112a0c8a18dca0f1a3e18b43be831b1a410af625683ca856b07640eb83dd0fc10ac669d827f94b6304a127c59b0bbe3132058c0b102da0a342e842238b6a1e1a0d0c9e516e227820bdc28d148505de28d86050bcd04862d8836a820b0154084403b9596008c01d83fb07f2314c15840dd8a36179a061ceb71caa3974354878c808b12cc15e84e2807700ec56281a1008a2b2c380817701ba2b1c08282a9078a2d940618226820b2b140228acb007629fc0bd40dd9596288c663817a80772b145a08a230f72093c174805d158601140d08acb06a21c040bb81d9114222ac5c98a3f059e331c1548ce101ba048456383cd11ea265421783f907f6089c56e80910be2088c08282e70bd618443fc803a849f2b1402281a115961c040bb86730fb20b3c0bdc2af02f5092e3fc8852808b01140d083c315960d441c98acb039f030c0c7c0c7044d05ee1fd8c52829f063c5634045829e092c5628b410c96288c3dc81a1115e22ac3ec86c711860ba45c98cc70a6e2b0c22787d914462b143258995085e183c09b81cf0e46129c50a85b50ae6011423f817a829f2b1c0a7417b82f62cba125c24b029f06845a08d1b08ba119c5628a230f7222bc45587d90c961b1c4618acb11622b0c0b2826703be0f9455487f9132a242453d8a89151a124449b893507f20fec250849d0f22032c0f5814f04be09fc56a87a509a5093656583e484972d0456281a1115e22ac3ec87b91a2a288c56288af11561f64563882b0f720ba429b864b0d8e230c5c98ac302ca099c3b98909119229ec5448137126e24d43c887f9029e25a43d284748333399c1c086d881b72c7c15a8b0c81a7066473580db01a6116a0d5c1ab1481088e19f8a4483a301ec14f41ab8fe622a20d0c023159506667358ad917ca177433f4191949a0acc124418f8842088a011c02302a70fec0a6c3f918a5040e16d880b1611017e16d88ed06e5008e02f80231586246c549822680472ea402f802308ca26541f283d708d62b0c2da81d707f6053425a834107522b1c1fc882b08d2117c5d181030b6a075c4ca83fb07ca053425a834107521dec2b68ba307f20744563882b136212740a9892b153a2a5c0cc415386820fec1fc882b128a1fe428c893f07a61cec2f883790321040e0d089750a322a7454b89b1093a0662011c05f08ca3b7423583d7158e2b14561894119d231841ec859b189a34cc69d8d471aa20c1c05a8d411aae168407086871c1a0cec72a8e4307ca3adc56289950e463c1c415859f02be25143fc8bef1ae631441f8869909de040c0f182270dba2ce40118df905de2b044428e1b149a38bc6b38bc91826397470086a91c2e310c1f5410387f20fec2f883410e760f0c5f78ac50b6a1d44415815f128a1fe41dc83f907f617c41e183410b6a2b143a8882b02be25143fc8a9d152e040c54b8a9d06820f944ca8ac50b6a25143fc864902a60c842b98763049a18ea0a9c15311022214210824f18fe18a426085bf0bf9054e1fc83fb0be20d044ca882b02be054c2df8a8d085204ac4d1872e82a71dec17382170dba0bbc59c41038206265441589450ff20aa428a821705ce1c1431d8b9d0bd629b42df818f02a606ac5468a050256226c2888852820729fc15082ab186e15b457082270e0a025c36e8b3914da040c12582ee8773146449f837914fe064453082ab0ada089c382805505ae29b453883b883d728144f489be834317c40d04199868212d456383c3161228d416d891709ea1f3c315414d958e20ac4a287f912da202c0cc862b153a2a5c440888518fe27844f281eb14f231f423a84210f2e1f340a685fd05a616fc420841b006e0aa412943eb9c921c3472c84ab0f161d2c1ff43b9940a06a21bcc99505521454113821701220b9c081863b190a17ac30b849103562a3409541918b6a2514415893f07f20fec2f88341132a1d440af87f914fe0a84530864906f225cc4b284a114da29c424881a908ea13845468a0503210de64748ba30ef60b9c10b86dd1672008c177888509d109360d5824c86772b1c41589450ff225b44058c7d193e)) (q (ReplayFast.packedGroup 6 0xb6c403836914fe1f64260846d0cb6137c54e802482bb057412783d918c21e7c5718ac282bb093c1ec8c611596246c2cb414b82962b1c12783d918c22b2c3cf8ac3092e077c05987ab02ca0e6c07b83410ab6165a0a5cacb0f3e2b0c5f7876d0f7e14e40a587dd1589052e3cf8af91585043e56381b5078a016c08784e6828b1f2c21a413191422b2204ccac30262026410a411b8982344a029cac5011a014c30640fb8f2e1e9456b40f592b21fe43bc817703ba0a9a057ca1f050d01d6167802280571fd44f68b6a8007123c001801100ea17c2001c4850902123c00180af01da265456187bf0b820fbc0b38bbd0056187c4bf8c61129a148c1ec8adf01ea03ec0a5811b028a05745188ac882bb12042428d5b0c0a16f43004145800602bc2e0848f158626540b38bbd090a1204076897f129a187c2918c6107b22b7c0a587bf07de0f9401580f501f6305467481bf028a0f5c50b8a1d086a28440bf8d0d09f60fdc67d86ad02ba18142aa889f14a105766ad841f0f3629bc53982e282371704240848507a617e44b8811b0bce1e6c69981df03ae092469d8d731a8e09fa0a5c5f50a56179c3cd8d5a828b000c057899518c20f6456f83ef0f7e077c0eb8d73158a351c1978c1281f7148c4a68a1f0a7225d441581bf01f6221442d8145084103ee5e782ee81eb25342e08ac7143e14e44ba882b11be11546ad880709721e6c16e856b041903b602e80fb01ea0f3c02b8487158e0da450f84568057059c01c8083005603ec07a83cf090e2b1c3aa83b8815f123c008807518a5000e6748c7501da2b7c60a8003091e02bc5618035132a0fbc0b38ae3158e287c0a58cfb07ee13ec6868d0f1af6237449086df0dca356c0b7805d1b8e192c1f384a70b6a1ee425c8ac703b2036445281df03ae15e43ae8a7b151215f441981a9152e2d120a5cac30006123c01a8011001a01d413e400398ea33a456180ed15be305463082cb1916322430886170eae1aac6ad84b9132a01d4242848f0cca0fdc67d800307ca0fbc3cd815d0552052c15089d50ad6145c63a80ed15be33a45618c1518c20b2c3558c891916185c6ad848f055212e44ca80750cca0fdc67d86110f360fbc1f287570006052c150856b0f3603b4674866507ee33ec008800d084a148c13e414b8eae05741fa814b03b20f5c2358ac7100e06844f08ac50d721adc35781e90c0610420a5c4351422052a1fac01118a5052e3f78b6a80070f9463a80ed15be33a45618c1518c20b2c3558c891916185c6ad848f0cca0fdc67d815d090a265428c814b00062dac508843508d60fd456345198f362b0c63a80ed19d20fdc67d815d05520a844ea856b0a2e15ac3cd84250bca20f45b5451797662ce44b08bc08a0b228428b432f834227b44f781110b821f7c30087570e2e357c6b38d511a760cbc69943cf80ae0f3c5634503932a0fbc51b43fd87fa1ad227ac341020501860e386d51585014e029806106dd13ae3ce87d489d30efc52544d380762b220c4c757034102861708756813302640508188899f1fd45a744b389662b0a266c63d0c2512f631986a087d72a2c1f544b79422107a259c51f0a49062e28d8523054e1b6c0c544a98a2a17aa247cc3d07f1020e0b3896280e301c4041448780ba015c26744838b0a240c47d447f958a121c2c28a8b0c96245446182a70eae200c4f34475958a2a2c689447187a20c2222fc45f08d22b52232c3fb0835115e16d845488a32b2c5a18490889719740cb8af488732d441e0c0cb158507de29c8a1f03ed0ebe1e0830885bb0a8429882dc828f017429c814685932b244ad83ae83ab0b24563407983aa01e20d5cac912b206aa0adc15b0bb509f61b9827c829f03440a743ff943a1cda1f4c0d90ca502de0ea8504800302dc00042ed85da3992127c24f15bd0f265318ac682f3181c0bc43b98bfe0dfa0d4cac708ea06a421143238646007424640d38f16034c1ff42ed85da399a1cec15f15850e5e153850b181d03fe1e680fe86c32b2c1a0875a865f253421c42c985be0c740288057054a0b2414f4233846e08ca185c877054d07c63ec81f0860312d425b407390560f22038c07300e20dba17cc64d0c9615ea172c90f09ea245c1804199833239920d2c62f03490b8e24985e6856b15cc3a785e884fb2ce414f42699592188417389490a1104ee562813b0b9d097e4e8826881972b2c06583e484470c74087848c82f71e7c111416f815e187a06ac41b19ad032e56582e50196273406a845101960f3402d83610f3e0cbc235834107f20fec629873b02de10d417c830b0bda2ce43a28227055605ec3d88a768197265422883610f3e2ffc06a83bf06820b8c12f80d5077e0d041fd83f9065e11ac3be8c53019619bc33682cf086a30dc1dc84570e75097e56287a3141e1312065c32f08a20d8415a8341155203543cf8bff132a0fe41fd87bb077e0b8c235878902da032c507839f098a0e842508491095a10d4225827d04c2097a1a7c1d707f90b9622880d505ca0fe41fd8c5312920e5c1a7805b065e11ac1a08cdd0be23104562877d17e205bc1ce8a5105f210d21cec96d106624fa172c32f08a21e7c06a846b0b522ffc15a83bf06820b8c4ca83ef141e10f426284a10922130417242e38b521e7c1f482e307390e5e1a888a119ad0d3e23585b70b6a2ed41e28b4d069e) (ReplayFast.packedGroup 6 0x2b0c0af894504362b1c4ba882b009e26545558305128a1fe453a893511d1013e4a2821b158e20ac07489751bb6093404687f914ea2b0c0af8acb05ba04244ca83f91556203c182804f07ae10ac04983df006a06540c34093958e20ac25a89450ff229d41138093019e26142c7404f87f21d144a289750b8220ac49f88af1bb612d43fc8a7505ba2da45f38afb0faa18bc15480e3044e1cf42dc8093078601dc027430580560f5c55b421b849a1fe453a8ac302be11ac10d882f10622da4275421b959602344a2824d15860b741df846b0ff229d40af83430056089c4c28093065d023612687f914ea03a456586a3011a03a456285bb049a1fe453a8ac302be11ac10d882f10622da43ea421b88d603a43518945049a2b0c0af802a811b2b1c4ba882b132a2aac210808d084500ae3fc8a7516d200ac466830a81d32b0c56582dd068202cc1e180e904360b7616e82e387862b2c1a081cf8726073a16ecacb0b6a1e6c1f284a4843f02541e1831280572da410f89950055064e6fc8ca10b322c120c5cab11e0e1372067c05d019d05be05c822682232b1437685850e9a0b8a046c3ef1596316408885390d62023456286ed0d761e6c3c78ac9011a0f0c08889590bde017406488c507710446563808d158a1bb456489590bde1aec3b7846b0a3a2da44ca8a75083e2b14376874d03261d72072c2cf066d02365658ac907ca2bfc561805d011a033e05c816e811b2b2406780e512b217bc1f28b3b15fe2b0c3cd82dd14ea1fe41a084b50aee2f0c2f08a310ef21d5c4ca8aab03d61dd425b883f0222282c41e81870576200419e891101c2124c0d78a1b011a0db20b7c3df044d039602e8305039d033e5638ac912b215dc3cd805d019607a4235816f06d60efc28e8b690446265401587f914ea2aac5db818b019e03946608dda82df2b24563846b03d225642f7879b0a3a05bc5b48779132a15a20b7c16f02110ee604b8ac50d761bb43ae88a5143e1c8c4ca43a585ce085a1cecc7b1bad0c161e1830485bb19d40af82dc80730fec01c4305852611da005c00b06090e364aa888110950dfe235843886f70e3427042dd958618dc16e434f958a025425a834e83372b240cd843286ef0fbc3414369958a352427c867a856313e415843619c06383c3a18e171c922c1472f86a9095639bc738835f8b4e395472c41a99a1a343c64a81a90b590d367008a648687032c2218ac2867f015c1bd43378062122c150421d800e087431d42f38f7e199c179432f896a0d041b74309959612d41b042ef83b2149a175c0c70ab10b8e32b86b70cb10b765618a0f09650b462748ac6832715d40c989590e250ade56382b7053d05761e8815c8597016c1af42998b5e2b82143ca1f101621f213fcac51a9213e45d2418b83162b0a12ac9af0b4501962f88064849f12d427a4215891e2b2a029c3d100a508361488470829f02ec0a741fd818a05d45de41ed959612d40f683490921030e1a180c283ef264c26641f5818e2ef20f4c0cb0739074633887bf03ed073612b82a6828b113c0a241c7943e157a09dca1f0c460d541534053853212b4184404f958a0254149813b00a6105402782a4837f0b3c4a48740836b07742c6416f958e06d402d8c4105a217c2032c33f03a1007600e806509ed042600780130b2d03863fa837512262b22069c15f0a39030e00a801303f902d6507843c81470b9c03e85e880df3b745658f0707161e2c1f2403987f2335a012c0c318c20f6420280b501c200946a086870e0e3524562879b0cbe0f6c1f8879f1a661e943cb87ab158a2b2c7218c6107b20f0c1a081cd159a0fe41fd806f0be213bc01c839315922524051403995962b140eb83fb07f217c425a8341092212744ca838b15522be46b9863f0786390c564809519d22b1c7078cd719ba386c39689a91792034c01c8167085e085c0df81c681a73b7456289b109423adc7218ac909f235247838df90ff238040f58e17021205bc72a8337193a39746218cfb0d52392438683f71cb212ac06940a3958a2b2c0eb83fb06820fe439d85f113621a2c4ca84b512ea13d4051882b15920dfc0a5816e81472b1425a809503ae059c10b87bf0a72287c33a820107f900e62278ac51596075c1fd834107f21cec2f889b1155212d404a843500722b144d88acb096a02540eb81f5041218341d28216807317cc27f80390146085c0e3c2010c1906fe56380f905060a5c4d68a508353071c1bb417f84f60ff2076c7bf153a2a1c076416f8ff22b145658095096a26c41d481eb02120224116829708ce0f2a0a5c45d17f504263df87f911421cfc6da833111e22a74076ca1d0e49030e562814b1ae63524012879b0cbe304c3cf8ce9060e02d46a0870718a22b3427c8d330d0a1a241f8806f02de08fc6fc859f1c020bac0618acb12360d0456580b3096a0fe411387cb01da25fa061c69b15962b2476e81d71e0e39dc6ed88ad0716383470b8c431926030c73b8acb03ae169c34f87ad0e11030e34580c2809f013c084402380462b220b7cac5158e2b2c12a415d852e0c220a5cac508a62b2a012c0250f3e33a2012c24f029605741ec8c610bae17343d28ac70a721efc56583d918c202cc44783c306821d545998a1f004a2b2c1a08ac7096a040c1a68454804b2b14325802507b20d3463040258c020f2426880970b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x383c6998c6119ce20b469d881b12ae234456380cb19f6067c2ef89d90dee2f343498a01141e35bc6ac845b18f61e7c1238e7712b21b2c5868a691c86329c3748edd0d3e32645588180837f39246be8e590956002c42b88cf127a2fac6f341ad8982140a0c0c4010016093475b40cd95621a7c20086ef019905fe255800a81d311a4074417b8526025410f8233093505366058592828f395414a818b1365050e062833e82670874153412f8b6a1e7c177817a822f017436440ff9c1e07e46a38ce9158631d40048c70803b014400e831c815f014408b80fe812734cc6508c43162e2e5460e836880df233c005cec505b90026563800b01b22b1c004859f18c2206c6998957069623442ca8df90d26383434c8d3b04fe1bdc5348d491aa22b14564800b0b4e33ec4728ce9033e2b0c447809318ea044c57c82991ae61a7c19689971c96326456581d70b4e1a2c75b8e4309561be442b806e80170e2c563800b143e2b241718745076200244ac882b1b8a16d432587b90ff21f6c5658341078602bc5658341143e1d141d884b507520ab41278995028e062433881be815f26541f28723044a3adc52684c1151202bc33887d9059e086c2b180970bfe0622057cac70012167c630881b1a66255c1a588d10b2a37e43498e0d0d322b244728ac319f633a40cf800b1a76351c6a888930dee29a417184d70c9614047628edd0f723954057835d18ea1b5c459869d16be044c7008d7d09561bbc24c83d508c2100c76b866110ae1c2a041c24d1d6e0a52005c38b158e2b14564800906d63adc76e859f18c2206c6998957069623442ca8df90d26383434c8d3b04fe1bdc5348d491aa2239456189591d8a1404005882b1b8a024c5638a1f1caa2b2c72181010d4e37e470686f7022638046be8e491cb20ab4127808306e2215a005ce7701260a52004cac70012002c06cc57f0715002e1c58ac7143e0024564800b0ce219cc17185b5129225b43a287d9132a15b438a8d3d158e202c47e8901082e14bc30a813d0ed60ffc07d409389f2275c0d64083880201ba005c00915962b140eb8ac918b20b8c4508ac712da252456584b51016287c1a083a9132a0fa45698715054e14bc30a80930266050c44587c30f5e1e94005833680d704240a64009959600243338ac3089e19cc338867515920d0408483f9086a08ac03a400987162b2c1a08259158e03645648acb18b2192c50f89950eb20fe41fd822b02fe2b0c3dc87dd0a6e1d1453f8d13098201741ae88c3078617c419e849100d612445548acb07f20fec2f8873b04ce05945a9808304c635540048597042e2b44155820906da04ba035c3f907f617c419e8d150dea13c43d58ac3089e020c10b822700d60824134836f030225720bfc7b90fba14dc3a28a7f02fd0db63be871e867b077c61e84f101062b0a12ccacb06822b1c5648acb01b21ee43ee8537096a0ea41fc83fb18a625243a28a7f028d05fe3be813b0e3e29620a3c995015e025456584b50f721f7402e8a1f1186192c1e1824f04b210c40d0820f151229ec37a8d1513d20ef407d40d995962b1425a836b03ae0d0408483a907f200a41b68e77012a2b2c56281d7132a0d04630881b1a66255c1a588d10b2a34ec13f83f104aa390c2778eb71a92354425a84f9158e287c72a8ac91c1a33ec1e182ad049e051c03b8d7313ae22dc353817f01b22dd431a813b126a15cc48c89c881b32b0c674819f067a12ac037837110ae3964724869706d20cb446e8c1d18ea0364636436d95962b140eb84b502120d041fc802918c2390c1b58eb70a023b145648acb1dba206c6998957069623442ca8d3b04fe0fc412a84ef1a92354456284b503ae13e45638a1f1caa383467d82ad028e35cc4eb88b70d4e062c2a7836c86e3399c22d89190c82083a0bfcac5056614bc0bf436d9cce01bc48c8913156204ec5618ce9033e0cf21b5cacb096a075c24f8341092100a656287c30f7e0f0c04a85f100510d0e0e8871e867b34cc46086a51cca399c49e8e5912322f1472483690d2d0cde04a824f05f2276a0a3c0c9158a0f0c04a861b0c9a051c35f432f943e192c23d41ab882e06aa196cac509f235246998c6106d22dfc44841118f520cb41ce898b02210cb66eb87a8862733f44eb85930fc90c2e4fc8706855f228415743058f6a0e22157ca8b055d0b76330871c852b338c7008d4b1c2e153c62186ef1afa0a52157c80b12da120a14cc59f1579033624c84af019a1baa0c5c69d1182153c0c5429589322ac41ea84f308c109567068ac70b3e1a62107c99506ed0036006820e81d312ec074421f8022087a10dc8af0531057625d815c8223044412a41a58cea0fb2088c82d1145035604b8bd480572b2c0698a9300560912069cacb15922b0c1f28afe80572b2410d80cb15861fe4069834303d211ac0278ac5159629d405983c51516044414a83ad00560b742f68b6915f62334317850b0e36211c288840f10c615bc0d28031055e0fec06a42dd8eaa119214ac34307f60cb210dcacb158e2b14027857f07dd07f64a48570838707f410b419588be10d2049cac706e22e3c204404f8126013c5658ac30192013c0e1410780aa020a074c295075d038e3ec846c819f25d42964073928a01ca027c04f0127041c126408d850a143a027cac905ba08fc16e8acb19e609343fc8a7501d2) (ReplayFast.packedGroup 6 0x351c2168c5114ce13bc562815f07ca3adc64e8ac912b21fe463a8edd00b60fec23580cb007226541fc873b00a62da421a8ce909ae157469585f1089a205c55482db059a38046a58ddf18ce00044658a7f0c9601242608a89092212840f58b89033206444608b7f008d012640a88670bda0274287828501aa0b2a023c4ab19420892014c181003a2b1456489590a7e0f0c1a0815f0ff2016c1fd846b00720fe466e805316d210d42f88d2b15520d942a080fd024a023200ecac90ff2390c0c08df918c2206c6998bcd12ae33ec1a580091a7623441e2869302aa0d041268aa9176a01bc57c825d060228d44d88109096a35cc66b85f1059a128424e899519ba314426b81eb0136299c16484ef076e0ecc0248387014200a41eb8a1f143a270c00e815d082617f45138435026e059c3e5821700ca011c03c8205070a18740dd82e4805333ec0048d3318c20d2c69d815506822ed4037881b12ae23440c08af91ae63144564810904ba335c26b83c5146a337404d8e431bf22f343498a6709de26c424e82c907660e1c05083b5010a047c12689950ff212840f5830105b600042f884b509f23adc5548e5512b231d476e802915f22b243dc87390e6a017c10d8d188053352401482951cce24f448c80dd05ce0804038822f055619343ec8123041d037604a83c50186085c3e581f5067e0bac0a582970506304408e40a1849a265456487f9068226c425081eb093a0c0416682db03022be46b983c5146a3adc5548e5512b2390c63a8edd1bf234cc63082d913de27b44f58561183a164c63d814d1c02352c54280a1096a2b24326864b045e08e411b8a25070902866a288151c1e0f5c50e8e1702ba13b40228c431afa39242558e590016215c2a1845b01f60372037c155049a3adc1a08e551bf2318440d8d33179a255c1a588d10d2600247218ac918ea3b740c08ac51a8e2e4453384ef132a0fec1fc8cd71ad233a40fc8e01150a0284260849101ca0f5c50f89c31c1e104c21a81651ae6301c0f983610ebe35f403740e582aa09344ca8ac90ff20d0405084c1092212840f5849d158a2a2453d8e431bf231d46a38b9100120fec1fc8cd71ad207e46ef8c61103634cc5e68957069623443498a6709de352c70084d70be2337432587b91d6e2ed45548e551dba060402f8935115622bc3ec88c304ee2cc446084ab0016215c72c8e4916ba301c6b981650736098c0a5829115aa0afc04d80fb09aa27dc4f0405f893a128454484c115920fec1a083f919ae135c2f88cdd132a0f144ac87f9190a23a426d82e70ada030c10b87cb0552052c07f805f138e0b9420980e481ff1ee40c489ff0ce2230a072c467086902865628c751a8e2e447218df918c2206c6998bcd12ae0d2c468869314ce13bc0aa8ac900120fec1a083f919ae35a40fc8d4b09ae17c41268eb7176a2aa472a8edd0302026450f8a1d142e028449a88ab115e1f6414580e502ca35cc53b80ff0f2e1672072c3d7158a1fe45b481e70aba083462740a1958a192c3dc8ac912b21fe40d1815500120d045da83fb07f2335c04c8a1f07ae17c466e8995158a192c12683c5159225643fc818101ca25643fc82ab0ada1f2c15b8b6901420b62072c1dd143e0f5c1e286750ce619c45b489ff01ca00c443b8be905b60a9c161832305be0ae4032895083bb0a2c24884a1190a0b9c06182170f96015c30f8b69086e148c0ee87688517287450f8ac518ea351c5c88e431bf2318440d8d33179a255c1a588d10d26299c2778155159200241fd834107f2335c6b481f91a96135c2f8864b0f72093475b8aa91caa0f1476e8181095a079c0b28d7301fe399436b83570c4d079e6fc8ac51ad207e47008a1f1c1e385c50b8a1d07ae31d46a38b911bbe135c1268eb700123b740a58435089a066446080ff095635cc005826310ae138c3a34099958a2b246b484d7132a192c3dc834100120f144ac89e3013224d449288ab115e0b1c3ec84ed1a26308453f8b0709510266562864b0f722b244ac87f903462b14325881505b626544f187b900122b244ac87f91842294c33a851b03ce318c50886090bce1eac3b28557051616f41c18a2508f202620d1cb071b1218ea0aac009159225643fc81810346055214acdf918c2206c6998bcd12ae0d2c468869318a2299c277869d1a7635444eb8e011bbe2304255800b1759068e1e2834113622aa404a8109094212741fc8c530be204c42838cdd05ce030c10b87cb067e0bac0a5829705060b120aacac50c961ee45648a3301b22a2c00483c512b21fe41a08bb5132a0fec1fc8c530be2337418c84d70e7e22840d187d907ae287450b8295159222841b18367056e189c134862102aa10fc3cb80a2852b12442508c851b6a0b9c47982dd042d03fe6fc8ac518ea351c5c88e0f0dee318440d8d33179a255c1a588d10d26299c004897918ca31744ce86a7118212ac00588571cb2392407f82951b09068e51987d9158a192c3dc847f184229fc2c28b070a2a068c32a42dd855229fc5ea4299958a0c641f5414d98ea34cc630831319fa05344eb4295958a25346fc8e4901fe341212cc6cd097908ae25582259c9211f40054219953220c44a6851f159e1fe4507817704321d5c69387730c5a0b4a10ec3d70e2903367248e59019906061f78ac3159223941238ac7195237e45618ac911ca)) (q (ReplayFast.packedGroup 6 0x299c4ce8d4b1caa0f9475b84ab0016233c224870b008d01661c58049158e0efc565834100362b2401c824703ae2b140f1815f08d62da44ca822700b2123416d80010c96016c49c80c705ad016e01c8ac90ff2157400d8acb03be16d40eb8ac5129a07646a1854b043615b445785630d660b8402d4049805a318440d8d3312ae2b244728ce9105a234400d8acb1b7a000c6fc8bcd03be35cc2448a671c022a143c98d4b007220ac4a68dc5048e075c6a38ac503c639540ec838b0e8a0124016838b1596006c630881b1a66255c56488e519d220b44688dbd000637e45e681df1ae612245338e01150a1e4c6a58039105625346e281d71a8e2b1472a81d90106044c6be8edd07ca3adc255800b0e9101260048edd010a31d46038599032602341f282271d6e390c0fa8049184e0a52046c1670429021609c834281072b2400d8acb03be00e4123815f071620ac4a687f903ae2b140ec846b07ca2da45f4855d10ce344442e80830df5011e76e838b049a011a041c03900362b2c54e8a9708d620ac4a68dc50b6a075c56281e303c224d433c808302be2da44ca83f904fa148c1c6884b10b6217c0c481a11906065a041c0391056006c56581d7158a2b0c2068bab0dce13f401cc01b159600e456381e3077e0d041c9818e80730e2c2808ec51cee00b4630881b1a662f344ab801b1bf2167c56488e519d220b446886931596000c6de8e0114ce2a146b58039159610a201cce0d1dba020a016c01b03b200e42da8079158a2b2c3dc81df03c613c45618085158e192c18c8a33151605f46a187d90996089c0b38ac7078a24e4563894d16d2089c15480571b320c740fb802c810b01e456280d880f3006c213403980362b2c0eb8ac5071615fc5638039090901c6322835a8037006c565406f88ce057200dc01b02a62b240908b9880bf24e449585d480b71d5c52989e1098216f2023ceb7008d014e5a58bb4808b0694107402d8a16133c1cb40298d862b2200dc01b07dd007626085be8037006c00e8ac5030200241a081091362327424e83f9158a03a41a0834f07860a4c04a85f10e76080430c8217024a041200ec01b158e318456488e503020024014802d132a006c564828f003900b673b824d1d6e39541a08ac70b3e38346fc881b1a662f344ab8ce9105a234434986991a763b742808ec517de35cc62886f714d2287c4e78147031635447328e67127a351c25a8293012a040c1198a25132a068200dcac90ff200742d481810036057c23583e5132a2da41a0804507f20fec0168c52808b2b1425a83a91712009407a402d8302006c0af846b16d22b243fc855d077e0f944ca8959003a16a45f7805b1a560b6c0008a7f0c9604e41a080e3119224e449a81b5135616fc26082d8803701ac014824d1d6e0d047218df918c2206c6998bcd12ae0d2c46886931a7600743df8cfb159225643fc85a91dba060403c801d083a2b2426b8029049a0efc1a089590ff2060400d84b507522be451a8301132a07ac16d800114fe04e40f887d9153a24d439384db0f2e243c3c1401b99f631845648d6919d2067c00e841d09ae00a41268eb706822aa472a8e431bf2206c6998bcd12ae0d2c46886931a761fe476e81811a8e35444498a6709de26541fd83f90e7617c400d84c114f62a2424884a1093a07ac016869d008a0d0413381650736098c148806e808b35cc3d48e011bbe2304255800b10ae3964724804503a2287c167805e808b383c62b8df91a662c5c5ca8045183a119c1068c2d00e1006e0c0801d159200a41a083fb07f217c439d89951c8637e4630881b1a662f344ab834b11a21a4c67d8d6919d2067c69d8d471aa2224c53384ef0c96135c1268eb715520efc72a87bf12b21fe42d48edd01320f5c50f8a1d142e383c37b88790d4e006c70783fb07f217c41a0873b1a6631841a58d3b1a8e354467d8ce9033e093475b8aa91dba12b402985a91cca16741ab817905860e92029c8c10956002c42b8e591c92014c70b8e0117c635cc13381650736098c21a80f90a1e0274528401b8922128424e8d87005a2304255800b10ae3964724801b1c2e38045f18d7304ce05941cd8263041a01ba00dc05318860af400d80f90eae2afa03ccac51a9209fc01284f9096a0ea457c83011aa2299c3bc8177043226546b982db13ae13bc3ab8ce91c02352c2fe89bf033e2a1403c8e0f105614e450f864f054620fa03ccd491caa37e470b8093037d01c66b9897680df052c07b808915a900b64ac85a90a860d642ce86d701f6124c1828177005a116a029cd3318860cd458b8b95183a30b44bb8d7302ca098c2878434809308f44fa84c701b62304621822a80530fe41fd8c5315920074024801d096a00a2024c3e5132a03b401488a10e7e135c4ac87f90b520d041d484db03d60cc447688f10f2e140c0bb8418808f230442b817e80532b14325841d0531007600e8053030200741f28eb718c2206c6998bcd1bf22fbc6b9848915921fe47218c751dba351c2168c5114ce13bc0148e55008e2b1c706810111ca1bdc3538ce9102e38040898d7d1c9212ac72c83fb07f2314c415800b0bb20122029c3fb07f217c41a084b5043e314c03283a9042e05ec17381310ef5012642b88cf184e265c35583e317d5011e01483c3068239547218c61103634cc5e68df9030200745f78d730912) (ReplayFast.packedGroup 6 0x16fc260850305b21ff415b8037009d001e00281530016008c3be800316a635641c584b10cce2524507866b132a0fe45ba80290942291c24882e7098202ac0038d3c807f23a4262402993a2000c563843507f6089c2a980570c3e0bfc52840239586002c56380031b2e0d040a980290ce219cc0118074805300145618aa90046002c21783fb07f22b1c233845d07ae1ee43258003089e0f3465986c7064e00a456186f10e76019456882a504e206f2014cac3007e07140c34023804633a46308cfb033e2b0c0028e43103620b44a581530006113c0058ac7079a171c70785011d6e395452583f907de3b145a98435028a35cc02283491a6623441878c510d321d9c60f8c27138200a46998ce919f6067c4168ac317c61dfc25a89b102ba136424e81a88053084c46084ab0dde151c1ea84610ba6198442b8e590186021c61182e70b5a0a946128b7f0ff230b46a382b9096a13641d48028806f000c1a481530e760bf433186f2804700143dc800b0c96054c2da8949006e0f5c2178c630046000c561803b8de22b1a011c023044d00de0028ac30f72000c22783f90c96054c2da8949086a051433a8aa30047030c173851b0bd5002e002802302a61d14005871080470d0401d800315862d442348aa91586057c00183fb07f21b7413a873b0be20e8410b81b1009226c4269400b8076002c3cf80050efa05b40a98745129212c41fd802308160aa402a818d0542148c01b402392921d142da800b07f20fec0ad830d004626541f78a1f15521d5c130826b02da000c391812b054e2a2453d83990c6610f42238a0d140e2b5c15f819480a7252433487730ada0944347400b851a000c561800b1aaa0304113403b800a00ec50f80050c96054c3a285b507621ee402986690efa199c167871f038e0d742b189471002083a029c34115860fbc029899480770d040a985b50e8a287c1d887b909e20fbc561864b007619d43f188c30d7e32ec3c78a97153a00243cb886d10c221bc4ca820f06f6068201dc99502a616d43a28a1f07621ee427883ef00062b0c227872300a2002421a8317060200ea029c7b902a61d1450f83b100061c8c028800916a6058c18b8301044e0aac61c87d9023501462da8745129215dc3cd84b901e604f438f82a7115e159a01cc667101a2b1c4a485ab16161f1c32583bf127224d4524804f0fe21534328894705b6189a002c341158a001425a8c35069e08d404a8293047612441fc8201000603a4016c73b01862b441b98440804705b42c8400595920d040028153004600b4562825d00de0f340018095096a0e2c248830115520ea426c8077132a0fec24e82db16ea00e413d824100a2014c15989950b6a252450f80610f861efc17c80af0606083a030c669143e199c3cf85b5129218d409d8a97153a24642b983251a7a191c4f0405394a21174116808919b900e6333879f0b6a000c4a48ac5012a08bc306812f0c9a0a0c54b8a9d135a0c944f083d7143e294403486cd08961a043468078805b2b1412e86670f3e054c2da83cd0006252404a84b505120324016834913a20fec113867d010a015c03187bf0ef20aec09d8326805b2b1404a84b50512183424887310402070a011cac51292025425a8ac700121d14334857714ea1e9c31b8667097218e401681db04a2066c6e7813a800b0d045628ac300460fbc25a8491132a0fec562830105b6097403783cd0006113c04a84b519ba17c41d0822d065611740a581450cea059c03d80c3040208bc306864d000a287c01c89e100c212fa002ca5100a201a4002805280472b1456181530b6a000c2278095096a2b1c0048745143e1e6c0fe8523013226c40f683f906a21f2c011843481330264561820b0406081c2f9822f1b9e187433a864d036e1e3c29b863881332b0c562828902ca099c0ff860c805b2524455802d059d024e4fc8550811b25bc1ff40858512050a03cc949064a0b4a038c071087601e2041c6610d163ada027ca7f009d01e658086a680e32c0434f40698f86069c08b401b80360442009c46304390036009800c801f003c10f401b8036353202dc3f104a90166187825480a701841a9404f80e20a82024c209040a13fa014cac91292182c01484c2808f2b245618d590f3e199c12c81aa80732b140e9829f045e023c3268dcf06b900b62d985131075006e093834a801703140834003805a006c56581d7001601a403c8e5500723184005804f0696006c565881b129637346de8e4302022b245638a1f158a1ee432589590aee011c22d88c107163b142cf8e0d1bf2165434986990dee29a43ed85011732239473b800302263b740664047801608a2022c6750f36014c65a4039805a006c56581d71bf2006c5658ac9001601141a08bb51086000c700857712b21e6c09e83ef1d8a3b7473b8c611036013c1a5894b0b2a00e46b984891caa2b146e687b918a227745338a8503720f946b58eb701e6116c0c5816a808b006c56581d715921fe40058a75003615dc01c8acb0f3607642da85f712b204f42f08ac51976192c079867104222acc15a82a7044224e46ee8a11008900e600d813e8017318440d8d3312ae2b2401c801b1596075c56281df005a0e2c6b48ce9105a23446de80031bf238045428d73048e012402c8d471a7635447078e1719f6067c22c8d7d1dba2e845638bcd0912))) (q (q (ReplayFast.packedGroup 6 0xe6c220832900462b240308005008e20cc453802c808f2fe40094023808e008c6ac404780362b0c009805500122ec4015875712622b240648bf303be00141f28029141e10f44ca402387de004c002800315f236e45628a3315161c3c011401b802601540048bb1000a0fbc57c8ac50afe006a01bc01300aa05cc0ba816d083600245d8802b0026059433a82d5002601540ef817302ea106c0b68009176224c4564853b000a1d5c0fd8028805702ec029402997b605a42508803035a1242012c757000a27940e4847280270e2c1a0805500ae00241e281cf00ae004c56287b90c9600145458a331c862b2402a8009176a0144762801b07ca3adc0128c750fa6000c02a80090b8e35cc630881b1a66255c1a588d118a20c3c2648e0f12f2338c00285a7042612546ac844f124234d41598d47158a33ec28083d7034a00a43dc864b0f3e0bd2014cce9188a046400380490df2096c168824880372b143258005151601540048053003626543ab83c500562afc0f180288037014c3ab8005158a2a2c5198ac30f3e199c3be80371329004e0028ac90b4e390c02a80570012000c5da8d7318c2206c699895706962344628830f00a2132470785c719f63b14126806b008a004c05d8d351ab224840128c750b26006c6718213092a011c02a83fb03ae2b240048bb5000a2a2c453864b0f720fe42f887d3000635642278ac9000a22844a4804507ae285c0d281451546023c14d82690146240447e80fa808f265463085931d6e015427c80050b4e383c6b985011a6635241b48119000e012437c825b13621fe426b8ce909421e7c19d401380aa015c0048051008e265402981d70056000c1fd8ac9000a22844a484c107520fe45ed85f10026051414d82e70ef5011e56480051142011a012cd59129200143df860512e214ac300858b004a05da029cac9000a0c7a015c757000600140158a370572004c16d82df07f2101c0438144808f00144d884a1008d014602a80570012014c031806b0a5e02ec06880510009018e002857f158a287c1fd806500c61c544ca406380c601aa032c00316961bf2031cac9000a2524450806280a7015402b80091ab22b0c033835100ca01ac4c9899115922b0c3338d59000a252433484b10542014c2b6899f1a7a23fc335406580ca01aa033c00515922b0c333879f1ab215fc5628a1f00d62524450806301ae354c38a899f00a501960028ac9143e1c5420b880b129219a40b4850913da1d643fb83750ada191c42a825280c700143d18bda80c3000c563810f078a032c0f485ed15860fe41fd86dd187a17c414f841b1536021c0d782fa80af00140018ac906fe2b1c40581b3005b2b140eb800318660d041a789b101d22aa41fc8201046a00b202acb5b000900de561800501de00ae6bb8004800300ac01b8001158a1bfc561803195c6019a015c02b01d6000601880010cce2b0c57186710ce612d456482cf0f3a1f644ff8819044d00c6563810d00030934564805502b200ac57f84b9158600c45b3800100ae0d241a38ac71a4a0fea018cac915fe2b0c01b84b90f3a12d40ac8b790b8a326c51f82cf13fe2b1c40c800d95c6089a000cac915fe2b0c015815900aa12e45b38057158e2b8c04f825d0f3a00c453a87f9128a12d418084d9132a0fec11382db130a2aac056800d00020b9c1508713190e130a02bc79d006229d43fc8945012a12d450f874505420aa464385370a8a0ce4527875708420a9c1e6880101c228d41a4822680ab2b2445087f90486025425a8905128a218c173879d038201fc15483cd1bb6042417b404989560122028c82b12da108414340498dde215c01d4045953a023201dc66104c900de0698165017e00dc0a58ac9077e2b2c1a08a9119820eac4b083a314ea1fe424b83f9044e07bc1368091001a098c14882e71a462b9c283854911420e0451d4037958e00ac01b8230807305044274037958a2b2c2298ac3158a2b241848afe8053015c1134023958a1ee43258a8b1b72265440a87d108e900764b6882b128a0abc4058a1f0f42235a005c7b30945001e64c835f0dc1001656583e51592001c001800506fe2b1a002c00503be075c0a98ac502c2001400381e300062b0c36e8226800f00140a981df0b6a07640eb8ac50f7213c4561800303c6089c1fc87cb0076054c0028ac9143e000c0ef85b503b2075c56287b909e22b0c0f1899507f20fbc11387230f9601443788008800b2b240058ac70046032c1a08023000a1ee43258667000e0f5c0a9877d096216d43cf82f506aa0a9c0058ac70eae2654575801d16e9001e1a0800300162b1c3b38023000a192c0a985b50f3e1ee433382f5184e0f3452582490efa12c47218c6119f61ef42fd85df0696171c70789490a023adc72a838b1d8a001c6b986ff0b022ca43c78c511a661c0c1f884c9005226541fc83fb138200dc630834b1292084c4eb88971a8e147c50780b50062092c39a81cc806f230425586ef0a8e0f5423085d30cc2215c72c80391272308c63a80370006059c0a2866712920194061893512720a9417382b901560a9c245804e806f339c0cf8a3d184a19dc28f8a0f04f2092c6a3873504ad00a6011879f02a616d400280070b022a744a48a97064a1ee4333878f0e06002c563877d09620f340018a0f086a26541fc83fb089e10f46ac82a7098a) (ReplayFast.packedGroup 6 0x299c00380091522004a003ce0d0002040437b8d33092a075c01789431846001c558840107163b1404186ef04c900764728ce9060e2b0c67d8dbf01161eda008cd47158a33ec6e68db1189636fa007c00d00262b1c5488009803a004c56488a1000a2b0c15d801f00420d0400a803d077e0114333800900460f9408489b10172004405e84a106f233042e4895b120623f4480803504f200dc0074009800a2b0c56480150cce007415d8ac514661ee400482d10071007656488a1000a2b0c1eb80150cce00f41df8041007a119c22e80051586004c1a080b3004a0eec00e8ac5012a12d411689b0808301041df846708ba199c1a0801303ae008c1f284b513622aa405e84a106f226545738cc10b9202d4507823512b61fe420b801b00a101065628a330c961ee435f805d064e00e201ec341000a2b0c5638025003a251456281d7096a0f942df8034807700ec563401d8f72287c333801d001a0d5201dc50d10562514036864b0cce1d143fc8a0f0efa2fa40548a1f0cce2b2c3a281710efa00340534039928a1fe4507877d062a3662015cec51d6e1404015403590561fe4199400180aa2b2c0008cf28063001473b402f958a3524158402d812a0f0c03b402b8dde00ea006c013001a33ca014c3dd002500965fe80128047004c0b7401b812a373a00cc5b5000a336200ac0051586004c065800d158d003e05681d5056e0c44007400180020152007c02309ed00364158ddb001a093448e8acb000a0102006cacb07ca2b2c00681d7158a2b244a2882b0b6a0014017400d800a2b0c5658ac9019620ac6ed824d141e00345648acb049a00145618a0f0e8a1df44ca83f907f610f4407800f055200ac10b400f959616d40028ac30ec22ff400d400d958a12d40b789b10752003c4ca8025019e1312002cac915960d04006800500522b2c0598031012e00b469483f907f6089c692897f158e017450f801500322b2c1f783fb005200c404b80b31a520fe46928ac70e8a00b43ec8b770cce287c006822712fe017401a83e5132a1fe41e1864b0e4615f41d386c1128a2f5c0c38a1102921cca00ac015094226c200accc5158900360148acb016600c404b8167169634a41134005807200a40168031012e0014565800d124624e400a87f904e602cc6ed8d290f960f943e285c91a160ccc4ca83fb044e2f74692803512fe2b1c02f818500ba139201cc029047d0036014802d1596000c002834112361f142e580f10032039c563800c80332b2c00c4005959200e40188acb000a1c041a28029012e02cc69482cf0552089a002c345005200c404b80b31a520fe43e58004807300a401881571596000c56488ab0fb234543dc8ac5000a010a018cacb005200c400a812880630064325802901662b2400c87b9071600c4084899507f2091456e82a912fe2b1c137882b143e093c3a28671029e068451f87610ead00c6014838b068202cc5648bfd0f8a253c48d802d00321ee401c8029006100e6563882b143e039c3ae8995044e0f84154897f0ff21d6402e826f03961b043388a3f0ec20a9c21080388033011c002cac51a92000c6b9802d19f600a40008d33071e1c1c628879907e200141a084b5003200a456280b90019006656389750a7220ac50f810309a100160148001017213e469980031ae600b463a8bfd0f6e37e4721889714ce275c6ef834d001a00a47218bfd1bf22b2405984b507ca3adc5638e0d0b3e20ac4a180711846001c00288a1124a0e2c50f8e551ba23b141228e5905b614045de80490f42309a002c029158e20ac25a800103ae0d0456487f907522aa43e2894f01660eec13984db010223a414e83f9003225b450f80050305006604a83c301660d0405c84b504e60ab403b846f02160e0c152804b00320a0c14b803d053e143c0964047958a00a4021c0b902ce089a01bc32105e500b6565802912362b2c1138a93005100ae03e859680532b2c009c00300250096250877b033a35fa011c2230829006e5078072802b004400a859680130abc09d4005932a0fbc50f871480070d045fc8009004a000c561802d000a2b24450802b1ab21d5c507802d1ab22b240648bf303be00146b78028800700b4011800515920e540ef800301922be46aa801b072100965648bef07810026016802b00062b240648bf3004600141ca81df00aa2b1c004896d02da2fbc14685b515860e6c282830d08821e044ca8037000a0fbc1f28023072a11a41e3831b16d213043ab8ac3000a202c4b688a105a6277c012843d0c5a19342228c8f0d7a162408a403795520bc2016c34117fa00b43338a0f1592011c56388ad006e2ff41f2802d141e0d040238ac7115a2b243fc80c9078a0eb418a882f009e0fca01bcd9500860fe401b8ac50f72192c48d859713a209bc0c6404f8682011c56388ad17fa20bc498802d07ca2b243fc8a0f01920f141d683150162199c0ef8451092226541fc84c1016a00dc56287b90c960144027803302a205f409940518da21ddc0f2404781920f9c56483e517fa1fe40168945105623541be80b1005a199c1a081df08a212441fc84c1143e00dc56287b905d2216434a4037816e097a016cac30786077c0648d55052205941318341073e0e8c01681df06822aa2016cae70a1e10d409a8187006a037c10b4023868200dc00981df0006008c5f7828d1586)) (q (ReplayFast.packedGroup 4 0x144498803e8003000c00080130682042425a83e503ae26c4011899507f22b2425082a9017a001c004895f009a00a4660800504f62584561801b0ff2283c6618667059e014401f400980060d044d884a115920f945638025001200144a2803515850026001801300460a02003c01306822b2400a800d1639000e562800300260d040128007159233c400285b500762b0a003c0250026000c56287b9152200145618ac9153224e401980188003004c15d800115220b341df800515862b2400a86670012001c00082cd096a3742004cac50f72192c3138947047e2b0c4a2877d0ff2283c18a80a5105e0b02000c0070682000425a802c800300046998ac7000e0e2c0068cfb071e390c5f28e550576000c6b98ac5001224840368ac319d200c4183824d002236fc75b8c5100b2270400540099a8e2b140008d33158e001c1c5800d19f60e3c3cc8e4317ca395415d80031ae629346d88c5100b627041f28eb700122b0c018800b8a9e00ac55888c1004a0402004cac70716003432587b9143e2b241a080130cce0cbc00583c306ba1b4c05980250ff2283c3aa895917ce2144340888110b22bec40a8a89187d001e0048013000e2a445634007804a390c564801f0a02003c67d80091cee0bb458b80031ae637e400e809309120364562830b18a2) (ReplayFast.packedGroup 1 0x32b2c00086750006004c1a08109000e00241f2895f1362008c002899507f22b2425080bd004e2b0c0148cc1150625843fc8a0f0666))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 11, ReplayFast.get4 done.1 0] = [0x404a000002000080080002000000004000804089004000020000080000000, 0x404a000002000080080002000000004000808089004000020000080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x404a000002000080080002000000004000804089004000020000080000000, 0x404a000002000080080002000000004000808089004000020000080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 11
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a000002000080080002000000004000804089004000020000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x404a000002000080080002000000004000804089004000020000080000000 (by simp)
  refine peel_all [31, 53, 74, 84, 87, 91, 98, 107, 122, 157, 175, 187, 205, 229, 231, 234, 242] 0x404a000002000080080002000000004000804089004000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404a000002000080080002000000004000808089004000020000080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x404a000002000080080002000000004000808089004000020000080000000 (by simp)
  refine peel_all [31, 53, 74, 84, 87, 91, 99, 107, 122, 157, 175, 187, 205, 229, 231, 234, 242] 0x404a000002000080080002000000004000808089004000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])

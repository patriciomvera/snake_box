import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc54831) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc4581300)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21e434867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023e4748b9)) (.fork (leaf 0x15629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11a804)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1622b41882d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3945686d)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10aa13) (leaf 0x123816)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d236464889)) (.fork (leaf 0xee1bc33827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233464851)) (.fork (leaf 0x10c16f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xcbd9031e)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21b43582d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10b13f) (leaf 0x5602c)) (.fork (leaf 0x1ca2b452825) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbcd722e2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdb5af24a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114621440))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e22c456891) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x16626c49883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc7d8830e)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba15426845)) (.fork (leaf 0x1622bc5388f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de33c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619431843) (leaf 0x124818)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1822844f891) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda19416825)) (.fork (leaf 0x1622b44682d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122814)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b42682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1722a453889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c31847) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2844f897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3382f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc658523e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1662ac51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0xea1cc2a835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc558a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd55a3246)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1b235c6a8d3)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c436869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6d05a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdc5b1360)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0xde19c31847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43683d) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2644a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc9d8c240)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb9d6c236)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd8daa248)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219c32829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb1d5c2b6)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b44682d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e638c698b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1a433863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4d897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11f80e)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15629c51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d6394718a3)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4d62234)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235462855)) (.fork (leaf 0xea1cc32855) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x720dc1a833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd45a1246)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e879) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1da3ac668cb)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e234466891)) (.fork (leaf 0x1021c437869) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x121892)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1de3446788f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13b846))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1422744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdbdb035e)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0xd219c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1e22c456831) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x120810)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2744888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb8d6a236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x17e2c45782f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1c22844e899) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb0d5a2b2)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61d439833) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1941a825)) (.fork (leaf 0x17a2b45282d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd0d9a244)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1b43282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239464869)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x106a0b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1151c7)) (.fork (leaf 0xee1bc34867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456891) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda1341680d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d638c6586b)) (.fork (leaf 0x16625c49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc758723e)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea35462855)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5582f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22844c889) (leaf 0x141852))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d63346588b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844f899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c434831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xced96242)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be33c6584f)) (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0xee19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcad8e240)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b435865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10813f) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2744680d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbbd702de)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1762744d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd9dac248)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba15422815) (leaf 0xb2d5e2ba)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd259d338)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc357f2fc)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145683286))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c457891) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc4d82302)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb4561234)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x123896)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e334658c3)) (.fork (leaf 0xde19c23827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1021c43786d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121812)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5702e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2444788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd219c32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xdbdb024a)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0xee1a433847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622b448831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xc8589310)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb8569236)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda19426845)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e2744d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124898)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f63cc758e3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c45682d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x122894)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a453889) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4780f) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17a2744a88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12681c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd219c31827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b454831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16625449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc6d8623e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6565234)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea35462895)) (.fork (leaf 0xf21d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x1622b45282d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xce595242)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x72064)) (.fork (leaf 0x16e2bc53827) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbf57723a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdcdb224a)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232462889)) (.fork (leaf 0xde19c31827) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e2d459893) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xca58d240)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x10613f) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643274))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xba56d236)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc5582f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd95ab248)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x116a2b)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xb255d2b8)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc357f23c)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc56831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdfdb824c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1a433863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2844f897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc48831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3384f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11f88e)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16629c51883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d639471863)) (.fork (leaf 0x15623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5563234)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba35462855)) (.fork (leaf 0xea1cc32835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23bc678af)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd4da2246)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438861) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1de3ac678cb)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233448851)) (.fork (leaf 0x1021c437831) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622b45582d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1de3446784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6a054)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1d239434865)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xdc5b124a)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0xee1bc33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x104a07) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d632c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x120890)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb956b236)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd85a9248)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219c32849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1161f7)) (.fork (leaf 0x1422744c821) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb155b2b4)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61dc39833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b45282d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd159b244)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1942682d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239454869)) (.fork (leaf 0x14224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11e88c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc56891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0xde1a433847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822c456831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a625c49883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc758730c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11b806)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20230440841)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c237c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2c45682d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21b43282d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x17a2844e88d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d234464889)) (.fork (leaf 0xce18c23827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3785f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459893) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x108a0f) (leaf 0x130830))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x10a13f) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbc5712e0)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xb215c2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x142854))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12589a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e4748d9)) (.fork (leaf 0x14e29451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb355f2bc)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da394668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe05b924c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28b453b44cb8e5e1cb415944bd91620aca25cca650ed62c643b144ad8412096415b44ab911a223c53b44a98bf22c0c2fb44a787fa2b541ff44a58ffa28644ae44a388562b6c21644a1904a267204aca6b07f2100404a8437056911ee0718489029d0b36166847a893f29945178760893b038c212449b8e46287c500448b86f20dd415a44859122222c15b447f878a12fa23ec90108f90cb6195832d056111f648282b688f70b14158432986520c9c158447394ca07ec55d81f686070c6c18b82b085fb0bf418182b488c73c4c791436386c6354a22ec3631aa1113e1b18d4e888f0d8c6a6443d86c6352a186c30d18cd108e1868c6488430c34631441b861a318220ac30d18bd0cbe1978c5887e70cbc62b43ef865e31521f6c32f18a50fa61978c50866f0cdc61d43e3866e30e21efc337186d0f4e19b8c3487a30cdc61943cb801630aa1e0c35717b50efe1ab8bd8877b0d5c5eb43ad86ae2f521d5c19717710d161a28ba887530d145d3435386a62e6a1adc35317310cc65c5835b06622df21bec35b16f1019652c806480932974024432386460ac21b8c6310c6629da041c08305610d8e6a380011a910d563b787710ee61dd415b88a3114a29da1a1c94d129e0aca1a0cbb11766018e2d4806314cd01d62de807514c90cde61782e118610cbe6268c4f01c90c766348c6b02350c3662d82f518b906b660e8c1b15562fca055c0ab180d002e0058c17180e0c2c005833d06ae305c0d68bcb17b62fac0058357032e305c0d68c1917fe30045f98be717b20d8c5e4430b954e2f7a0d6cc0717822a6c5e1400b86e206b41ab8bdd067a2f3c1aa8bbf068a2ebc18e830d065e0cdc1a0830b00163c8478f8b3e8017002c5a6430b86162d6a1a0c34116c90cde19b8b72865f0cbc5c1430d861a2e4a18ec343174106b61ab833d032e0d141a98bef17e22f7c5ed8bcb179a2f0c5dd8ba917360df4198831d16f62df45bb8b6b035a2da21becb8b0c1e2e1a1b8c357067a065c6018c0517e60d845f58bdb179a0d8e5dc8bb1152a2eca1b0cbf315422f7a1adc35b16ce0aec5b4435b863a2daa1abcbd105e62f4a19ec19706aa2ef20cbc35706b60cf4198831d171a2e3c5c38b7b16fa2ddc5b5819716d10d6e1a98b9c86af0d145d5435586aa0d4c1a18b9e86ab0d145d64353972a000c5cb434597460b045d24343861a0cf45c8430d865e0c345c0432f866e0cbc5b8433786820cdc5b1434186820d0c78f8f1d16790d0e0058b4a86830c2c5ac433d861a0cc45bf430d865e0c345b7432f866e0cbc5b04337866e0cf478e8f1b16750cf60058b48866f0c2c5ab4331861a0c745b6430d865e0c345af432f865e0cc478d8f1916710cc60058b46865f0c2c5aa431d861a2d7418e832f1e2e3c5459a432f80162d0a18ec30b16a10c36186831d1e323c5c59b431d80162d12186cb53061729745a7400b94b22d02004c00915de002a184c00915da002a183c00915d6002a17cc00915d2002a17bc00915c2002a003c009159e002a002c005150e001a17ac005150a001a179c0051506001a001c0051502001a000c00114fe000a170c00114fa000a160c00114f6000a15dc00114f2000a15bca5f14b629ca15aca5d14b229c2159ca5b14be29ba158ca5914ba29b2157c00b14ae0022156ca3f00150aae51e800a854b28ec005429b93ae002a13cc9d5001509de4e9800a84eb24f400542739042001a138c81f000d09be40d800684d7205c0034269902a001a133c80f000d09963f3800284c71f9400142618fc6000a12fc67f000d097633e800684b719e400342598cee001a125c675000d08de3398006845319c400342238cda001a110c649000508763228002842b1904001420b8c7e000a104c5cb000d07be2e4800683db171c00341eb8b86001a0f4c5c1000d07862c9800283bf164400141dd8b1e000a0edc585000d07662c0800683a315f400341c78af6001a0e2c577000d07062ba8006837b152400141b78a8e000a0d8c545000506b62a18002832f15040014189800e14fc0024183800e14f40024181800e14ec002417f800e14e4002417b800e14dc0024179800e14d40024177800614cc0004131800614c4000412f800614bc000412d800614b40004129800614ac0004127800614a400041238012149c005412180121494005411f8a420022087c519001103ee27f800881f313f400440f789f2002207ac4ad001103ce252800881e30adc00240ef856a0012076c2b3000903ae158800481d30abc00240e7855a0012069c2ab0009033613c8000817709dc00040b984ea000205bc273000102d61388000816709bc00040a984ce0022053c0fb0009027e07c8004812f03dc002409581ea0012046c0f10009022e0778004811303b4002408781d20012042c0bb0001020e05c8000810302dc000407f816a000203ec08d000901ee044800480f3021c0024077810a001202dc08300090166040800480af01fc002405580fa0012029c07b0009014602d8000809f0164000404d80ae000201ec055000900ae0298004805301440024027809e0012012c04d0009008e0158000804300a4000401f804e000200ec0230001006e0028021000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801300050036000800d0005) (q (ReplayFast.packedGroup 6 0x123624680090776141c291413986de2a641b440fd85ea10e406c815b019603f209bca61026e2abc09c46b58faa00244e7893714a9023e179808e8d671da453246b18eca2992357c76714c90d1e1a38a668d5b00043f446ab92be29aa28dc3090a350e6e1cd8a688ba30bcc2e846a991aa299a13dc00104f51a9e46b8a668b13000c2c4469785ee24fa1fcc3f914d51a5617080bc86930d24533434b8696299a1a7c34f14cd0d361a68a668d030bd434042b9800a0ae2200c40114d50fde1fb8a6a87fb0ff453543fb87f629aa1ffc3ff14d51a4e17a80fc895f0be4257413d827a2982348c13714c104ce0998a608c9704e4530413b82762982136c2e10c9507d60fa8a6483e707cc5324007800e09b20fcc1f914c91a3e4b08a6a8d1b258c535468b92ca29aa33ec30914a1165e0048a5487bf256c53543bd8582165a1a9c0090a450c2e53287710971024e1ef8093184a306c3158c1c812719f41de8c0706160ef4603867d01260d4c5fc8be1075a18841a083a906b619141be8b7515162dda185cbf317ee0c2c1a9409381262f7a2acce090ab2382a09ac13514c10b5e16882d705611a2627680e3066d1a1e06b815b02ad01960318064894b12945354685879e0ac2341c9a1164a2662322c64517110ef61de8c0e8a3b1474773467f8a3a3b9233ec3bd18210d061a08bb48c4318845e242cb858e0b2c4e6899884ab2994039825503e109e64e189a304f2220a33dc9a7135a137a33cc1d3156a075a240c493090229d233bc7fd11b50c166db83051b7119d6678877719e519ce70489071c1519c6678877d19e519be383817d056e001415a466d9a5a093c695466b99fe34046788cf319ca2b3466e46619b6e224c6dc465f922a29da32dc76114c9196600083110c051956153842e8ca7038c216432d865a12fa326ca6509da01b40f8464994ce122c323ca67061e0e841a743a5874a29a22fac4850bea0ada302c9cd0b0a26622f2ca6b051e13541fc45a989da07c22a5ca6503fe07e21d8ca69073a0ec41cd43cb821a08d411743bf94ca16ec24f43ab8922040c22d424f849e1f4c53241a5834a068c158438d8b7618521b0c1d103b6212a1abc38d120e299a19ec6a30d4a0aca19bc4970b510cbe15d854a861b1a7c34c82b281a303445304197904a26bc42a4085810a033415840ab86ee0dcc53a400b8c8e1924186832f068a312c19b83bf0756002c0cb833d06ae30ac60d8c2d06c202ac5ef8c1d0bca2eca055cbb9179a02ac5ef8c1d0c0a2f0a055cbdb17922f645f68bff0156304a1d5c3ab17ce0f2c0d68bfa877f0f2c0d683bf17fe30540058c2c8c930c7463a4647990e31e21f1c31d18e50d161f18647077a30541a283bf1801191e61483bd181e301c6138c1d155a306a1dec34517fa2fec1b0835386622f8a1a2c33107562fa2198c3bd0c8e19241a283530c8a0cc2324c341176d191e3108bc68c8b2e142b98b868c8734e40038d3a8c8335cc0028d748c7f36044148d828c7b390c49c8e448c773ae44dc8eba8a3b14747718a1d1dc1147628e8a6a8c733c0c1848f0487833c2c0048f0c877f0eac5f683c10c420cf45e543ab877e18e41a083aa8c7318845e446379ace0aa46b241f183e22992319c0d902b60552318c15f00820542109ccf1042633ca310cbc100ea2f0a309cdb11b8a371c6db8db91b562b746d140378abe296401b460f94ce0c44141834e8c1b0bcc15a460794361c745034603853e0b4413d45f58fee21522f8c7730ee21212142c00105860a122f6c271056d0a16142827a8bd72684593899a8bd322bc2ce85968bcf174c2ea82b28b9f20942e6c9af133d172e74c843f1d35172653385c5165623622e3ca6b12c22c7c4b145c591a2299a0fbca6509da07dc044ca650112170e03682b483ef299406d81f68b8338247058539123a299a2dfc9ff1656281a191c31f064507ee0fd8a648b7b266c58989a28b57287453545a9854e10922cac943128a0aca2c9c61903d2164631282b68b1f2a5c0ea458d94c203240ad813a8b17080406481d68b0f03840f84585905e20c4159458394d60f1c1fd8581886e10e415a457f88c211ac53a40fb9142229c15b40f9800a03ec07c82b883d318640f486148afb234c533457b92ba29aa0fbc20103f102260f881f7011215e610182b48aef246448f82b6894f032c253457594d610e406583fc8adf0a7421b8563885e2ae4214455d853a0e041b3455b8c7618f453b451d9dc23b8c28e8a2114cd1566488890d056d155626a83468aa72adc0a9454f8f0629da2a6c4bd13fd1526415884c8a8f329465d454599e2081c67945438b5e1d9a294c5ed0bd214a42a0caf90c3d14fe46d8a6689bf28a426f453d82ae2ae40a84537913a14da29dcecd05f23b3a29cce0906f6382a29bc629127d14d65148a2d095514ce6ed8df08a63394417b8e528a5f27344d245279dda149a296c76b14c90c1e1838ef68a4f0c1c77a45218a42299a148c2910a4d14ae4378865109d14a62f485ed0c35149e4008a6a8a4b174c2cb452186962b541a6451f933e2ccc4ce443b9d3210ec74d451d9dc2135c7714519909a2c8c42544ff921e29da183cef1060e3bca272c57109c913f63998731056512f645984bc89f717ac2f8861a89f3292452a44f78c2a2c0c30b44e58f96175c30a42ab94ca12e43b082ab09bf) (ReplayFast.packedGroup 6 0x206440ece7d1d223a8a1abc3570569206e76184991d89206636a863d060e1b5c1be852707e510ce2198a74902f1dcc15b48158ee61742409c2d5059e0692407c80f164215a44e688829023213c58d8850901f15a44e68880901b1dcc357480b890a0adc3fc8196900b1dcc2d986ae900324cc400480380020aca400c5bb0ae218523fdc57b04b61a2a3f7c25f046e1aca3f6c61f160218623f5c9af0fd31ff40ecc84d03b221523f3c5570c4a17fa3f2c6230b62186a3f1c46707551f8653387fd144a15f22d5c5b7077912b631284ac89b313642d5425594ca13b407182548fbf188c2d085fc8fbb11b453041a19386269c4d1419f8342067c3ad47db94ca1acc35786670b5e12123ecc65d12ee0f7a3ebc4e109de27fa3eac9c31352268a3e9ca610d222ac409e477f94ce0a341ba834e8eab12143bf87548f8f154419747c594ca080406b81fa8f7b042415847bb80ea01cc30a47b78fde200c35647b587920f1c15847af8186037c34a47ab818603fc34a42098d3a27344cc41f594ca080c03681f483d707ac104861a8f2f168c31185fc8f2b29ac345868d0ff2197415b426f8d1a09bc2bd416b8fe61ab20b2c16502d6122a3c8ca1b14011e36530815f006204da3c5ca97069907ee53281f9153a07ea2a9c55302a1135e26484d714011a161e686848bcb29ac0678477051e179457183f68f130a0c13d4783854609ea3bec0cb02751de6143827a8eef056c0af848a8ed7037434a476987ba0f6c158476794c211dc067813382662af409a476582b6057c15a4763898a12fa26bca1d09ae29aa3b0ca19128228023aec5df07791d6e16c82db05611d664a4894b05651d56255877909091d4e4a4875190121ab23a7ce171c3214e46fe874d9bbe37a23a5ce751d1d1d0e73a8e88888f399471c84468e03383c71146d39bca37fa368cde51bf11b3e6de8dd28d9b0ea46d346c79b26369a321cd931b5918fe321863e8d8b33dc68546c399ee3442360c51719c11afe6658ce08d7b332c6734415882a32ea18ec31d192d19be63e8c968cdb0c74648464198fa324231dc6390da6384231cc6370da237ea31bc6370d9e379a31bc43d0d9a375221ec3ed0cda36fa1f6c3a90c8236a21d4c63707520fb421e8d5c8c6f18dc6ca43a98a760ea43638d228a7714dc3628d0c8a6f14943618cf88a4b145c3608ce28a2f145c35f8ccc8a2f105435e8cbc882b0fa420a8ca687d30c741f48c92863b0f4418e8c7e85ef248c17b853689eb1c040ba866e884722cc2cd82c10e4a16dc292406789ea019a025c51700950cc6198842286b70cc4605835b0c76308a1e8c33107a218e4606451d8a76147236dc53b0db51b5636a86da8e833a5c754473b9d2a3aa239bce971d4d1c5674a8ea68e2739b474147119cda3a02387ce2f08b91c367038e1c8e17381470e47099c0e386a383ce051c351bfe6ed8df28dfb37746f846fb9b66372237ccdb51b911bde6da8dca8deb10846cf43639a2e0d8a379cd1906c51bbe6778d028ddb33b468146eb99de3412374ccc319ad1b9e6628cd88017002c65946e5801632c2211cc0b07a10cc6211833117c9108e5f08bf887833bec1e043f39df20f021f1cefb1dfd0df677c8efe8127024c64d400b8126002c64e434586fa3202049c6e507c6108c1f98093068a3122372c37d19091b861be8c8287833bf41e043079dde0c1a28ecedf0a391b6e76e851c8cff3b6c33f46d79db219fa29dceb70a751b5675a853a8c8b3acc322463d9d621912310cead0c411176720845c889f38fc22745319c7a14c431e8e4a8a6314c472c46d39bee1b466f186cf9ba21b366dd866d9b4a190631b8d908843358c210441b9ac2106a1f7cd5f07dd18fe6ad83ec8c6f10f431f86411ab218dc6b446418c8235da31fc63f1b090d8e694836287a7349c1e943ad9a4a0eb2321cd21075110f6363843d0c86347c3368d2e8c87190c69e46c79a121b1667a86c399be1b0666486bf99721af66518415991e0fa618e8c7a87a330841ad431d8c760c7420a83e91882307c1e8431d863a31b231dcc090c732f845fa434196ee0d02231cb7506810f0623183c10c723c221e0c3c11e21118e231863b0c723c1a31dc3c11e1d14ee29d8ecb0c763b0229dc53b1da919163228ec90c763afa322c53b1da518863108ec70c763af2310c53b1da1117622e863d1c9d11762988e5c889f113c31e8e4c889f14c472d4447888e18f472444478a62395a210c421088e18dc6b844478c8235fa210c63f1b19106e20d84210c6e35ba210c6411af9106e31f8d8a87df0fbc20d86371ad9106e3208d7a87df18fc6c443ed87da0fbc31b8d6a87df19046bc43ed8c7e361a1b1c36307da19b469b43ed8c8635121e9c45d07a619b469a43d38c86350a1d6c44f075a19b469943ad8c8635021d4c447075219b469843a98c8634fa1bec37d0842024c62283ee86fb0c74638435b86b6106c1f683d318850d6e18e8c6e86830eb4310834107520d6c1be8644817b0b8408a80dd0179197e11a80cf03a917067048e0b0b82197a184c309148a294232ac4e10ca9180e00086028bd30b841e480c50179174e16085e88b1f0b042e985e88b170804064858f0b15129e5358439094d13e6170811301be02f2004c00909f11aee16085248d7328bc518849d14c91ade60e862b1835148e1b58adb06d9))) (q (ReplayFast.packedGroup 6 0x23542bb82b69503110453a458794ca13b42c3478f99e21e3c6794a7f80860ad253eca111cf929ee568834a94f312242124a73891210b2537ca67051a29ba1efc0d107bd29c63958a2f141529be533834f15260d22536c7c90cb5298e0618a6094bf1eb42d385f894bb257c00182b494b7000c1c082b494b3246415b4a5782a62a3c0aa4a55935e252a529c02b004a054a528ca2f13fa2992527c0610695292e3308dc08f17138c2798a0682fb24944958a67061e0e6a0bacc9f194205d40be82b48c1f0c44141878b0c1d164631185909487186457f861c9483035434a4a3f86220a8c3c44a3d81e20ad251dc5d90bf928e626f8a6492f33a1438a86d5060e21fc7488ea30c7a1b5c2938a4f12f128de53080cf005b00b40858134837f06fc0dc83f8946b131c472497f85ea0ada43cc75902d5206e491892914ed20665338a1f12411d0640d8e930e8226fc40c481f903625fc43c8dc71bb2370440f434588c632345308c79118e0d1464a8ca890ff206c43f4a3190362062387c97f0e1d111e43c897f088d188640d86208a6325fc29846e188c61b8231fc8750c7d0ea6231887506820ea46d643ef90ea0fba29bc463068214dc688441b90ea106a37ac8750de928862318344863b0d04231831c8127118c0494637868221d423186371bf10fb6231887506820fb2366c34108c621d436646c188c60d04360452588c60d042924639868221d42318638887b0d042318875087a374a336c34108c619b229dc463068214ea50ec34108c614dc685441588c60d0420a43e988c60d041f443d188c60d041e841ad88c60d040d6451788c60d0428b8ce68dd3002c37446e780161b9a36ac81b0da9147640d851c8db7206c36d46459036191231ec81b0c791c4e43c87128e2321e4388444f92fe113a22ec97f1c62117250ac8791cd1284643c8e6a8fff24a433e42918ffe0a445334a0f8bb617741a149fd81c21a524fcc2b1064627de151836493e71eb43544117826a00ac09d41138226045c15849ef81c607e24f6caa9045d1fc653382b313b61fc42be49e98baa1a7c3e340358e421c745328249155208ba019ca6108ee04d40198035095127962a28cfe93c3269c4d68a768f2705fc2b285928f1f1e4c3c782b68d531f2c34e87a68d4f1aa458d86a693b722b445782b293b3299c187848b0a41275e678821119e50b2616182c9056127563958a2f13fd274e3eb84ed13a31cac53249cf949a08224e5cc1d0c56306a4e3c5d917bd27165338de10a72234a4e0c249045d26fe7528e851d190c0674c895f1d350bfe17f830114e926ee12489b781c605524dac3070dae149c4bc43318f921ca419849b19046209c15949ab8ee616bc358498d904a267a4c3c3b5061e0d924b8c9af13451b9606181d68017118c372898112e2002a4c0c8c718ed21e672f89511cc1118e61e80d1187d0d061a0855f08c521d643a887914cd25fe71a892b1c6525e678083c092e30d14049496b821a2596243845a92c70264534496194ce169448f85c483c307840ee861492bf25dc4ba82b68efb056c3be495d80ea16ec1b447d98fb229aa4adc4990912268a09cc29d06ea04e24abca6b0cba1fcc2bd4955854e0ed41b74805900a29920e2c61b038a18524a5ca6b056e1e543fc827110a925265178864928f28bc277836e927f18942ab87e7127b2bec2fd480d94ca16bc406493b8c4e18a453b49318c4616bc30f492194ce1ffc2d3857c923b0adc2b385929237188c2d7861a922f122422d491590a621542af89b902691aee2da86ba922729ac45389af0fd623a2004ca2d0011212e1da89cd109524463d987b909550c264d98308921b0a1c47f4907939a15c443e426b909e09ac4264903808a125c0718117029d193e159830d0cc6193a480c28714d6250432e88fa91ff0a8413d48fd935e29aa47dca6b051226bc2bd462f8b7613da316c62f0c5a29da410c48510420ada47bc425085a0a74475c09f0569207e6eb8def1c02207a474c485056e1fe442a48e78b761db2472c4e3097d238621d8ea291b716bc27b48d99d1a3a7a0b8cc9f02e2328246bc0d90872128a46accf10f0233ca267c4cf0a35234e6f485439bfa384a1adca65090a17c42a143318b6a196a0d6c331035a0d6a468c2c90586225a467c5b5056523364ca898f1401232674c89771d35017e533805f06f21482463cc9f02c63282462ce09070e382a407c891101d193e1a1864e918739e474648c186fa0fca45fc4ef09c2219245eccc7199d228e4518a64916f033c0e748a1929a22822bbccf10f0a33ca29fce090aee382a114c6af0452196a004c9c9001107be29f81ef0af9229e53589410ffa26bc3fd48a585461092451c667061522863f886ac886b136c21a842891370b5416782b0913306640cd82b0912f06340c782b0912b220459088829113159c440487f9d0a10ec38a8e911d46206243ccd550522355a43acd550ffe355a219c435086521c6678878f19e521be5358941135e1974252486d945e16ec1df82290d5d21965028b331405207e386874f0e1e38ac388844f103d1dd603a83648edf1dbc3ba484b927215c444048498ffa065a41fc26d056520ee15185628c9f0acc327826c90730adc23e880711f91dd63ba8a76906f380470b40f381e629d241ac485056e201c44348218ff2214240fc7151cd6) (q (ReplayFast.packedGroup 6 0x25044b840bf81aa02fc34a49d1819e2d5a429c4ed13a11b9e5558da28cd73ba42778eea8c032e7466086e682cf33ac335416582ca059c05543618bfa2bcc300406b80ea01ac30f41db86c2076c5928852841f084410782b4973f03143b54b9d996a064c65b49e594ca337467489e4956b100455a83fc8f7b29f4748411182221ef25cdc58b17252e663638b978d8a18fa053c08b014e07ea5cac6d10e012e4e2bc82b500c2075a5c8c23502692a761b68a9d06dd2e3e495839a971b271c60389cb07d10f464e383d0971733446728b50971326ac6d74b8794ce24942d385c4970b20ac41682b29707018c0e74b81856201c41b24b7f94d626bc34543d193960f425beca6915520e6a5bdc6a304d92bf606880cf0af525fe1cf8afc870f01ac1c34919870224644bf409594d60ad4146809496f30de4035852296ef24e44404b75875a33ec6874387870e148a5b9c31105612dc604b82b495bf06442878a8086cf0d9456f836696d727145574139891604e41b5806b05692c6e0c289ec869f0d1c03c834e9463299c2d38b6a87a703842f443ad94220eb21b1ca110dd633ac1b18cff0dea344c37d83d30a6626ac3838daf157a371438a8dd9163628c231fca110c7d2dbe50883d28de728443794b6d94220d8a1f6ca1107d91b3650886cc887b284421e4ae394d6135406783f715c60fe25b5ca67143e15f25b4ca0d12752d9e32e859092ff25fc15a4295852a09ea331ca45149224ea125c66304da092c3784801813a17644004b65854e1954045842496c71784137825f056d10c6071843080a30134028836496c30dbc02c836496bf13842778a06903b287c4558a028dfb365c6d886130dee376437e8ded0e0e380455e8e170e2a2b6c40e8a3096bb033c11a889700ba073a5adc5d70f5a1e9a560c945158122f667f866b0cea22f25acc4c709c20c840c884be96af13540e74b5589b2286c0e74b538886111415a49539372254c4a883f88ad715ac41f4b518a8a33ea5a7ce6f1cf129762228a5c90031f3c40044c38986146a5a6c24115012d2e00282b694bb110c52e4b49811610ba53cc241049e08ba102c0e314f107fe10281ff14e92d1e3918725056503ee6db80fb1b712d1624c844913412d0e57f89fe968313642628a06967f092408c847a942334741208d1a812728440498ac31929024e0498cac9587327c6508c8d15852cf66e78aff1b9920fe2ee87c684431d6441f41df83be088415944b189b212c45034b3b830e0f644fe4b39804e2cde012813c89af135c26a8b35928229aa593c8090ada0aca591c29704f52c86271849c8bc329ac3558b1d0d19177e2ef85e1056505860b0815d14e92c7e2ce83bc80b70ad42bc806100b62ab40e9808e866f0cdc24b82a715c6109a58dcded1d4638047488b199c2e2b6c53e4b1394d20c3c1da8af6962331e43378a611952231a57bca69057a2bda587c7c90bae186a586c24f04921aba584ca4d067a1f242eb87a6960f384c70a86731bea1b4227fc90b09fd2c0e3e186270c3d2bfe1928a6895fb0e9c53a4af787420e6a56ec9db0d592b5e2d186230bfd2b361eb83d912192a5e499862e82df075454b81d682cf059c0b7848a9597136450a4aa399e2083c679434d94ce0d3454b834e95032a8c11746ef94322852375c6ef0dd633c46798ce919ba2b3466d4a3f94d6286c2bd41ed8bf607b42fc4a1594022c645044713818e13e2388cc07138e06b2015ca6b07fa04ec09a802b0b011c3e387871288bb117438943ef88ba1c421d6c3ad07dd28460498cae8e2728443894531942239fa210c5311c1e38a220dc41b10ea10846d049f3883636724d5c41b1b3514c62988a14889f38b4227490d81422b2a120c24114c123fe2ca8ad68d5b04c43564879826221e247ec5d713e523ee1678317121922864928adc89e328bc53284f113dd1df63be8a608f2726ac53240b782f61e4a059c0b701660ccc1b7486d90da29923e0c82b11410a261418289050e23f442a475d850e23ea3a9c5d70f82189c30c471f91621d4a2cfc71f0b3e1d723d7c0ff0f5d1de61e382a30ef1194e271865285a30b4447f49e9905a27a2162c2c507ae28fa353ce991d36172c5404603879a0c44143860286631a9c533428586622992077c3c7063e0a8c14240e781ce03bc213466f8dc219ba57ac30f076a0a9c1b64af1861e2552577c7fd135e2132576c09d14d12bae5178a0495d30f5c1ec82b095cf1c845004add8b4e2b72570c55710a52b763fe8a2511b923fe1eb88fe95b738ac227449b929e126a56cc4790a352b5e159830d0cd21c645604ad5928228645044ad19156287c567c71d12912b2e05182b09583195c13649e98ad627a20cec19d11c92af63878710956f0fa42a388c683a7014c02b81d29567384c557ca151c4e14c24b6c96d1d3505ce64f817319412ab603c807d03a5016e02d807b03a5288e3e487a6937f26fc31e467d944619f2356c5950fea1ab2555cdb715ba36e2380c701088d2a9e2b88880954b20944dc89a2951b298409e8a8d02752a863578b0d0d61042e083810b05612a7e0e7807703a92a6e5328cdb0cea339467d4a99891210ac56d8a72952b02843ad481d942220722bcc2010af12a4e18c8a8f899212fa545c42501d210b2543ccf119e619c43c38a768cd734043358cdb19c92a161eb87829507) (ReplayFast.packedGroup 6 0x1d442c8824f148627b40db8193112e2f64401408594321ff44a880a101461ed45bf88a70bb2249404e89af082e106424c849704d2021418781ef090a1f8415b40859432229c492836506de01d40428a19066a07bc1778912810b10341cd824f010a27b248fcc8d02990bc60a2891e84d309c413442ef85e20bbc09a4bc587ba0f6c4864b9d955229a2597c94d09962f641a14acb959630424fbce17157a2b6c53e89789343298423b802c8a9725c45fb89a2848f2994123854a8aeb385c6f48adb1bfa117455984628a83344c5b74501831a225c191878289a328dc3da44c381460c8c6154411813229a2207ce9916a63a6a1fbca6b019e28045e28b9d080a0fda206c91d0b2215021fec501074e130a1fcc33d0b2a2682194c4e105620ca44fb411f99522f22079c99d165e2662054ca6114d611dc06783fd0822103c1fc84d10aea28dc0778897081a08d44f68117151a309408f8a3d01520ebc0794c2b81422434614c2c90f05309e08383d297030c8c5c04c2581de0c8c44b86928e5325442028a1509b20fda206c417081a1ca2377c9410ddd308e52d8ab2976b29ac1e28bb486c70d8c31f4c21818627f227ac4f5194107f603681fc983f37045e64c198c82151a2fac9250be92c564cf8b1513452b1656281f2982f298448680c3180930562a38cd09827254c4ce4c1192e2268c4dc83f897a7301c4e585169733151c35f4299861e122c14c49199c12382c4628918923f24945308101046a26bc3fe8a1915fa301409e855f0a3119fe2d78bd28a4f19fc29346cf97321b3a053c0a71479246648f8918981f0c3c5be4c0d80ea187a605c7470f2d2f5e50c8bd698131ff45bf4c0594c208d40808a8c86c7336c5328bf3180e2fec4e58a1d0d8a19d4663417598f228840498bcb07a22c445e48cd502ce344c5b789ab1b5e18043758b6d0dea1bec2998df514c20d8c40f88c517c236ac0ba8d970a2e2dd2601cdf519d222f46898b6f1356339467d86f91b5e343c6e283ad178e365c37f8c019b56207a5d4ccd1175128de5308235146d00b60168a609753336c54d8ce51751170e6fe8ab285330dbc1b582990b852ffe50c8a0a97fb343c1d64a3d86de2d8451e4bfb97e6301c4e586c0936b2b6c38a8a7d1d223a8c31e89b497f30a7c13d466b8f5a19aa261c23f098514ee29d863e97ef26e45da45f5890a17d25fac557109d2b7e11a8ade97e3298453580cf005507be3fe8a1903dd2c1e74c8baf1d3521d66f58dfd160e21d4709432f8bbe0acc2b6832e97df29ac3fe89af144a15ea5dacbb514d51b1e36386ce866324141984ae7943e2b9a5f6c3430b7d1f1626586ba81131f140444beb818e1a525f4c4fd0d512ad6334826c8e532ad45354231848a08c411745c58ffa17122dcc7290b712f9e3d489e095831a643348ac08b7316e458f47f5890a215a3f0c55710ad1d4649c83b91239115e3fa875088ab19144da44538b4e1f82228c9250ffa2132224c4510892115422b8453122d2f9605188968e83147433f874097c7231415a8be19c120e047054bdf935e20944d24935832a1a4a2cbc9350b2d2f7649284851091247648d891c97b705fc48e4a5b9c12382c4628a5b0a7d2f662ce86ba97af1ff42be426984d2271a59dc0c3167528263fa871e89e713cc2718a0897ab1f2c07b40978482025a5e9c1830302164430f8af912352f46678820f19e502de2c880b70aca2c06580861e8d27030c34a45f59022155c2fa40db81b61a4a5cec0cf0df92d3e49287f0967b00044864ab78bfe157c09a4a118e461c943f842438466090c11746cd8d9a1b3a4e3c88315f2221a460c233048a08ba43fc56d0f8d1c6e38d86ba86831c041a088758a72377a3a0c3070a4e230236bc6d70a4d1bf626c8a1907f119ae2d38bc30269014613d8051056118ee59e866b0df9118e33585310e8221fc5a74447973a271c55b4341967a271c5ce8a11088e21d41a084630c76388a1b1cb3d0cd60d8a4bcc66b12f1207e59e866b103d2f3e335887e8d9f2cf436743a9973a271c50883a88a6f271c5ce85368dff2cf437f4533967a14ca18ec9c7063918de59e89c7173a284431b46cd938e2e7436646c1938e2e743604525938e2e742924639967a2e744e38a110c7119b64e3866c8a77271c5ce853a943b271c5ce8a1c882b271c5ce841487d3271c1f441ad938e06b22a3cb9d0a8d145e5ce89c70a2d1ba65ce86e880172e740058cc319b10c1e33583068a4f19ac2934bcd967a375a5e5cb9d19812f265ce8cbe978f2cf46ec497f94d225fc53a83af073507d61fe81f500552f1626c84c7140107d620881f48a5f1a744d78a4d128220942974bc3924a157c2fc4bc18b0a1ab23f0c9250fc12efe2a0861a977b24cc2b388349777121444a4bb9926615b443e48178ee2205a5dbc0c50d292ed606784c707f110f6499890681ef175c49987e5123903ce1fe80f307f203dc1fe43ed973a2cf44e383ed0d9e1b9c21e49b58cd61b6c4da4bb392a2245a5d8c54519b5025e53080c9151a025c0ea4baf96a60bcc4af4bad813229a25d5c0d10d562cbc1ef4ba999fa331c35f4ba7804a0bea102c4ed040928fe32b8a3e974b2e744e3866d0a8e260420a420d841a29d2361c6c307592e8e4dc899a9743286c5734b5794c2031423b8134964b26bc4a0899a9557299407181fa81ab)))) (q (q (ReplayFast.packedGroup 6 0x1b0c6c7826a949716d430a45a58d86292c1d643318b4a0cc254dc09d14d102de0bd80b6889f384c227490584922c6a46ec6c5089d220e4f98dae8ad315a4441410982121a4a2adcc1d0ab6306a2d1c5a3120a237252fc1091675282603a836c8a4f112429347178866100a1f9c717102e1d221bec37d07e527c62ce857c8a4f105c293494395362ff249ac9250aa2297a23ec93f08f9149e0c88a61126a126450489250ffa26bc11a8527104a21342af89f11432147c57e8105027a2c040a2452794c229a405180a10ed2149a22bc94308ad2f2e0d68640979336bc5e3cdc51689149e3d784c28a3b39ec7468ea50c7a14741be852707e5270608089c08aeb36bc6e286ff0e0e15d2504c499128220944b84945905e2822393c9450e4e19443328b7a97571c5c5ad4b8b8ae21f3c54b4b6f82022c022bacdab168a307c70085748c4339ec7468ea50c7a147418383c10a4f149c3108e9f1d4210ec737874296bb363c50e454b998e333c35e854a95bb20243bc4a339c06385a2cbca330b2d28763218661183d176e6638525172e2ec450e45b98bb616e2106ccf119e6084c10649358a1e29a227ac4f5193d21fe74c8a5d1d35209e49a890c8f8b04c409387c4801b00440068b5c8e2704b40bb8adc82fb05f453445d5904e175443f46f387920634389441b8de6106a5b6cb6d08351bd637986f487c72db437a4307860e0f8a1bec30706f91bfe5e386fe968f2f1c6f74b45978e37b2049c09317952b0668a8b6e942332ac5e449c5949a2fa2454cb171421193e5a3864e830f061c610469b97ae299a0f7c1ef14cd115e45484568b2b0f142ca456b8d3615aa356c12d0d59183e3078a6690f304b443c4035832600d223cc3c30206119c48b43fd88f20ff247dc71915811c6e2cd871a88a7114c53341db975629aa0e8c1d103b521d64dc8b448f830f1c47d4779915a1f02188c3110ef101262b980488a6f14dc5d446c590ea27120efcb8b175106f60de81de8c7f1b1431f4c038592363a536c33d170a2672493ca650b7629b2149c29304f519f6493867c943b287431f408f80c2023a4dacabd1c2e26d2600c1f100ae07e25f8ccfb0d8514de5f88b8a816f05fc05b43ad8a6e0eb22bdca6b135e1ff42bd4b1b846a2c6a580c235032208ba2c9c5911602164a45bc4c7116d2fde2a386bc8d8b1b042a286c48e833a7c31e86210e81150e2a1844e85e30bc40794a8982762a243254345868a2f22588cb1117910bc64d786a30d4a2e141784bc18d4a2f0419e4b3992a20f1459c4bf1949633ea5e6cb2f142926ce64688c707d91ee652289b30f721ffa4fbc5910bce17fa388c7071c0227da048c71107a202445f94b9f928225c25cec3af14e91006535840115620fea5acc2a905ea12144414b5181fe2e7a2cfc5b50b3d2ce65268ae6959724ec1b04a4b8cea3372507caaf17c6384a4cfcbf318f2298460389cb088d234e4698aae923f2d44532481f8a623a42401c09d14d11f862b38a4287ef32344638524870b31e45308c8d118e30620faca4b17990216042822b070902160428a65030a0e1420b8a6b14c2021453280cf093229341fb868312a213b411a81f5137220944ce4729967214f22cac50f16b10fde1c2808507ee165231dcdab183d165655c86a514c2041420b8a6b019e293453284ed093208d40c287a3049207d40f88aa500ea163c1a143f7870a298420b8a6b149a12644a883c5154a1e8c1fb438594c204045308085070a29a45328185046a13b424c859512a2028405187b50b9e29aa2cacc210146243419182a30f0620a41cb851f16c226e44d78bf0870b0214532818514c208d40828a6913da0922042c08509320e145268683141e1652300c9b90a3d0e160428a610d4a1264526841714d6033c3008825165e0e12300ca6b093225441e28aa50e511656412887f165d152e5d4854519f5105e5268499128220944b843858a962b2a1bfc76502c20ebc5b043358eca1f4a178c595162902165308085020109ae4d5863a82eb3824705837f070a29d2054cda30cc23002042c085173a298411a8d071bea31e451080931796180475582f114d639c421d8a690152027404c8b591b1e301c3888bf31dae2c444e58bc9088e335466886eb02ce2db468986f516de26ac24b8da30cc236bc70f86fb1b8a2f1c37f8335173a02141788a6b14d2026404e84971c3e19846d1871116222f245f98c7914c2301c4e5844719a22d6476b80a91b1e39c411a8d071d56247c0ba89b914d2026404e8e1f0cc220946c78c791442024c3008bcb0e222c445e48cd50dd62db437a8bf314c2301c4e5844719a224945ac8ed7019e10ec11a8eab028a092409e8cdb0abe2044135889115063a14601417594d610ec7388a6115c63a145f88ddf13ae05d219ac9ed030a2ea468783ad1b2e36ac742881e85e302145308235135e1ff453480a3124a286419a8825082e2504178441793da064c0c68501112e22fc2618323072e0a8c5b0884d0abe1f4c2b78764866b02145348941124a028c3fe89af14c208d424c84a5104a173c10a833512820bc219ac9ed0326063444b8bd90986000442681b1056502165ce8a69010a29ac1e383c912190bbe18780ab06dd02164d78a610ffa254411a8a1915fa1264412899f013a028405187b50bb212944538b7f042a021449c83b504d2) (q (ReplayFast.packedGroup 6 0x249c05680af01ca053a386c70d16622752023ca65092e038c0a78043008e15e403a8472985329343544c2589b21324503458b830a08d42c54c1d813a29a2604c9af0b792d265a4842497f3142c5344bc988f6055401388f68a6f14dc2a54ab596962ff2556ce15155d0446120805d0222045a52bc765056a036452b489f8eca055206bc15b01ae05523acca1b0eb2282a44ec5590e010d5644f889d06a908e612082390bf10d460308aad06a101e603c805306d51c6638c8ab493df04044f74a7b94ce29ec1a449e5999e279467588bc81b7160415a857901b52ed64dc813a865f16141974bb1825217ea5cfc3b5054e2d825c3cc0914d52cd651e8581166a2d7a5b2c15f004a04da5a5c3d10dc2325408f8cd10a2e14dc1d64b2985460f5c1024b1993721292545c15515161d922d1c9250b452b8649d8b0e8c03368c4f986008b4b224457045258a4a1692544ca8914c102a66fa80a88ef71dec3aa45ad9b1e1b1a1dec0e502a905c62d683bc82d3327c650817102d1154e39589fe8a8f057c021855286131ec45098308899f1ed42b1447588ea133a1d6c3d10dc2325408f86410a8e152c6638525075a2ec4361496b88ce25aa356cb850d5a0aca582c11108da116a44fc76f113e0d52575ca1915d516a653280e30b512bae3ac8a008dbb093c36e4ae389fa280255cc31f17f129b6038895293df05840aa415982061d940ac49b58ede1aca4ccc5bb14c9185e30e8b050c2d1c363958aea8c2704643094045822a0ac4022847a8c27144422d416982d20ad2220c441087e29d2274cd970c2636c45a286f71c021bfc38689b4891b13a412b848c92f7191421d8e9e85fb0ad417e804305f52366742843b11b104760728926822b047408a46dd81ca1b740a74195832a1eba4b8c4e116c925b64b68e98808f15cc023861492a7299427180e303e1251653284e313dd24d623683aa871b1f241c64115822a0ac2466ccfb158122e63c08b4b041d209e61482b08e1f26ac5e440918122149c535859514d11bf633f85f48c0336bc1c245fb8cca194411043f382f619741f945b9935e209458a458d915e2c22231c5570c4a17ea1c2cdf5183906de2ee8934829322bc456833d08c505162dd86ae812312640488489028a22bc456833d149a1a0c2ea8342828b12640488a4d14ca1cac53080850dde25244ea8a6b09b225344a780cf12a616e4536409181222aa45344091891206dc5308091104a05144a085ce828b18045da409194c2231c63c80910cde047c5328cdb1442024c66a8ce9117a002c3758d070a82106c11a84891d56125c6d181b702023b5c70f8149091206dc534814514d625042e741499b1e209433089ab0a3e1be46d789b9135e37142c68a6b0dfe033c608811702920e140ef8bfd17c62b8a231c9fb13ea2662208cb29170d0cae56d870e842b371437f41b794c2040453481b709122ae45e28827042a0cac2ca878314d627ec4fa882912e108565308bc503221ebc244808512661bf20dbc46314d612240db87f5132225ec2088214916b2fcc6038bfb139611223fac825173d08565358941115a2cac453857b0ffa249410a89db0bce06c456b87f488c7122424b8da314c2231c63c8a21036e22b4457830d191a325408f8a6519b6024c66a8ce9117a002c3758d070a82106c4558df51dae387c534843b11721bcc2448eab092e368c53088c718f228840db88ad115e0c346468c95023e299466d809319aa33a445e800b0dd6341c2a0841b115637d476b8e1f14d22924522899112f6145404e8091070a077c5fe89f31b5e1bdc23180ef1219118e6c786611b2e37146d586ff183e2d1c700870d0e9e2b6c22e88cd0ffa118c55786c50d8e22d442a888f111a2a1c5cb809917f5233624b843b09123aac7388e85183922e60a28d8f104a19844d586f91b5e2e7c5548a61118e31e45108c8d192a047c683809111723aac7388e85183922e61c281df17f9051653080cf046a04040778c051342051444b89ec916b22e445a8ddf1c1615d2268c5d90cfd11265cb86750bb50d0631b8340836f29a4530810114ca08d424480850892251450c89490326027426589ed036e1342224ca6915521122268c24f152d112653288cd14d629a42248d8f09a11bf653285bb0dfa1cbc2c746fd94ca040404e85bb046a27b4486824f000213dc0db82b3099608741df44d198f22884049800b198e334c3758d0707c6125c6d186610df6336c6748a6514c2231c534809d180e06b4337811f117a15044d58daf1b8a1bfc24480850ce63aac76b8e1f09a22fcc4cf8b8b1396077c64685db17fa366450e86c7168e37ac58c44d1813229a2224ca61019e08d40808a6508ee30140a2844913da02140c9818f1292134437e48cd95a21c7450f88cd010930862ed86c10cea2e5a546c15b151930766c786611b2e371437f80a89823298411a8c109827304c4cc4c1b8a2229a260cc7fd1099215e3fe885697f30b3c5fc46c79b4619843634c11819e04ea5f4c57713ae13d228cc9250aa214622fac8250be92c667388a6b0e12380c58c45cd970a173258ccabd16312b8e7388a6b1b2e36ac60f8b470e122af45e78a7d15b6385c7018de915c6377a201c467019e13542014bd7972e2cee541800317a128c64928a30878316bc2964307860e0f0258ccb19179d15a6242856884d7) (ReplayFast.packedGroup 6 0x28d2197c33d065d105620a8b4a812f1eb404b4597882a2ad22b4c17b0ad10fce0c483f282b31c840ac458b824e20fa057c0af14cd16262338b18855f0abc3bd452b96ca2982184c92906110afe15f893486630cc4533451b9462299a281c7c9175514065038b2d140113365508a64896b1e1445c44b3942e1ee224fc7d10b2d0d5e1ab8e08893b2e74177445580c229ea216ca6705160dd41a6442b8bfa090455b43bd893213b424e43bb89da15ba108c48b153904ee1ff82110275020e4a08c08804703340118082872329843d382410216045a1a4c941174105c62cc8170826704cc530420b8416299a17bc0750b5109f65098b6883cf05540138b7083b309f414a419f921224b417b4007800e29820acca4d11f9035e74f8ed708a901662178abb0855001e06b8007104a01645348571126610f4477809d09ed001e06b800714ca29a445888b300b20c344558a67165a2bfc4f484bd06860b840718eab09220b4c1248103120a06144868235149a13f45668b2316b630942c5805b002a010c0ac40d780b229a47558103000e29943e58904812b1a143f14059800e29945348eab00b204644828a6080ef22442c44059877622c44558aff165a22cc00380d714c21c845268a6501c620945348eab0206079c244824900b22994755810308f615cc2448a4d01c6299c03b84d9128212c450384b3096a3004545407794d62d0441f834280b302544a089af1436281c3c58bf907aa2394329819f1516016403b847905e60d2c1a4892b052207643ec894a812b29a4533815f1d5629ac233815b07860254532815d09da0f0c2448a67085a016403b8521077a141c23c839106a510ce1d1839d02c101de03b805303e5016603e805903e50ef61d1839d08650806146840083db2104242883d03d9079e7558103091226ea06bca61046a3aac0038a651156299c06b84d5019e079c06784670206038c244849f0402100a06bca6b116622c419e8a4d12822f7c24c800714ca038c755810311562bfc5968249029e15cc01380d714be29a4533883f09fa30941de4201840203f224fc15f14a604fa0f3c20303cd100e1e182b50b020a3420143bd830a2b3454a890d1646016a1ddca611d5611b453482c7041d0d5e70588c506ad0e4e534850707760e6a19dc591056e16c430e426d8e42286c5034211822e23aa107c1190a222b3448b420b85060d1a0f5c04302a1078e1288630800f23c400341cd8bba1f1c2a8852a825722cc45885fb0979012e281851a80930f0c28882d312d500e64e68bba800f2ee425e82e114d23aac54a800714d202745c540079156299c57f8a6912c62ee425e88b311622cb40f58a671d5629a456682e1121a2c8c2448613137216ec08c83430996144449c8393000e0bd4332849f14c211e453585fb0ca2265c4c4833d007229ac09581630eca08bc61881e2807305444dd85730d6221f46188a7e800f24e45338eab14d22b34170890d16461224309809d0b76029408c81cd14d20e4c7558acd013a02940518963000e0014534839312723aac2448acd0c2602742dd8119049e094c122849f0c5e03942b9815300720e3c2664039875e15fc53040079d56122430985bb0232083c068820b14c20ebc0028eab02321224319846b046a2cdc1c78007076e0582003c015046a11b449c81190912054409e89bb0ae600dc358861d00720844315804b000e01241dd857e841f060c002817f12723aac24483af041e03940aa8a4f076e09b41c7876514c109b6755857f14c1083e136899713120ed441a41cd8b22186c30e824f0ae614f459f86dd0d6207342b38816839b29844dc8eab08da08d40af81250eca083c1798061056e07346128993130a05e40e081c7177a30bc42841eb96fa298404e85bb05c224347558acd014a028c08c84890686132c0f58eab0a2211e45358b230912184c4dc81190686132c33285fb0ca2127c4cb8989067a0cec0958163024a1d9411781e3030205ec3b8878116c613640f3433b823212240a889bb0ae61ac412f868f05220b44499887c83d707ac755851108f224ac59184890c2626e4095815f024a1d9417983bd0d02018410781cd067630941688993130a25da1deceab0b7604641de820b0d621db43e48904877b16ec586876505e63aac24486130256144408c83bd01ca053c2b985010eae2a5a280c6af0f9208bc2428501104a0a221decb0d1d5604643588b7b163507ae4dd83bd1d56144423c8a6b074224ac56684890c2626e404e80a5023224cc539862303d630cc30e43bd961a0ef43584c33849e15cc0a84a73890a20945fa880a92ef12144e3468194d6195c50d893f16c5079e03081cc83c71ac434081e703c625dc5394c31830205ec12f8b630d1e1364148834e964709fc5914c2f85220b42616caf310a12cde3b282b5166e0542527c15d14c113363b28a60871f299c266838f149d20fe416833d107d2ee65348eab185a20a41698bb913121752616ca691d5622ac53388b315fe22c46168eab185e26242ea4c2d96fa24ac1d0882d186220b45348eab0aa22b3424486131372213414882d10ada24347558acd105a04a42f382bb0a221f1c19e8a61185a086c3d74c31977226242ea4c2f985e0ed45344c2f90622ee2616c8970795127e1278249093d30ae2d085d0804f0554013814e815f01841bc834a815b))) (q (ReplayFast.packedGroup 6 0x3b5c2ba8d970d862fec66e858d1799014e534809d0132301c029808d0132249411380c5072e0e64414822b0bc6086434e815913d2025c26a80630672030404c822b044e1e6439584a914ca15444e840c18a461aa403a8a610b1e033c32f8343027610ac16585bd0bde30642268646811b288c6468227045a03141cc847f1dae272c5f98395072e028470f843b1d0a20a411585e30432135437982c9113624343ad8001017202d414084fd011a19841e886e10126002c5888cd50dd633440b38d8f0dea368c37d8eab0f361eb45928a6118f2331c2a58e71118e2b042928600811b02342d38a1f14c22f0c3e9877706de2a7445f858d14c90236492809706a2018c19c8335153a298400b801b14ca08042c686ee80a7014c113822d018a29a41cc847f1bea02645f983d1013a2c441ca80a11c3e08ac10f85e30432030427784ed10a6299466d87c914c2267c5d4811500c602345f983d10dc2024c0058b1119aa1bac67488bd1582106c63c8a610f923b5c21d8e8502b21eb433a8607191a0d8473882db118e2fec3048eab0d861ee44f984e9176e300a046c08d09aa018435483610cbe189430486af096a10e4088411597e60f44370809300162c4466a86eb09da299466d8ce9117a267c5d48ac1083631e453084ef1bc211fc76b853908763a1404b852102b2140c33a860706f20dd464687851ce205a416d8bfb05c63aac13540c194d203141ca8399022a1eb4390856f03be29a42b787210f5a03141cb839900f203020efc52106f2030208ac22714d202640628395073220a411585e30432025c26a806300c21dfc04683610c1603043d1872b0f8e27445324053844e08b4534809d013203141ca83970732028470f822b043e178c10c805302b227a404686f3167a2712029c0531bc211fc76b85391bea2fcc1e886e10126002c6038b1119aa1bac4148a2319a2059c08a805303be0a341ba834c83bf29843e481df0eca162a0efca610eca14f40888573056a18543be86330b6a26e4394411594ca337455585a909da1a241dd80e303be04546d181e715823aac3308417083639c437d85330e0e2af45e78a7d15b6385c7008b451b8a36bc4d58d8f05920f4c530499d8d0a271453280c71679162e096853d0ae6162a029c01500320de44ec80530a451ca61a1895a88731dfc3b241118fa6009429e40c1818a0e5c1cc822b043e178c10c86a90de6243405c883b14c210e451e80cf0eca1ca2046c219044e29a404c809700c203141ca839909aa1dfc0b48cc7045a11fc76b8df517e60f4404e89cb180e2c4470f822b0f3602345308c79133e363c32f80cf0a9604ec4ce82d9152a113408880c1056926761e886e11622024c66a89e5158226ac00586eb0dea10ec74288291d562c944ce8e7109d214944e68c8c866b12a42af833514c127460638b3d09f911fe262847e8183030452042818d4a1752062ca690502299c1138311121a031453048f1884616ac03180968b5722cc2d54649818a29820dfc94f068612f42d5409f844e0cf45308001018a243204bc9d114c10236533828f09aa025c5308477019e045c3244087811a021c03d408b813e022c03d413b80c213544dc89af02760a340df4819864e2d0a0f5c15f03d5191e4e884d5019e018408b88f0818b031427c44cf81ca2994395892687d70a3c32343e7876a05f2140c2810b2a29a2140c28114c10f864ed82b305ee2c7a140ca690142028c11582270432033c4928a5309f2243414086a50ba90a060008a4d0e560c8c3c182a306220a0440c89db0b1a2cac4a787ad16be133c1f083e707d628d240cca4d0e562f343b08b2f103213644e98a9f099e0f8409d4a5394d2089c11580cf09f2243453280a3043e08641918a5314ca0eec0fb811694db2f0c09a4a558aa22bba14ac2810529294e276878307c220ea527c8ab149a13f457183430b6e2c7a215c22b0bc628ec215879b08ce266a51aca9f027528c62d38a3a818f031c4fe4a23991a2fcc4e58ba4942f2954535484f963a213a4dbca6d14c9266619e899a822b038c2448b2900da04545e4497789da27e2274ca671bc214e4274496b8b022d4c5bf4963856a15bc14e8a6b085e28644a0893596a62e1a3b1c933071911fe270847e877b0a8c1de406580f201920f9c3190ec5055e12485a880f70554548815680ab015403d81f28d0b1cac51141a5834a12fa2acc9410d090d5e2ac800306ad0da614e837506d124b60f380d9056924a64568aea921322ac57546859436140216dc2db05b21a143ad48f1894e0802342c0df0d0923be1638b0491d70b1c30942cd88da0b34332468585621a145db48e586422d0a444c89111111e963d287a30a0122e626c8a1911ca0c6453342bf857e298242ac24f0492266430a40af94ce0c3c0574841958a07c241fc49910f920f655785391c25209e111868e811f01b404746079282181a3f1ca2f0fb1115e41784568fb322ac4a08bfe840329ac15a858104011ee607280e30cb51e1653081050fa61dda36ec94d068615b42c5422182ee04bc06880cf044229aa283c5070db91dee2cd83608edb12244db4757985a215236ec3b706a51a0653080cb02b62a22332c103122d111e2238a608c5f15142bb8a648bfb024c5108c788bf72cdc530458d8e561632292c5250759177619188268b631cac58445998316) (q (ReplayFast.packedGroup 6 0x4565348223005629ac4a08a4d015a2994071805b016a08ac113821f17aa03dc2c8879f022a24cc4a08a4d01c601d430b80cd17bd0456239826b11562bfc533820303f224340ea8b2303ce1264244811484d72994071895303e213bc4ff425981c615cc066847b01e5088e04e8a6883f31dac53141df8f5a00ca070c0e10d2629820e7c90d00022e142b582b2830f09c43ab403794c600da056ca690bc600ac535872b145e061c04e821f0456200449980ad0ec615cc3e485bb0f72053c2448a4d0fe9070e4c5898f0a0506de3fc8756815b249c07285e309320334056838c830f29a40158a6b0456087c2f1809d10021d8c2b980e308f6105c0a7413b8f5a16c202dc05b14ca16ec3e4813b0e5608a209dc05b145e299205cc57301be125c0a7405b80b600ac2978a6a80b702d4115805b030e298202dc02b14d6250452681f90bc6089c11680b514d2027405180a105ea08ac10f8219121a000402d8941149a1eb43908423143615642d8878b128a070c196405b817204a409786a30e622ec45bd81d5046e298402d8a6b1282038c45c84e312a625140db86ab00ae299c1488a8b0a4d016e280890909b2299c1818b2300b6057c3b681ce8173000453482f5017225045268763145e1cac2b687d9103212f453384d7033a154a05cc1df14c202e43b6875b024a199205cc2231282293407180b903aa1e8c3528417097a2c8409d89fe8447073c3d185d509f9073e53080e3039e105c09d41cf94c2250452680e305ea08043ec815f004e299c29e81b70a56073c43a413b89de13c409d81f0840325043ec881914ce2c8c612805a83f3178c11380b514d2028c17a802b14d608ac10f821901a21974111865104b227f448681df145e1cac3e488e683bf000452681df0f461a9419e83e1097a16ac53384d71705077e5348a4d03aa077c244841683bf27f44a08a4d01c6009c0ef8a6711562864279820103e207e414b805703cd080652686b916422b520efc30316462e4a0eac82905b22c920e7ca4d0f461a8c352854c836f138c549416b949a2c9209dc0571515037606e87aa824f09fc14940c18aa2114205ac0b5013a29a205ac12712a2293405a84d90a021ccc39887a514d200ac53589af170a2b344cd40b594d2049c52680c112a200ac535822b044e087c2f18219104a02d40e7806302761e7c3d186a30d4a16ac25e82b30e1a27fc0b58acd14ca23d447c82f101c6033430a413b805629ac4d7882514d229344a88acd1335049e0938a688193006c00c8a6101921d946024127814602843b4411d980a057c53041158f3e1e8434140b594d2028c050876914d2027403f890d0002254401585e3159a29ac5268933135e20943fa87d50bd627243cf87a5067a09f405a411193721e32060c721018103362b984990dc6053a063c68b16161a3a062c6c10a8a1b0a060c02b14d2293405080a314d61da42ac40b58b6e186a04fc8c7075900ae01583c70792243453440978b6a0cf2033cbd10d8501961da829880a713bc258403b83ce07ea010c0cd00420ac2018ca6108ee29843be8777091600c43e940378d2a1dac08e40338b420d82015ca4d14d200ac01986a50ba900ce01980cf14c100ce0888a6701420314414822b044e178c10c80330222299c062839507320284414822b044e087c10c81590846135404f8649121a1d6c05a8b25069e298404685828067025c0ef84d500c624343ad81d5000204ec27e88f1037e2662015ca69013203141cb8399014200841158227043e178c10c805314ce00cc3cc87ad14c2033c2ca80c1018e26e44d78117026a00dc01d8067024e16fc27780650cf213e41cb80a1004208ac10c890d13f202d402b802a818f02641138a61019e1ec43d487990f362494062839701420084414821f0bc6031c2a885ef0be610ac4a7834313b6174c35d8114818f0864113822b018a028404c80c10b2a24941cb80211052087c2f1884d1022031c2ce88bb11961b7450040c78bfe18a409385bf1336269454a8277018e28e2019ca69014203141158219018229845348227018a02840678033113613e2019cd8f14d202645f983d1013a272c60386e11622024c66a8033198e27944cf854b158226ac2ca8ed70bc6014c533892508c6377c113822d1bea028470f80c50456087c10c8da30cc20a040db869d133906de1e886e10126002c5888cd50dd6331c4f286f50df631e464682db118e3aac1d68d970aea023448c411181320314414822b0bc6086413581110cd606dc39085a7084626e422681bf013e266a088c09904d60b2c05080c5105208ac113821f0bc608643cd87ad14c2033c0ef890d0eb6000405a8b25050208045308a9f182610042c189cd086e1d9408842cb81420314414822b044e178c10c81df121a1d6c0008281040213f40e780630b5629b40df833d174509ae0678a60840313642638a4e83bf29445f580c7099d049e36e8127115e174c597811580ea29942c3897681830b241718b56811b057c088403380a6299c53480990bc6249404e87971bbe089c1168df517e60f4437080930016272c6038b1119aa1bac0508e1f018a08ac10c81b702b2169c50f8a6118f2267c6468bc3019e0b6c4638cd10fa600cc27c8a6d1d56059c28b815f02b6363c44d890d137214dc5f186f51b46000456086610bea1bec4d588710b2a) (ReplayFast.packedGroup 6 0x8ac10f80670056105c535406780ce1f2439589410b6a0784587857310d621dc3138629029e2c5433d87b880cf0cf44d785ea803f178c1138a69013a00ac535822b043e007a026ca69013a178c113802b14d608ac10f801f009a002415485e3044e08b4526802b14d625044e98a690142028c395812500ce00ac20b8a6a80cf109403380df1dae0ac4000808b0b6a174c08a8a6681170cf44d785ea80cf00ac53585e3006e2eb4534809d0f92246c10f822b00120aa40268563024a298404581dd0602257c64685fd00162fcc1e88b1119aa1bac6038a2319a2059c63c88c717a614dc560841b0e5602840518a4d12823aac10c8633084a039406f80e30562336c0008bfb00ce005400b815f0bf614f40688573004a2dec30a86910b6a26e42c2899880cf028405182b11b4600ac53589411d0a00dc737822d147a0e5c70f878301da019c4f98daf0dee0e1408881cf14cd022e1da8497011607ac51e404d949a254400482a9005629ac1158227043e178c10c8a690146028404e8769003e1cac09287c914c2209406a8b250d461a9405682b30002098c494890d13a62854533807f010201340308b54809b105c0aa80a9084e01343b240ad8b6a21dc30a404d81e2257200fca650b52038c03a88250151002610f822b015a07e40048a65044e16a4026801f04aa01d4071802b14d6178c41280a9949a035459280cd0f3e185200fcae9003e11ea004c037175a2fcc1e886e1012607e45888cd514d202746038a2319a2059c0568acd18f2323453088c717a614dc56081fb1356002c375841b005629ac05180a10ed23a14737822d0456087c2f18e1f14c2231c63c8125149a3b5c75587c91236301c4e58c8d12a20c2420b882501aa2c9435186a5001207740d0866106021be40548633076a07ac43d82010c2902a66d18daf1b8a1bfc0548d97013e19d430386c314521b04570875f19b5080603a85b50a460acc245871314cd07ee41285e3005629ac0568a69159a26bc1848d8f149a1f2404e891b12a208b4115821f01aa2c9435186a503f629343e4872b0b6a2c3c30a86270c52033407280e303420aaa0fdc2b300021c4c3f9890d14ce020458980cd04f218644428009090a09f43fd41f9815a07e41ee83db121a29a20fcc1f9013a29a20fcc1f9149a1a740568951005629ac113821f0bc61f2c4e7857109ca17ac41788310ea6186403a89ad134e13f431481fb09be16a20fdc6b504fa281a0fcc0ad159a29a20efc7b1148e1ffa0eec17b17b5027e6468a6118f2027a0ecc59103bd075616983e6839f29ac50c8b86836f214c5af411589c22a3a06ec0d107be2cc434740ad94d202b406e868914c903760568a61014208ac11380dd1136037c08a40dd836e299c05685e3013a1f2448d802b14d603744d78a61045a089c1f38a73104a0a0439381cf00022ae414482b310d2292a0e7c7af121906de0158a6b0bc602743e4891b01ba26bc50c88a70be904961878321064a06dc53340dd94c2028c0158a6b044e04940e7832106460c940db80dc839f02b4113822d006e0af453083b5045608641cd839f074e073c0158a6b015a00dc09282bd076a25045268a190e560a9c24b8b5f16920dbc5b081890ac5073e53280dd121a03dc55c829f05ce0ba454e86910eca0e0c5b084eb02c106de52686ee81bb0374532418981e20bf2092c0ad045a0ed4533830f15ed04560618694815b00ac53585e3044e29a404e8941149a08ac10f8a61015a049424c89c313920334349890d077a22945328853022a2d7a092c825005629ac056822b043e241c43e8573029e122420b411584fa290a088c0a1014602d448640f78142028c48682c906460762070c1fb04062992056c02b14d625040728a69013a298405080a3006e08ac10f821901c6036406f890d064602b42ee80b514ce286417682eb01c215ea056ca650f9200242f1891b054600043958a6b1282293407b8a650f92246c53589af104a0a040568a6b135e29943e4894102f6062439382b3050a07744ef84b9161e12b45b140ad890a02b207bc9af104a0a04184852f0fae20ec07b8a650f921d5424284b90e4e233a07bc8850eae15cc148853d0f06057c1cb8a3c81c3034409940b585061772056c1b71239016e06f8155024a1a52023ca6501c6009c4a2895300ae24b201bc223149a02b4532805b005629ac1158227043e178c49980370f3a1e8c399873101ee16140028807022201d402380370e621ccc53480ad14ca02d4115822701c2073a023c47314ca080c0718259008e20fc0f3411189ca096427b4037844624cc534802b14d6250452680ad14ca038c05a822d0456089c10f8115000a07e408a8005044624cc0158a6b149a02b41158227043e178c45988b1067a075403a84e5006e1f345308075000a24cc4a08a6501c6044424c89c3019a26ec30e876504fa015c4a28500822325045ef4037844624cc2f1821f044e08ac0158a6b015a045400281d500ea139445888b3067a2cb40c1817f14d2293453280e300b602d410c87a716b613dc01b84fb14c215cc066856d04b22434405868708f60fe44148111040107e6135807509ca07e4278805703ce298413b87650f3e14f42b984f684ef12645ef41f993fe22e450541d5916222cc19e8941149a29940718473040615e42978a610eca079c29e88750a55))))) (q (q (q (ReplayFast.packedGroup 6 0x1da207bc0a5004a03dc05288ad115e0cf453089fb13ea2cac09189b910ea17ac2368abf08ce29ac453852f043e2a6c0c881d30f921bf2091c12314c206943328a6905c22a520d2c825115a22bc4fa80a5067a29a4592859514d5048e2878a6881ef178c052c12314c22cac4558aff014a29a42ca80f6814b29a42878a9b02022414580824f014a2494532867f104a1654489412394c2040409182e114d2143c5958829120a2b7c5808a65014a028412782c9124a19fc2ca8912824729a44ed88af0b0a048c534859515fe22ac4568b2b13ea29844ed81a5115e16140d880f6824724942a88aef0b2a29aa07bc10109c229a4287823503220ff45808195178a230425f8253121a03dc26184c105460dfc148897f180a048c238848303b60b2c21f82e5095d0b2e530810113da04dc1298160836329a40d8809914d106c605081b1032a0b220d8c5e7124a154456b859514d6229c3fe89af164a12140d888508403037c2f441a58596276c5308b2b115e22b457f8a69034a0434287824f1601069653481a5153615b453285e7126216541ea850f040211b4332420193620b720d2c3d509c20aec287882905b20b1c0d289250aa2080216ec925122508e6492855104710b2e5308a6902022412157c88d0c6a1a5a155ca6706ea29ba14fca67061e10b214cca250b8907462ab81d10bed0a5e53088c6811f080c1bc808e8527064c0c2894914c90a164c5897d13260b1c22c844d14321ff42288a610abe2bf45c8427f89260d4a13ec291050e03a2099c2e705d204ca13cc0e9170909de53287cf0cd20efa007c011001e243211fc72f17b10176533805d0aa9012e269823f0746012a136c2c70a16116a135c93916f9096e1ea850d0459096644c83d3056108b60c88114845724f42ff42298c4e1ecc518422394ca1224023421986fa144c183421189160ad414e836e840f1e041038a64822b0c4c08a4209874229a2100c4c7099229ac4d78c1914cd0516517814483f7040c5d98467128229aa0fcc9410bd507de4f2854083c326bc3f9854883bb18a4497861c83a729941ea8046832f122c22a82b4810f29840438a8c819b1ea43d88a76812f15444fb4053949a014c0128a61044e1ebc4868a6880a729a401b82a7005629ac00489390456089c10c821f045a0b3c18f839b1256009455c89410a5e125c344809714ca13bc0db84e110a6014c5308607143207ac3198a6716460ccc15a81d306d9025e24b8291054e24e45b080cd012e0bf4431819681d328fc53540478ca62c840748046832b0f740ca41d78dee1be43738dae83530f44320414f8f5a169c51283f28223223c44682af0a9e1d52078c8d50aee0382076c825106903ae1dc8a6881c312145fa88e881bb247c5fe40d38b4a22442ab884e819b034c075836e818f06ac0d481328177325408f40ad8bbe292c159407f818e29aa03ec02711ee055203ccce919fd00a66d186610c750096012809d14d100960128ae50056105c5354025806e2eb45f983d10dc2024c00589cb180e2c4466a86eb12a23a1400489391bea00ac7378a6b045a08ac10f85e3125e24dc53480a301422b343b48eab1dae29344cf8cd102ce0094277885309b6139c203841d09da06dc472826d0b7e3a645d48a0d1582106c014869d18522f9c2f5402994ce298470f8a6902aa027c219877713e613a41cd834d05ba363a012c03712a200245348acd005629ac05080a30ed229345308937125e2be449c822b044e087c2f18219004a02ec20f829d121a0b8403f8029149a1f2c34e82090c0a17ac41788310e6626e44e283910f5207dc4f0867b01d900a631985fb0c9a0494395807916aa2804503807d03ae140c35289db14ce0de41b5807516060c2407885b8804b00ac535852f043e08ac01b8009127229a40508acd01461da44a8802b14d6293453080dd175a2fcc1e886e10126272c6038b1119aa267c668816718f23b5c7558e1f00161bac0668e851cde08b410c8c8d118e2f4c29b8ac10836038400181eb004e057c1808da301ca038c040853d015a2994486832313f200a4012872b00022df403a8db70d2214b449586fb137217ac19e858f14ce0e8453986010ee2027a070c03712a200245348acd005629ac051821f045624bc57c80cd1272089c2f1811106460c3c092808114ce03842138a5d039d04465358a4d14c218cc1b2836f16c228f403a848b056a109c53380ad000a0394071861f097229943138591095a1cac12f82290cf6171a078c9c309bd01f602b807d06d503b65068a0681bb254441483990042273c0408633004e28f421340cd92a200240158a6b044e087c2f18a69013a2b34526862315f202b433f82f70c3d02b63cf89af0bd502a674c8b070816009a04bc63314c1022e0f18a5680cf03745354009949a00ac535894100121a744e68bde80b70ecc1b98a9c809b0c3c108401f998e151429d400994d2178c00482a9003e2b341028a65013a1f2448d80a1014612240158a6b045a08ac113821f009a299c1878a6100b6007c5668a610456089c54a80df0d25016e3328941149a26e4236882500b60ac40008a8505221d5c42d885d17be025c30a404d94c200ac5358227045a2b3450c822b009a2a5406f8692809b29ac3328941137211b42c485f504b62e1a00fca69013a007c004804d04c629340158a6b1282) (q (ReplayFast.packedGroup 6 0x57c295853c802f017c07184ed14c22934080824902b201f424c8073104a29a418784b5002e2ac4552895107761d9406d8a61047a023200bc681015a298400b802f010902b615a858109160a7414682b9015a0dba026c04d015b224c5bb40558c56290c02a408594c21d94067864a80fb12bc44f407380e629ac0b58a6714d61a8c35289db08a501ce5308a6700be13b40718721149a29a40ac8101049202b403a806d0b1e0214456833d00e610e4219849900f901ce63c805f02b232345338a69029e02b40398c0717e6272c53088c70f5a1c84080824900da021412c8cdd018a01d42c788ad067a003c76b8a21068a0b940d48c1502ce002c3758bd30672106c70f8ddf1bea074c5f0816b01d5074e530876518210216533805f09da038c59c807d010a0a4428d40ad8f5a092453384ed01c602b412c8840815b29341248a6709da038c0e9894d015a21020e9ca670b2a2b9a0a7c09914d102b63d684d70b61017e02980ad00bd03ae535843b1ce2368c7558324815b25040158a6a80bf299433a8cdb18f2288400586ed14c2231c6d18a4d1d5637d40a78a671bc214e40568d8f104a19843ea81b1191a0d1417280470dea1bec299870714d20c3c70f805f14d2053c28784e114ce06440128a9280bf3b5c02f87c90bae209425987ad096a293430389af0fea03ac5148a2d127618645df88610b6a1d5c3f985b080bf29ac738843b157a25e453e8adb1c2e38045e38b89119a339460a81a9179608d426a80cf17e6301c1d2805f05560982075ca69061e0404075825103a509860808765095a022a0e9cb79082e078c26340ad94c208d42678a4d0e4229943e48b5b14d21a9435185d7029e299c10484b509b212c45358a1b03a6181c16189390ea602b430c826504c2098c31488850cf61a2c3fd82710ea10b0e0a78a67041229a4530830f16fa0b0c012890d044e037c3d544b194c2040425844d9813a29a2267c14f14c2299c534830f099e24e400444cf94d208245be82c3032a2432192c1d71106124c2998710829f1eb45328721149a287c3e48b5b0bae09640fb86a5179a16c45348721149a287c1928b5f1006137c3518585029e133c3db82a90ea2136226fc59514d513663ba840c864b0c841928a1489af22bc2cf44cf8d462f02263c8250e42293450d89410106105c5af8633042113166cc8dab03e912e633086cc896b2be40044139861e0ee409c44b194ce0a3c1878031069912be14e8437084d12b65da895a840f33cc1038cf0894305e40bd80fa892719845e344879b1e2d743218328877f0efc557447f94ce378429c8b9488f72e5c2d641f9949a07e2239ce991d3625b418089730c590f063b983c088e3111c41b440190e621ec4d141c798f210020e0c1c70381116e4af879484db040c13644598b3617320eac1d514d11156579882083b3060c0ec44518bc61e9a170c2e111350ce619c867511990ce660a833887570b4c1d5416b904a05aa14cc2b712160a62226c2c30f11111e6cb843e814b13b4052409585a6025221fc2f106590d1e533828f098a0d1a1fcc82307f110e64a8844b137217aa219c9b909410d5e1ab8e78886315145ba442b998e0daa212c7ad0ef5107e0238cc713c910763ad8478882b046448b441192560e842be41c183822142200cc210b590c5618a8b7287ff272c16e43fb891210c21fcc7f30e3d0f86492869a8723301c35b839087bf2984081846d0f190f4674c89731d3509b6236826c877f37d436243bd897a1c321d9c8b113a90c7e10a83ad063d0cb65e3832d075b1b9c6d543998aa20cd21cbca67115e27c21cac2d30922184a01ec03d174d0e4663c82da871b2f944f643858c3e1fb450443838abe12a216cc2d9023e284456181a886ff298423b813686db2e5c0b48b9886d72fdc5ba82e7069f15141a74357955e0d5c7094353980e272c33643519732260416e415182022412032c15f02b6019202cc48700b103660d48b98808305540a880d90082122a1a7ccdb17310d261ff8ad307f50ce65328cdd0a8a0cde67288cc866b2d3c5334197832e047c5088ac317950c7618e8a66865f0b6c60a88c718ed0c763fe8a250822114a0a4c6e90291069600582e50dd6011c0d240f781ee0c72196cdc716890ca66e38b46863f371c37f42f79b8a2d1a0ebc9f303ad0bc64f98db085db26ac0eb42eb935636c2174ccfd15810b9e67e8bfc8127024c66942e581263352005c09300150b8e22386bc85bb111c35f42db888e334216cc3d10cdd06b61e886e0832f06b433740b5832e299a008c0110169031620a80c48597040c16d4259915a1632110c10b04b102360468a60825304a411042bb8e5a2ec2157c90d14d10a6649182ae85270a64533423f83220a4a098c1311251088e1288854843f0f142cc420182f215a207fc0ff040107de457823e8163093c03a80b10c3d076e28a8a6883a729341a441498dd605220d8c825139d06962a08b6c829307dc5b64123939a173a07bc1ad0dc102960718336808f299466d867500f1003e052821f01ee276c4f480f713b60aec05288ad115e0cbc2ef833d14c227d453488ab008e003c091404794c2040407b89db0576029445688af065e16142ef833d13ea29a44558191001e2994023822309320522007c7c90d0a02740078009127217bc5df819500ea0ca2091c4bb136e) (ReplayFast.packedGroup 6 0x4f2101c1db086d07f627681850492038c10181fc8a1b0e84607407b8fce0ada032c06500f513662eb86a5067a13f426c434f998e2fdc1a7450b813a29a2283c093046513ee7428348847b00fc1a4874d047901761d0805c82eb05d441b43ed87da1b4a13bc72d04ed12565f98c0709290d4e5f9835289f329ac26a85e489ef14e42788a6686db331c4628be109e20db217acbc705e913d60fb8bec8777298423b83ba89e3081c5518a5a89d727a43bc82b289d30bdc26f42218142028c11042599bd2096200dc82500350d3e466834f05d113966fa8de91bfa2acc55688c517c21b440b4844c89bf37d402a825705c50cee2ec833a89b316742d544d795b637d45ca8260877706340c780ef146e0ac2130ce7b04d2013422e83ba84b310ec369825915b616541308673057109866fa804d0da22af45568260899f29ac2ca8418898f39e4134843904220df44df81e2844303bc11044b98996252225acaa914d112c670f8a6914d610ec7388595078d12be74282e2895b027453444a7904a244a1f5ca6b1ce210ec1f543ff97e60ffa24ec8cd13ae2334174857709ea2e62035ca69061e01aa24ac9cb07d9124e73d82691d0a10e43104483945a1ad223cccc7052e0c045cc862f172d11ce73d82690775119655982ba88b72acc15d881f1cde10ec16142bb9cf209a421c835705750c961388324889f0c6c63c811e889b368c25c44399d0a1cea16dce850d4e0b6a1ddce8507750f860f68e9f07c110c61388740863710c4219405d94ce0c6c02e44379c3e0b8a15cc70915662af4130425b9b2e37d402680550a72096c6fe8abd15b60ae221ac539032d10ce66d8ce514ca2dd45f4836a885328bc40e42b98f7a2acc06bcea31cf23a3406b42659d1a0c1c75282b881af099406b40c58202094431980c4884b144423c4421884627a41a143499bea14e41a444199d0a29ac738843b05b5030e49980c28713220c1c443f39b46363c5c4806d078d0fae73c8ea311b207b41f0c64503c608621e4cea31cf207b4746837d1d3e19140f143c79b2e013402a82e2878322fc4b143498e0e0d221b8cdfd1466113c1f782da834b19846d18a2105b2069437d853305ca011c2a080730e122af46c78bcb19b62994197894300da37a45198adb0f7a1cec14b821118420df436381e30da618f4559836991863a920b9c21106d105b664f8ca102e605a40b6837087771cec28e417582ea0be42e040bb81760b621d6c7c30fa229da1d2c6451d3e0a34464889c871708dc35842238ada088a17bc66105ed0e26330821486e30e241c58a7486af3a147518ea51d323a6c4648e8d088a0d5a1a4cabd06910dbe29c83298e1228cc1f78328864b0844192436985720c1a0cbc70914660b8a05dc9810175036e0cb898101b50b0e39d82c284c339e4138826111c20aee10882ba869320dc19443458876099219bcda30cc21bea05ecd8f017908f612b8dfd157a08f4194c71515b608443de8325860e3a8c15c42f5906e0b8e55e8adb05b71c543de82c384223a8c15dc37d057318f40f142ab9c261082146c7431d4109c6298873684d314c4749426594fa1cda130ca7d1d2509667018e1884af3804385423d9c023862005c00b0dd908ce00586ea84233b5c36a41ed9dae1b6a0f1ced70dad004e22d8a6a8023004c008408d89d602320ecc3eb14cd074e04e8a6882ab0f04532414f87c2299a09cc177057504c618b844c825b0d24535411f81ee0b8a025c46b0095043e096813081ef0b6416d408f8786122404740eb88ce1d6c33240db81ee047a036cd8f00d9032e5ae8de88187222441a40bd9b2e00a46f440ad83320f245a8405f94ca336c33a8336800b0014534805f07ae0f64486406b94d20b1c1d0826b0011017e0028a610912017c23688eb14d1017e02f8005165229a45308227121a030c05e405f975a00140568a6500a626bc50d85e30056017c3d68941149a209403585030b6226242cd842507e618942c882690f2903160f18138815b00ac535408f88ca23aa046c2570a0d02161e184ed053a10dc1fd407d92da0f441b8847280e7363c6d186610e1d01b66cb802880d71fcc4ab8823090a1d5a02fc5d70302076202acdf50e9e00fc700404d9bea1c2c3838e010a72377c223403f85ee0eb4194402f864229a200ec96d07a229da00dc69d139a03ca00cce991d3625b4464887f060225d44b9893b06f2159c3a8806b0a45005e6d1888309250016029807300be13b407184b514c205642eb8a6902020924187800500e629a4187805f0bae092427680e3096a005c00a801900da0de409c8523127201540474017802e017c07184ed14c21eb408085d70492056403e8499096a209453480730036254436e83bb084a188c00e8a610f5a040402f85d70492056425a807314d2005c00d895107761d9429e86dd0582038c276807d09061254046802f007e043c026823314c1013602682a30441013621a849c803b160415a8b59085100165358a1b128226bc20b8155004e18cc3bb8139000a01b4291893900aa023a002ca6b04221d9449c8005053a0da421380750886185c5b3868c8037038c2768a6100fa105c24c8825149a2a944d1802f0b02007400d829d06ea0a3402682b8803b126453084ed0eca0ad429e82f50196129c0f6864b078e0f2420c8881003a24e45c0402f94c2))) (q (ReplayFast.packedGroup 6 0x298470f8e6f1bea018c4a885730a7207446f08d071b1e2fcc0d68c8d01760b9411983e3008e150417685330e0e2af45328a6b0c0e3a14277871d14d20c3c50d88c7020202741a98c151286111c41b834915b63a6474d87bd0816111420484050872084418381e30c7a3a947468e7916d601b41da8b9f02a62cd219cca6b17de195c4ed406581c613b403241d19a0e363c5f981ad191a02ec172823307c6018c2b98a6b1c3e29a450d8e6f0b4e24945f787fd0cae298463c88c70352027460a8c0717a6059c4e583390b2e0bb46cb82f1063e15d45328cdd138218fc12085d9090e07443ef830109f515d64928a1503ee07be0f789da8ae729ac50d8a6708a6169c4928bef115e195c5c2856f87322bba22cc84b171d0cc653589af08c6252c15b8795130609bc4b4896f0cae1164565407b866201ea2b5c57113d220944d787cf0e3623fc3f988790eae216446d84848a370c34091407b94ce146c2d389250fee01ea0c3ca6b0f2a0adc3fc81868ad326bc2b04475874608ec23a406380c629a221ec423104a27a421e88090c9d158e5f98deb0b5a2e5c63c82dc867705e419d4039926615c401c880f0677060c19d4033911612142c880328ac324cc24280e10eae2bcc3fc88210b22159c2ec861c829f109405082ca80c716545358063029e143c08a83dd07b624320a7ca670b4e053a2a1cdf50a72150a2aac09d09e9140e19e85028aa71dcc615454f8f8203fc486454d887639ba031c0630a1e29a22a5ccf119e619c4078878710351526352882d133514f6369883c8a6f14e451945278a721c22170c9250ffa26bc3f585ed0ead053e533800f029d07be5c28a54838b19fc5ee40638792298411a806314d22f1408a406394ce24940078a19029e07bc03188b7094d054e0af804302a507060bd817f038a164c49c81c10ac22e3c3f982e1056513f616983b108df15fc1d540ab88de0fc40558a7489eb272c6038bf3199e036a274cc7901ee331c227809e89b31bcc4864171899612f40b844cf9d323a6c1e8896d119225d41d6840c896b2fcc603835306a10bae175832c891f298411a80cf134203bc05082b0879329ac379802914d203bc48643c78de624321b7ca6b01de1bcc486408d891e023207dc53f0e0e03ea17ac7bd079103ee7388a6b087603ec17a436b94c2061411a811d173502d653384d505620c5414a80b480bb299c147805c86b3366426284e8857310ec15c4281967611320ecca6703b20d6428641bf949a0a042eb8add09b213f42f586dd0b3a06fa12cca6114d20f0c28886f3014203aa014ca6b005600a20a2c14514c900a625a8bf3035a331c2838d8f1a0e0f8c5348a6102a2336c0498a6b005208d4080853100f215041768e1f139610ec738809d0a56301c75580db199e33945ba8d9705e20c7c12c8bf3035a331c2838d8f1a0e0f8c5348a6102a2336c0498a6b005208d4080853100f2150417689cb013a301c06d8ccf19ca2dd46cb82f1063e14ac7558e1f14ca231c7388673171632341a98b99172e28742438709157a31e424a8deb14662b6c26742598b2a31e416e8b97143a3a141e34197899614d427a402994d229845358a671bc200a45f981ad198e141c6c78d0707c61bcc4e58e71012602742958c0701b627942a082ed0a66065c6f08bf3035a331c2838d8f1a0e0f8c04989cb14d2298404e8c0701b627942a082ed0a66333c535852b02a229944638029171632341a9836b1bc2341c66389e50a82363c2238eab14ce29ac3798a691d0a387c535843b1ce2165429680bc832f16547558a690876387c2968e850a4d02f605e836e80532fcc0d68cc70a0e363c68383e314d2272c535843b1ce2024c0ed802914c2054411a8101013a336c6038e1f01b6333c4f28ce50a820bb42958eab0a622dd46cb82f1063e14dc5f981ad198e141c6c78d0707c6024c4e58a6903b6298404e8c0701b627942a082ed02a2336c6678ce514d600a411a81010a622dd46cb82f1063e14ac7558e1f14ca231c7388b8b04b22fcc0d68cc70a0e363c68383e30126272c53481db14c2027460380db13ca150417688c7199e05445328b8b191a19b41b58d9705e20c7c014867314d614ac7558cdb0de631e445a8a1d090e065a12ccc8d1bbe19b42238b9918f22e5c24a8a1d04b114de2ca8c7905ba2e5c50e8e85078d14c606782070c5e14920cbce1f14d610ec73885950a5a16b46f58e85032d14ae3798a95084900a60ed8bf3035a331c2838d8f1a0e0f8c53586f314d2272c738809314ce378426a852b180e036c4f2854105da14cc0148df50b2a14e43838a61001a107470f8eab157a14b4039883715b61062296c7c1121900a66f08bf3035a331c2838d8f1a0e0f8c04989cb0a56301c06d89e50a820bb42998ccf14d22984463815114ca2e2c646835306d6111c5358a690de6076c53384d5001a10747558d8f1a0e231c663836b1b2e387c6f0843b1ce23a1429884351bd214b401442b99ce20ae453545318b2a29aa296c7c1121914ae04e8a68839b249452688af115a0cf42f58343104a073428f452780e60d22268cb6f049e1342292c925104a17d42428bb5122a058c3fb884500ee0ada28ec5d70a3901de31280768a4318943f0451d8f9219fa1cec603121901de2b38076815702ac1ce834c8a2f3a14101443785221d5a09ec2350202) (q (ReplayFast.packedGroup 6 0x1c0405c8a6b124a212448885d9006502e66f086d10b5a308463c407d99b629941df81c680bf19fc00c405b94d6286c5f786570ae9008e70f8d8f1a0e2fcc0d68c8d017629a404e89cb180e0d4c19789431b2e0b9402385410026368c5c4806d00aa2b6c7378df50cc2299433a8cdb00160f8c17682150ae614e43838abd14c2231c011840b1bc215da011c06314d202744e58c070ae614e40098c8d1c3e39bc6838bf303a2378474281a518f1004e5358a650e3a286c4d78941002628bc2dd804100c629ac534894114ca1c740098a1b159e22cc08d85010a2a02742dd800715fe28bc4d7802300b61764050805f030e18940e088ed07ce093c52180b911350106532817b03021dc41c58794802729ac5348021128215cc4d7811b14ca286c18783b5008214441698491072a07541d885d9127e298446082a709f6004c21784db09ce15fa020ca6b00c629a44a0807d0a2a1414284804080fb018c5358a69004225042b985391bea2fcc683809d14c2231c60389cb035a323405d8353065e250c11b88371b1e299433a8cdb00160f8c17280470a820bb46cb82f1063e149c755807d0a2e0f9c16787af121901f61538eab14d20ed453589410ae60c3c532871d1c3e286c683860716be251c5cf898706ea0dec0b4807515da01f208dc10114c100865348aa9004101065328a6b0c0e286c38e850109de285457f8573135e3aac70f8a691a0e2bc45cf83b5054e125c0b6837b02ca0d9c03a807d04a217ac08d804080fb363c532867517e606b466d800b07c6323405d82e5008e15041768a6b0c0e3a1451684b31cde301c1a989cb182a250c6cb82f1063e08dc1a4887f00fa154a11bc1ad191a02ec17280470a82363c6cb82f119b629942438c2118f10086010823684bb29ac50d89af13d2255c327423794d205445304201854e125c2134021804225440318a6b143619742f0825f046e29a4532871d04ba08045178a0311e61ac2100c02112a229a4566820084bb29ac50d8a6512a219742f082370f9e0c2c5668a6b1436048c4d7869f12ae16d432742019bea341c6c7820717e606b466d800b07c6018c5358a1b0cba178412e8ca11d0a23247378eab10de15cc6f085391c3e29a46838bf3035a323405d82e5008e150417685330e0e0b8c41b84471286305404e835283d32b34534402194d22b3401041e193d223fa082c82500710086534802114c2054206eca6b135e1f7c2318a17056e2e1432b826e814f0cc42318991142d00860108a6b14ca2984517871d135e29a4080809d0b762094499856101030cec402861100bf1684311880514f20d8202dca6b135e20cc13c402380c615cc5328ad11bc2341c6c7867517e606b466d800b07c6323405d82e5008e29ac53088c714d202741a98c1500be0bb42998943088e149c6cb871d0ab2008c50e8de90a6e145a011c9cb180e341c5f98c2118f10086755806312a215cc70f8a691cde29ac6838d8f17e606b46fa8539081215e45308583013a301c4e580a70b063aac2048579104a29ac5308a6912a215cc15384ed130e01c403a830f12aa0dec4d78a1b01ba0f9c2ec80210046020402d81870b42188c2e8873f06c1037653589510ae60dec50d8589142e168431185d10e7e28ea053cda30cc2048c082869918f20b6407b82e502ce08cc37a85410df62e2410a8707157a029c4928de100e620dc56d84ed0306337467280dd00da2dac26341838ae229ac2b98a1b0f9e15ac0c185d91261060e2b88825139a29ac4d78187090a0804312884b0552098c1b385e71819029e3308da31b1e2fcc0d682d905ca08cc5358a69013a272c60380f702ce1bd437d8d070a822e2410a857100c629244d784b31c3e39bc0f08a7303061e3c0538cdd19ca2dd42ec87df04821ecc117824f03d224bc00e8e8507e5029e3e7858080b7090c15384ed130e01d4187895506ee016c1da809d000618942b2861f01621f3c053822f04761204213458b84922aaa2c4c5d9127d161e2d086231029160e5358eab081215e44a8812314d62984082882514ca1c743e78a49135e12cc50d858115e6248c0e9856b13ce20340c380770d921c144da458194d626bc53985d90cfe2d343ef41e18aae24fc0f085e68afb299438e85a10c4616bc3b9880d0ba20dec4a3457b94ca055436f89308af329a42bc815114c115e65308d071b1e2fcc0d68c8d01760b9411983e3008e15041768a6519b625442b985391bea387c5348e6f118e0274603835313960cbc4a18d9705e20c7c3838abd08163784223883715b615e453483b500c625442b985391bea341c5f981ad191a02ec17280470a82363c080809d1396301c1a9832f1286102c6f08447106e08cc1f182ed1b2e0bc418f870714ca0c3c73782a7092e145c5c780a1004202040a984071d0a080a2bcc06d0aef2dac23987010da216b46108c78880f3a6474d8407088a28f228bc2a714d20ed4737810100c615cc1878a6b0bb224fc27d83010a2d13ee38e85a10c4616bc3b987df0ba209041bd822f128e2c32205cd071b1e2fcc0d68c8d01760b9411983e3008e150417689cb180e0d4c19789431b2e0bc418f8707118e018c5328cdb14d626bc737892517de07dc068865718f22e1445a87e915de121c2af88371d0a080c583815f027910267558a6b081220940414409881229840a88a688813) (ReplayFast.packedGroup 6 0x169c11c407b807229a44a089510d122aa4055403994d22aa403e807b104a041c534809d087a00e203eca61002629a40a78a6914c20544009843b139601ec3308da31a0e363c5f981ad00c631e416c82e504660f8c37d8eab00fa39c470f80470a822e2410a8e8507e6250c07b81d3180d0206532871d0ae227a453089cd14ce169c4928a1f03ee0cd408086990cd21c64125898d02aa1bc406885251372058c1208383026d01ee5308013020e02040bd807b184e02fa03dc9e90846299c2d38925143e22ac3f881770c9e176403d417b94ca041c04087cf00c6299438e89e904ee051425e8745159d02060408a60817329a41da82a713d2309c05f8a670b4e249450f88a90bb2028c050890d127e0c8c3da897700022ae454e80750522163c2e489610c9e2962040ca6902a23a1463c8013020e018c5348a6500923aac07f809d0172341c6c78bf3035a272c60380db05ca08cc1f180470a820bb43e7871d13d237d403e8e1f01ee250c6cb82f1063e17642a7890d0af600043278080820f29a45548a61020e05445344107820e323403e806314ca1c742148a671bc206040bd8a60830329840bfce1f1ce2341c6c78bf3035a02ec172823307c6011c2a082ed0a6601cc2938abd14d2004c031809d180e0d4c4e5832f128601b46f4853715b610642958eaa82f7018c532871d020e10a45348a670a9e004a083ca691552041c530816d82a229a2083ca6100fa02ac70f8a690026027407d8eab014205b2082ce8508761c541f540fb9b1e341c5f981ad191a02ec4e58353180e0cbc4a18d9705ca011c2a08da3171201b402a8adb1ce2198411983e305da08540268abd00c61062055ca6114d2004c0558eab08ce0eac1e783cd121902ae5348d07013a363c5f981ad191a02ec172823307c6011c2a082ed118e0d4c60a89431b2e0bc418f89cb180e336c5328c791842287474284b08103299c6ef85a7124a1f9c07d407d810201f4534809d020a01f40098a61063a02ac08380be8157018c03e8081002602ac530831d07a602fa082c43d020902fe53487c1121902ae50d8a6511f62b3c4f484bc810329a4040815114c1020603e806314ca1c7450d8a2f14060c7429c84291bc2341c6c78bf3035a323405d82e504660f8c023854105da14cc534850103b602744e58353180e0cbc4a184470a4e001c66d8e1f010201f45308a69063a153c009408180da37a429b8adb08ba3a1422d86d30b5a29844638c8d1a0e2fcc6108c7880fb29a45548a610236230403e892514ce29a40098475125608d4117825314ce135406780a101460c3c07f87b5121a0a1c1a6837706e602ac38b407d94d201f40a88a6080fb01f4534817b0246298453287cf135e004c2b885d9013a24c453988a30b6a0c3400082af01fd01f603e8a6902a2298203eca6902f6341c5f981ad191a02ec1728a69013a272c6038353065e059c2a089431b1e08cc1f182ed1b2e0bc418f804d00c629946fa80130876387c7558a61118e08dc0408539106e2b6c22e8e850a9e0b0c036807d103d020641289af09661c7450d8a6708a6169c3fe8849045207dc45680bf0a32065c32b8a49010105ee009814f14c105b61658424817f15bc53340b994d207dc2968a668103299c2d387fd05261d5c4b38275055a0d5414d8a770f661d2202fca6b0846250412e81048067028c181890d00020b4413e82b2804325041fc851a802729a4009815114c1004e535894100c60084532871d145e29ac50d8a03116622c400981e114c900865348aa9002629a4010809d104a29ac53287cf128223ec4d7871d143627a402d818309de20341ad81870eae05fc3f985d903c216d4206402194d202740098a6b14ca29a43e789e900b6250415383b50ae60c3c50d802103aa176449f88250afa285a010ca6b0026250401086a102450086535801314c2299453487cf076a25042b982a7061e27a402d857d135e008450d803314d626bc539405b94d625044d78a651436255c32785b5114500ce41283e70bb202840c3889b000618942b280bf09160e12011ca6b104a020a009ca6b1282018c532801314d6046c38e8a691436140428a809d126629942dd871d145e29ac50d89af104a01040408568802729ac4a08a691552387c7378df5002619846838d8f14ca19d45f981ad19b6002c1f18c8d01760b94023854105da368c5c4821500c615cc29c8707157a29a404e8c0706a6272c19789431b2e01b402a8adb0172387c6c78d0717e606b464680bb14d202744e58c0706a60cbc4a18d9705ca011c2a080131b462e24036805515b615cc29c8df51cde29844638023149201f473c8e850065008e0318a6914d6027453080231d56004c6838bf3035a323405d89cb180e0d4c197894300da15cc18784b30cc2363c532867519b6002c1f182e5008e15041768da31712085470f8e6f0c0e28b4742805b1bc237a41e5825b049e176402f41659b1e365c6d18b8900da015456d8e6f0cc2299433a8bf3035a336c00583e305da08540268abd13961ef414b843904220df40f1863d1d4a3a3473c83bf038d02e66fa8e6f14d623244378e850e2a2dac17a403380c6298446389cb1cde19846838d8f14ca19d45f981ad19b6002c1f180bb05ca011c2a082ed1b462e2410a8707157a29ac3de84391d1a3a940f6837d03c6191474f828d07a2)))) (q (q (ReplayFast.packedGroup 6 0xaca042cadb08ba37d43de82970e76176c1088b5d010a0df203ec05500b1019e742852b103e39bc06b405995b62dac05e40478a7a1b4c15d403d86f62bc2009ca69002608d41e4810102a227b4127825100ce00f43308d071b1e2fcc0d68013198e141c1f18da30df6024c11a8a69020227b412884f502ce15045c4821502a2336c67289cb180e093c5328e851c3e0f2402c85110a5617640518acd1cde19fc4d787af104a24341918a950f0607ec02382910eae222c448848515061fec5ba8a19142601b4533856304b629244ee89e302221fbc41386b280b300f43308d071b1e2fcc0d68013198e141c1f18da30df6024c11a8a69020227b412884f502ce15045c482151396301c0a88cdb1d0a387c1e48063104a01f4646808318f2076c5c682dd0866365c036804d00aa0cac02c407d807a209400983c9135e018c4a08eab1bea19846838d8f17e606b4663850707c6368c37d8093046a29a408089ed04a213d40b38541171208544e58c0702a2336c53288c71d0a387c1a984b50856365c036804d00aa2b6c22e805903b61fd40d089c90a962e5c2d683bf09260d0463c406794ca0fe454b856d099621b42dd8825126615a42ec87e480b3387c02a8adb007e3aac6fa823514d204044f68251049e05445328d070bb219fc02384df017239bc1df8b6b0a6211ea023c825049e3a6474d88c910fe0c041708975088a0054312856714ce1d4424580b1061e148a01eca69002608d41e485d9007a011c08682d30a2201244f689af1502028c566824f12ca11ac23080d1016e01f452f8243049a243415080590196299c18183b105a207fc220829100ce05ba068cd071b1e2fcc0d68013198e141c1f1809314d2011c288855502ce150417682d3021a2b344b2846b046a2a044e58c070146012473789ed007a3a1470f83c900c6323446381510462094c3d7835314ca336c21583511b2e0bc418f807b14ce3784181844709fa0ec429382130d4e2af45cb871516ba37a429b8adb0f7a3a8c0f6821903c6191474f8e8d1cf214f44d98c78819725044558a190ffa168c4af81ce80fb2e2c532407b91561ff403e882d00f5011e534809d14d20344533854f14d2054401e8a651716004c53283c9135e250401e8a69046a04044f6824f0196076c02340cb81a237846c78d0717e606b40098cc7012613d40b3854119b633944e58c8d096a0b9c223823514d204044f6824f007a2994737850707c60bb42998eab0bb23a1400983c9135e209453380631a0e004c1e48e1f1bc2363c1738d97019616ec07240cb840e23245cb80cb0869039633f856081a3004c1e48063007a29a40688013079228643fe803d1156168c49284a681a32864455892502a203fc53281f712921cb44868b8500022bbc2a884ca807b17645348013079200f416985110092034450c88a7046a29a408689ed049e14445408151038a2992068ca67061e0ec4068403d94d2027401e40d18a220b4c0868acd12ca1184235823513da0a9c1da823104a611bc26d82ee817f2b6c05ec45d0173207c16181db064902ae42f84ea807b004c05580cf054e29a41da82350792040424b80ff0146028448683230f6a226c46b829504f60fd41f88a9f056a1d9401e813e815729a40a88063017229145248a691cde341c6c78bf3035a004c663850707c6024c27a81670a820bb44e58c071d5637d42ec8e850792299405587cf017a299405587cf00260f242ec8a19114e071205eca671bc20c3c29c85330e0e19fc63c8019171a080c22784708157004c66384f519b6339453280b914d22aa47378d071b1e2fcc0d6850707c6024c0b3854105da272c7558df50bb23a1470f82350792018c6468101096a08bc173824f1b2e0bc418f804d157a02f45338de10a72111c41b8adb04061ef474c8e9b0e7625d4221821116760df45cb80aa817b0f2450c88a7038902e6534815100260f2405c8825010502e60098cc709ea336c6728a6514d22aa47378d071b1e2fcc0d6850707c6024c0b3854105da272c7558df50bb23a1470f82350792018c6468101096a08bc1738d9705e20c7c0268abd0172093c50c88a7038902e65338de10a72111c41b834915b63a6474d87bd12ea110c39d8b3b04222e5c18380ab96ba02160f1863d16d60da203ec8ab14321ff425c882b00f7250450c85a3039e229c170404788022a5a01cc4ed01c60214600803a80272984009815114d1004e00980470072299438e8825139a2ccc25989e909061f3c1a1807d0e3616d433389eb0d5e0d6c4e38aa7125e1dbc4d4875704ce205c2ab870500ed004e01c80470842011c009807b0172298203dc07b14c101f6532871d13d20d0c38d85b513d6196a03dca690072004c532871d008e27a43e78343058207dc38d85b514ce27ac32d87c101ca042c2f4890c808f2984023824914d2040458d40479a0e2fcc0d68c8d01760b94023854100f6018c03e8a6515a237840398d8f04660f8c6d186610df614cc5338013007210ec74289411ce22ccc70f8a6914c231e4463817f0352144460a8eab128602f203eca6102da29845348aa90072004c07f894100f6254470f8a69013a03ec75580eb131e0b042ea834280f729a45548039002629a44a7807b08460d0c4a685e7015629844e0854f00f902ae5308063002629a403d8a6515a2153c533407d94ce) (q (ReplayFast.packedGroup 6 0x44444683ad0289011e56d845d1432378466d8a65008d018e11f88ab1bc237a429b804b1cde10ec63c88b50b5a14f474280be80972b6c22e88ab1bc2336c532804798f222d42d680468053004c1e4802914ce22ac50c823e8053209464680130322014c0ed8d8f1a0e061466d8cc717e606b405d8ccf19ca29a404e89cb06a6301c1a882e71b2e024c4f2854105e2141c1f182ed063e00a453088c71d560f244d78e1f14ca31e445a848700c6063402540639cde01ec6f08d8f0026061466d8a651a0e22d450e8de90a6e149c56d845d1396301c0c6818f113606441e48cc717e614e41f3846501e20fb2025c52d14d100a653088c714d2012c029899317e606b466385071b1e341c1f18093191a02ec4f2854105da004c0c28cdb199e33940c6818f113606440ed809d13960d4c603835105ce365c178831f079226bc5248a451c3e29940248e6f00f637842238527157a31e445a8a1d1bd214dc56d806315fe001c1d88029008d018e08c8a69135e06145328ac7032608fc506806310da093c3e1838d095610dc072406389220464534818d031e226c4d781d5061e086c566890d14e618cc0f581270c19014e70f8bf3035a331c2838d8f1a0e0f8c0498c8d017627942a082ed0026061466d8ccf19ca06445328a2f0792064c4a089af0fc627fc5338de1000e14cc0318073104a149c03e801303260614532819107921f8c6f08a6700c628bc4a089ff000e014a03ec7f503423a144e4854b14c231e45ba88c7035201b45cc8de9172e14dc2d6853d0181014e6838bf3035a331c0498c8d017627942a080730026061466d8ccf19ca29a404e89cb06a6301c1a882e700da37a429b85071b1e0f8c17685330a4e387c56d845d14ca06445308c79118e22d42d6805280c729a404e801303260614532819107921f8c6f08a6700c628bc4a089ff000e387c6c78d0717e606b46638093191a02ec4f285410026061466d8ccf19ca272c1a98c0706a20b9c2238d9714ca29844638c79116a28746f485370a0e0f8c17685330a4e0f244d78191128220943fa81a11d0a27242a5807c817b2c1c20784a113ae1b3a03ec0c1136614f2031c013032606145328191079229a404e89410a02284c506806312662f7c4e189c910f624ec2ec8a4280c72fcc0d68cc70a0e363c68383e30126323405d89e50a820bb40098193030a29940c883c90fc637842998a6719b6333c6728a69013a272c1a98c0706a20b9c22385271b2e06340c7889b145e25045a18511076227fc00389af1c3e26244cb849f14c231e402588c7116a28746f4853715b6117401480538a7a042c2958e6e8053004c0c68a69031e226c0c28cdb14ca341c1e48cc71b1e1254078854b12560be41c9820c8027004c0148005006e004a014c013005214bc1e440298052018c1e48941002629344d7854917e606b4663850701263aac6c78c8d0176333c4f286f500a6368c33085b903f220940d089c90df63a1424c86a314c231e446381a9069e2fdc5c48215017a152c1de807d019a37845e380fa80fb0f240148013017a29a403189af00a607e43518a4d128215241de81251bea19846d18d8f17e606b466385070126323405d89e50dea1bec6678a61118e31e40d4834f171208547428e1f02063aac603851d023e272c2eb87c9013e299c6cb806d009a04dc03e40fb94ce37d44638e1f14d214e4383883701822dac0368bf11732336c27680c4819b26bc52681cd0ddd030656d80c0817b014c3308da31b1e2fcc0d68cc70a0e024c64680bb13ca1bd437d8ccf14c2231c63c81a9069e2e2410a8bf71c3e299466e854517322fc412a806d1b1e365c6d18b890052018c1e48013149a31e47428cc71d562fcc60389cb0a7616b405e8df5009a01541df88dd018302fc22e843b018102f60368deb05ee3a144d78a4d1d5602f40df8de101f50306737810a80a7014c00940398e0e0dc2014c063002603040148039000a108c52681c3019900e60608029002605640608a6b14ca092408c8a65091200e2066c3b30a0503060098063020e0304533892514321ff41cb892502061cac52689411092043c2df888f111a14d419e8a2d145203343df8450823f1f242eb8a19149a25040e287270ae90306060809d14d1033e43f817908f103060608013000a033c2978012822f21fc18083790c4a0e12067c0cf1432249400981070a3a09642534103942626f40ef40cf818237d470f89cb180e2fcc04f813f00da2dac6f08013020e147429c8d8f035a31e416c82e5198e279408f8a6107ee0ba46cb82eb106e08cc37a82ed0a661c1c56d845d0912040c3e485d714d20c3c0318e85103e1cec5268309046a04dc75181ed060e078c3228e9f1d1a39e473783c308ce033c26a88d7153e045a09fc0530025045e08b8402826f3a6474d88c9003225d449b891c821739e4134843904223a14132410794c2299452f8a6514d22ca448640fb8da614f407d40c1806e004a05eca67124a22ac05e87fd14320e5c4d7876115aa1cc44718b8501821ab207dc5370a4e2b6c22e80b90876293473780d081d72cc450240e5862e0b4206bca690de614b2068c5270a6e2af456d87bd0e760d5c0b9401380262982065ce7906ae3a340f68219074a078a05eca67143219da05bca69076a0b4c2888ddf1bc20c3c566890d07360cfc32c40b182e2) (ReplayFast.packedGroup 6 0x124456489bb091a06640cd8903008a057457483030542039427e83b10522048426e8b7f08820fea019c2d30a2229840fd8015135e004c0c68a1b14ce064c212807905a6298428881fb002600544d7818d14ce064c2ac8995084617540194079861e0ed40be85d9121a0e6c2c480e512021d74059874716be1f7c4c9894a80cf2fcc60389cb05b9018e64689cb0969010e21588c714c100a627681e506c9005600a8227002500563308bf3035a331c2838d8f1a0e0f8c1e48a6900260644021807900ce368c37d818519b629945638029012626bc4a08825139a00541e48a690026010c08c818d031e1d6c4128941135e2b1c03189250ffa286457787e914c22bf42af8425027a04d40e7814102be112c03e40639d0a004c0c28cdb198e0f24534804300f2019c04e8c0717e6272c06d8ccf19ca06340c7875b104a26bc5328ac71a0e387c533830f00c6122408c83c30622184c1c683e50296128a031ce6f00c601b45ba82070c5e03c4242845880c72fcc0d68cc70126272c06d89e50a82378403980291bea299c29c88370cc2141c6c783e31b461bec5c482150e122b6c22e87bd0e760f240098191030a336c532806305ba31e200aceab131a02745308c79180e13d45c683ff02ce339424e831b1712085400a86a114c225044d789250ffa286457781f715fa157c186813d0002051c1c640159d0a005203ecbaf153101e60ed8511104a020a033c0291a0e2fcc0d68cc70126004c0c28cdb14d206340c7889b07ce29941e489af104a03c403c8541183a13d46728b751b1e141c1f182ed1b2e0bc418f804d008615c43e78c0701a606444a08e1f1bea3a1403e80291a0e2fcc0d68cc70126004c0c28cdb14d206340c7889b07ce29941e489af104a03c403c854114c2307427a8ce516ea363c28383e305da365c178831f009a010c2b887cf180e064470f8df5009239bc63c8abd07fe2e5c50e805515b6019c4248a1910c6236c2534067983a20944a089af054e29a41f383b51c3e299c5b5830f16fa1764486893105a229cc08b829105120ccc3fd8067111e0e14506866280fb3aac0918c790d320ffc5cb8a1d00aa2b6c22e807d1c3e2dac05c85d912620c0203ec84903ee02aa021c66117e606b466385071b1e341c1f18093191a02ec4f2854105da010c6d18b89042a004c0c28cdb199e339453281911c3e29a401483c9135e2504412807d03b614443fa81a11d563a144e4854b16ea365c036804d00aa03041df85ad172e02c4530407d9d0a01f47558825079226bc3308bf3035a331c2838d8f1a0e0f8c0498c8d017627942a082ed0086368c5c48215199e004c0c28cdb14ca064470f8a69005237d453088c7013a301c1a989cb06a210ac6cb806d00aa2b6c0428014816331e446380d8810b24940788c79092a0d041df8260802b363c6d18b891b2e01b402a804d1c3e37d45338de116d614e426b80bf0b5a02f400a80ce80fb363c6838bf3035a331c0498c8d017627942a080431b462e240148013030a336c6678ce514d202741a989cb180e0d441738d9700da0154330850707c60bb410a804d1c3e2b6c22e8825079226bc532818f031a06446fa8e8514c2231c20e8e6f0f7a1cec03189250fd203c463c844d068218dc1df8e7b00a501ee6fa847e80c7299c6f08b6b0a7239e47468ea503da08640f186451d3e0a3474c8e9b0e0225d422186d1167611ea021c013044a2984463801314d20ed40c6818f1136387c1f3809d0086341c5f981ad198e024c64680bb13ca1504009818519b6333c672882514ca0f244d78a69005206340c7889b07ce03c45ba8d8f1b2e0bc4530809d06a6272c6038351172e287402a850707c60bb418f804d1c3e2b6c22e80d3118e06446fa841d016e39bc63c8495077e1b4473c826908723a1402940439d563a146838bf3035a331c0498c8d017627942a08013030a336c6678ce5104a29941e489af01e22dd46c78d9705e200a41a989cb180e0d445cb8a1d00aa141c1f182ed063e01340698497054e064463c8495077e02fc21d8b071cde010c04282fb11262122029ce8d1d4a07b410c81e30c8a3a7c14688c90e0214e429f8a668053004c1138028808f03ac4ff40298052004c0c28a6514d202745c5402980260f240238a69013a00a2023ca671156286411f402980520f240298013032229245228d8f1a0e2fcc0d68cc70126323405d89e50a82368c5c4850707c60bb4330821503b6387c0c28cdb199e33945328c0706a6272c1a882e700da0bdc293804700260f245348eab000e08fc50c8de114c214ac7378c791d0a0f246c78d0717e606b46638093191a02ec4f285410052368c5c48013030a336c6678ce513960d4c603835105ce01b417b8de90a6e141c1f182ed0cc208542938e1f15b6117453288c7116a16b429e8e7904d210e436988251266014c4c28889132a17544d7819100c6032c09781390c7218bc06140639c3e2fcc0d68cc70a0e363c68383e30126323405d89e50a820bb4009818519b6333c67289cb06a6301c1a882e71b2e0bc418f84470a4e2af453288c7116a28746f4853715b61ef439d893303220f241fc805303b6179c058852106023a8c0f6837d03c6191474f8e8d1cf214f44d9820708aa03c2023ca61118e018c41289af14ca004c0c98a19141a37846f48537008e39bc4ac8757111e))) (q (q (ReplayFast.packedGroup 6 0x248c5798e1f002a12cc53385391bea37846838bf3035a31e416c82e51396301c5c6832f02ce150403988370cc2368c6c7823307c61bec29987070026014c312889100ee1c0c42586cb003a176402780a300b22efc0cc807512ed00f60248a670a7237d40118de11a0e2fcc0d68c7905b20b944e58c07171a0cbc0b3854100e620dc3308da31b1e08cc1f186fb0a661c1c0208e1f15b6117400a80131cde061470f84b314ce0c3c6fa8d0714ca250c3e7806d1d0a2dac40f85d91cf219fc74681371d4a00f202dca670a7237d40118de11a0e2fcc0d68c7905b20b944e58c07171a0cbc0b3854100e620dc3308da31b1e08cc1f186fb0a661c1c0208e1f1282209400a801301a601ec0248041002a004c0c289af13d2209453287cf00b603842ec867e80f73aac09180530876061402cc94300da3a1402c405394ce14e46fa80231bc2341c5f981ad05b20b944e58c07171a0cbc0b3854100e620dc3308da31b1e08cc1f186fb0a661c1c70f801300fa061400a8013032629943e781550db10126530852a8083299c29c8df5004637846838bf3035a31e416c82e51396301c5c6832f02ce150403988370cc2368c6c7823307c61bec299870714c23234463859700da37a42a1845d1c3e2dac02885ad00f639ec13480531c3e008c02885ad00f62fcc4e58c79180e29844638d07191a165c0368df516d6299c29c8de1035a0b641728b8d065e059c2a08073106e19846d18d8f04660f8c37d85330e0e37a42a1845d08e63aac53080410a5639ba020cc7914c2231c64680491c3e24ac533830f002606140118bf31396301c683859700da37d45b58a670a7237840d682d905ca2e3419781670a8201cc41b8de90a8639e413489af104a19846d18d8f04660f8c37d85330e0e11745328cdb116a16b4368807b00821d2c0bc88911d4a00f443f875706f20a441a6405394d639c4470874b068a07b41be897b03c5014653088c7191a31e4683815106c501260098185004637846838bf3035a31e416c82e51396301c5c6832f02ce150403986611b46363c11983e30df614cc53088c7191a165c0368de914ca336c45a85ad009237d46f0802317e6272c63c8c0714c2231c6838c8d0b2e299c29c8a6519b622d42d681ad05b20b945c6832f02ce15043308da31b1e08cc1f186fb0a661c1c0288023104a034c6fa8de117e6272c63c8c0714c2231c6838c8d0b2e01b46f48dfd14ce14e45328cdb116a16b436882ab035a0b641728b8d065e059c2a08073106e19846d18d8f04660f8c37d85330e0e150c22e8e1f00f601042958e6e80a337d46f0802300da37a46fe8a670a721b441558073106e150c22e8eab08e6387c03d404994d637d46fe8a670a72378436882ab106e1c1c2a1845d009239c473c826914d6238470f807b0e9610ec01e40499d56387c15c40419cf609a421c8e8500a500f613883e08047298401182270025008e0098185002a2994009803d00460644568403d94d200f400984e1054e008c4928015143e003c25d83b50642204c0d180411242028c028403d807a29a2022cdf5047900f60098193002a008c532803d00920054532802303ee01144f483430f9e004c0c9803d01ae0202022c045030a004a022c013032229a4742809d1a0e2fcc0d68c8d01760b9420f8541008a008c00a8a6515a2231c63c81a9182a250c6c78d9705e208cc1f182ed063e013424b807f0876004c70f8df519b63aac08088b516ba015405f81a701ae03f46ef8de9043637f40f58a0e80ff004c00a802314ca064c0c8803d94d626bc3fe8a2515a2250453480e90ae601fc43288a109de00f203fc925115e07ba022c01300fe066c0228a690a22028c04a404580fe29a401180150026287c0cd819905ae14440fd8101008a15ca03fc08500fe29a2042c04914d101fe0428023002a144c16981fb14d626bc3fe807f143e1fec252892513260b842ec8c0a810b00540118a65010a06440094085810a0124534408594d229ac3fe8a1f05a614440fd89af01d215d2011c023044a004a011c023044e004a011c0130322008a020c4bb096e0c4c0d18a6910260ed44868b7d01662ae2011c02314d100ce5f982d90721008e533802300260634296402394c21764534801300460b5416788968047010400989e9030a29a41f38015127e29ac1da8a67061e286c0198941135e12cc009819314ca008c47d87cf054e29242be805b014e061c15b8afb170a09bc2da87c50e7a279c266404194d2004c02082d5059e225a020c041030a004a020c8c7010a17646f08d071b1e2fcc0d68c8d01760b9411983e314d2299c04e8353182a059c2a082ed0a6600544a184470a4e29ac50d80331282004c0c989af14ca28bc2dd80411b2e336c70f8eab07ce16ec00a8a6b14362b3c2118941127e037457d8c79116a2d746f4853700fa188c3b988df0ba1021600981850bb229a4009808505aa0b3c44b40859c3e299c29c8df51bc2341c6c78bf3035a323405d82e504660f8c20f854105da14cc383801514ca29a41da830f118e00cc7558013076202741f38b7d06a60e8c2c48c151286111c03c807d0b421dcc31185af045617442af837b12aa139c26d8161035604f203ece6f14d60c042574033806606440094033806629a203ccdf50a7220da019c03314ce004c535818d0739011616984250a22) (ReplayFast.packedGroup 6 0xb4574405b9b32131402a835900423a6474d8ab3088a296a014c00b14c2014c7558a6901460ed424b82a7060a341c5f981ad191a02ec1728c790352231c60a81670a8208cc5b68bd316ea075c2998df500a23664178832d04ae272c60381011c3e3a14191821b042e00a40f5808719b62f8c02cc3a9106e307c469802080a729a415e803c809729a453080a3076a0af415381db1bea3a140648235035606340c7811d06462f8c1cd803d106e04cc7558203080e177200cca6900a600ec0ed800b1626341c5f981ad191a02ec172823314d2074c603835313960cbc0b3854116da0cdc0258eab1b4629245228a6118f2014446385971b32220c18f8d9900162c4c6d184c500aa37d401f82571c3e2b6c22e8a61020229a40e9830f1d0a08d400c8a61046a29a41d081af035623441dd8ad9180a1434737815d075e0edc16d401993da1764127867f0032013c1ac405394ca0544530404f9cde03bc26c404d8076076c742804b1d56008e53385391bea37840058b131a0e2fcc0d68c8d01760b941198a6903a6301c1a989cb065e059c2a08b6d066e14cc3838da31c3e298463c8051118e165c2628d9911060154011404b94d2002c163820f0fb900f6236820e807700ec0c98b170e461c9438e8a650b1613b40718249180229a45308101006a090411d804b14c2040412480e309da2094005830f007a26bc4a0895b1376079c3bb829d01ce0a2c54e80f9075e0edc4f7404b94ce24942d38399095101060a88942807729a401d836f001500f627c800a807700ec4128da30966341c5f981ad191a02ec17282331bea3a140058a1b135e250408d8a070f22256c5af8aff009629a4530803b104a00f44a08eab0016286c5af89af12b619846d18d0717e606b464680bb05ca08cc74288c7018a0d4c60a81670a822db419b80410de6123a025ca671bbe24942d3810f14d222bc70f829314c231e415288c7035230540b3854116da0cdc299804f011e3aac06a87d51392156c026804b001611dc08d88c517c21d94608404b8e0e012a027ca67124a169c14987fd128226bc50d80e910de2e1c1cc827313ed013604d83b904a218c41c3863312c6022c3da806f0ab9012e6838bf3035a323405d82e518f206a460a81670a8237d460380510b2e3664262888300aa37a42e180c080930a3c11a8031069901066838bf3035a323405d82e506a630540b385411396301c4a08791135e37d47378c7900a2165c6cc84c5110600fc02a821504ae387c02280c11d323a6c4648b6b12ea24942d387fd021e0ce40748096807b298400582c708da083a01dc00b054e125c01e8193162e1c8c392871d170a299405284ed01c609243448a6b180207c4213890312a2046c01d807114c2054c2218ae912d617845928843108e1fcc39a8739037a17e201ec03d0016306c0f482be807b00f4412800b143626bc06a894102362d7c433879115fe010401c800a8083299c49285a714d2215c1498a6112aa2e7c2af855107021d941bf8338807b29ac534800b01de1bcc486403994d2004e5548b128017002c113801280472dac0104015896616cc41289330846161c3e187d1121e13fc25589a913862254443851f043a2c9a005c0130322004c1128013030a008c00a800b15a22992011ca610026061401186611b46341c6c78bf3035a00f401c8c7905b20b9411983e30df6107c2a08b89042a00547428a650f9e002c70f8eab0966004c0c98a69143e24942ec809d045219fc1c884a70876250c1f98e71109217c429a87da80730054009800b14d200e42958a6a807b00540058a1f002600f4455823e807b004c0c2803c80432b6c22e8020807b2984534809d007a387c4638e85002a29a475580230cc2368c6838d8f17e606b464680bb05ca08cc1f186fb083e15045c48215180e0d4c60a8051128616b46cb806d009a05941df8055087602fa01eca61007a002c00a8013007229a201eca6b0a5629a201cc7fd124a20943f589af12822bbc28c855f0912287c0c981ab0a5604f4063886f142e0ce40af815b08960bcc1e0400b801629a2010c4c70a9a02fa005c50b001500765358e6f0ab22c1c101400b94c2007401c8eab1a0e004c01081851ce2387c01180151396301c6f08a670cc2368c6c78bf3035a299466d86751716002c64683e301b60d4c37d82e5083e0cbc2998541128601cc03685271bd22af429b8adb0831008600981851bc2008c3308da31a0e363c5f981ad180e272c01c8015003a108c01080db05ca08cc1f186fb0a66299c6468353065e059c2a080730a4e231c50d8e1f1d5629944a18acf00da37a429b804b15b639bc22e843b00a216b429e8e85017100e601c8185002500e600e8013032600540118a65007220942dd89330ab2286c4ca8985159e175444488df0256161c076403994d614ac530401d895a378401186611b46341c6c78bf3035a31e416c82e504660f8c37d85331396301c5c6832f02ce1504039801d002a004c0c28a670a7237d438388371ce20fbc5358de11a0e250c0368e851bd210ec2a180390f7a3aac0828e1f16d5007653385391bea008c6f08d0717e606b463c82d905ca272c6038b8d065e059c2a08073106e19846d18d8f04660f8c37d85330e0e00540098e1f007a3aac00e843b030a016200ec023104a010401e8083149225040918eab00b6)) (q (ReplayFast.packedGroup 6 0x2c009836f14d1004e0098a6514d205445304013803e368c00c81db17e606b44e58c0701b60b941198d0714ce14e46f08df51d0a002c5348e1f0742298463c83e90066059c2a0841b066e14cc38380131d5600840058a6714c20404534830f0742009c0248e6e804f37d400c8e1f14ce14e46f08d0717e606b44e58c0701b60b9400881db003e2ccc5308c790066059c2a0823308360cdc29987070016004c7558e8514d2008c00b8079148a1f3c17181230db2054438e8a67061e05542ec81368043331c00684e9053e0544737801719b601e4033802105c62dac74c8e9b098a25d45eb40239a0e0102009ca69058e004a00fc01903b6299c589800a80330064005836f14d1006600c8011139a1fd200cca6900160b1c530846d041d0046534809d002229340058a6900321bcc24740199cde004400283c9003228644e58c8d06a6301c5f981ad01760b9466389e5199e08cc6fa8e850016298463c80c9013e231c080834f1282106c0eb81b7007a299466e81fd003e3664178831f007e3aac011800b14c20044002803d14ca092401f8eab17e606b464680bb05ca331c4f28ccf06a6231c1a78c071396027c63c8cdd003e366417882330836075c18f81fd01c6040474280651b46131470f80451d32103c02680270546101409840239bbe10fc12b802301c613146d184970a8e24d410040239c3e008a01fc2c708da083a01ec011000a0f2400c803f00162984163803c807f1cac0fb810f067a05aa00cc011149a004400280190016003200cce6f14d2299c008800500160e84187829f00ae299c29c8df51bc2301c008800513962fcc04f81ad191a02ec1728cc713ca08cc667835314c2231c1a7841b03ae14cc383800b0032005c03c83ef1b460e8414f803f1d56032463c83c91d0a147402784c500a6000c1808e1f0691015e53284ed049206141b580890b1601340dd81b90415014e5e882b50a7607f466d404f94ce37846fa8de90a86042c70f8b6a809b29840af8c16807f00c4534402d87b200b2018c00b14c211b4163820e80230044534402d81be06340844011813a0042006ca6108ee28dc080878d046a1d9c06486f314ce00c414784d5062a0d3400682df0f6a02d2011cdf500aa37a402280c11bfa2324611401994ce0e8414f8a61046a03241538497057a0ed405182fd06f2018457a860f00d2015c15888970dc900465348aa914d2002c0278bf31a0e00640d68c8d0176331c6678c0706a6272c02180511b320b944f285410292075c178831f14c204040088235045e093c2ec800b00463aac0a88cdb14ca231c63c83c91bea3a1401f8bf31a0e00640d68c8d0176331c6678c0706a6272c02180511b320b944f285410292075c178831f0016004453080231d56054466d8a65020208d41178231118e032463c83c91bea3a1418282a7092e014c70f8b131bbe0cb412b802d1d323a6c464897508860132029c3b5057a094c0648a6707420c3c14f82fd015e0e3c1bc84d30c1e0bfc60b814305f500fe6d1867f098a00fc02a82571c3e0d64010887f077e275c226404d94b62cec02c403b9bea37a42728dfd09e22aca014c2c51219008e163801388da083a008ca6917e6341c00c81ad191a02ec6638ccf180e0d4c4e5804314c2231c0c28cdb00c6299463c84491b320b944f285410292075c178831f031e06341e48df51d0a002c1dd8e6f0026368c262803f04ae387c01180290032063c00588d10046387c6838bf3035a323405d82e5198e27942a08ccf180e0d4c4e5804314c2231c0c28cdb00c6299463c84491b320bc40098da3098a00fc1dd8e6f0292075c18f8101031a0f2474283a1061e09ac2ec80a30436243429082c500220a0c755809101520132014cddf1bd237f402d8eab059a0f5c01d402394c23a140058a6700463aac24482c5159a23ba009c00b00320eec7378a6117e6341c0d68c8d0176331c6678c0706a6272c02188c7030a336c0318a6518f211246cc82e513ca15040a481d705e20c7c0c683c91d0a004c6ef8e1f0052014c21f89d70c5e3aac43f802c80db368c1c4404d9bea095c171835906da20da025c975050100ee0c6890c805b37d412b82e309be20dc0fa88c517c213dc0b483a88033002c00c836f14d10066530801914ca0544534401994d2002c530802d003239bc07780ff1219006600c8ddf1a0e2fcc0d68c8d01760b9401d804d18f206a453088c7182a059c2a0823316da19d40ed810114d200b404e8bd316ea075c2998df500a23664178832d04ae230470f8e8500de37d46ef8d9905e20cb412b8a6903b6002c15e83b500a63aac036804b15fe114a037cda3098a37a46fe805b1d560a14534800b08da083a02dc3591192016a025c1db00960e6a036c25309ce09fa025ca69149229146fa8e8500160e7c1d3892b0d4e08a40ba8202805b29a4005802d077639ba016c50b1a0e2fcc0d68c8d01760b94119803b003231e40d48a61118e30540b3854116da19d46ef8e1f14d2076c6fa800b00a22f4c5ba81d71b3214cc178832d04ae2af401680191bbe341c5f981ad191a02ec172803b18f206a453088c7182a059c2a0823316da19d45e98b7503ae14cc6fa8a6900a23664178832d04ae012c005402d9b46131402a8de915b637f45308e1f14d2032411a81ab031e234408e8be31566131c755846d0cca) (ReplayFast.packedGroup 6 0x809914d10006534800500062fe4001800507aa00045328321033a130400582c70316138c00f80e3048e023400d4005800629a42878a69000a000c535800114ca087c19383c6800b0004532800314d2138c0718a6102a2065448683db082e2292000ca69000600041ee83db1219000600180010a1e08b2000ca690002000c2ca8a6a800329a4000800300160f54244826d14c10006534800300020f6c1ee890c800329a400580030002299c0028007001d00060018a6900020f741ed890c8003299c53481f7000600042708a610a1e002c0ca800916de052c0a688a5121900265308a4d0d3a009a002c321092e0ed415384e10caa25c424b82bd12aa2e7c0c4400180020014008800b14d20e8400183190a1e06442648009001a004c4018423145e1c740058a4d0bae1d8c09d8a610ada22c43ac84f8801b29ac1e2834703e6072409683c7082604c2004c003001229ac003800c802300140018011006e003a008ca6b00131654534400594d20004001800b03220c8428784e1000a29840ca8b6f07fa09141298bc5097e028448684c103960b2441d8c0501ea25fa000c3c9000200dc009400194d2000c0c88011000204541ed83dd1219000600080111d56299c6ef8008802729a400780030322143c08a83dd0025003653488030006115c0068a6080270644287811507b62432007ca691006000c533845714c20036007850f0b7624cc517802b16de13440a88839049e21b454b856d0995002600185951cde37d45f981ad1006301c4e580db05ca3234336832f02ce341c2a08019198e0034036801704ae387c55e83211b46220c0c884e11d0a002c5308c7900a206545b783fd02a23664262824504a62f1466d8055097e028401d8adb09820b2440f8e7912fe3a342e58ea5086100065348003002200040c88025022900061e48a6100060654533800f143207dc0048003100600bc3e484e1001624e405080250146243426182c913f20004148826b00ea16c429484108023000c2878a68801b052419b4007801e250450c8a4d14e1000e00180370021000e28580111266298400188ab14d2001c1e482351432115c0808151047e29944f684b90bb2088a003c0070022000c5308ad114ca29a4110800a800f00340088003166629ac22b8a6b0ffa26bc01080e90bcd000e530800d03b6004411a8003171629940c289c0800729a46838bf3035a301c4e580db05ca31e407b81670a82004c6f08b8d14c2001c2748017198e0fdc119841b066e14cc1e4815114ca000c00582c708da083a001ceab0005001e534800b002a00440038b8b14c229940568030802b004c008805f000f00340058a611c3e2fcc0d68c071396036c1728c7901ee059c1198d070a82106c00983371bc214cc5338da303b6014401184c5002e37a4293853715b61174016800b002200a47378a1b1a0e2fcc0d68c071396036c1728c7901ee059c2a080131bc22984011801714ce002c6d18051098a37a429b823308360cdc2998527020200340088e8502a208d45328035145e2b3c0158007003a080c1ef8301100a00543c9402d94d600b420c403181de2432016c08f1d5500ae49985d90a41000e0068e1f14922914533800b07423784008801303b6341c742830f085a000c6f480291cde10d42ec8e991d3625d446485bb1266148414c84ce8053299c37984d500ba0b240ec40039266368c2628b97040e18bc5e88b3b0006067c07689c3150d0086455886f124a11f4450401394c2004c532815114d1004e008801300422b441e44021802600445308a69001a076c04e8a19145e22ac432872d0e5e04040c98235045e093c22b8a970ada0aca00cccc717e606b464680bb199e0d4c0214013801600e4533400d94d2004c00683c9002222ac3778a6502a22982009ca61002629ac005800d00222b441108a6480272984008800d1156006424d876115aa02743928457056616145138a2b0bce15b449988ab143e29944a084f3032609240718101002600d40f881a1048201d430e81dd0c4e24ec4f0867c801b29a404e800c803328bc38e80468027002c163846d041d0036008800d171629945308150801b299c187800b074200440108de11a0e2fcc0d68c071396036c1728013198e27942a08149199e32341a9804303ae14cc0058a6707420a7c1e4853900223a145308c7900a205444638d9919b610fc70f80391b4613146f4800d005a00a2006ceab001a0062010ca65030a09242c585a906ba01c4307811313da06d40d9834a8033378453380d106521b4c74c804b1d35004e0098a6514c20404482401380221c74005855906dd00465348a61002629ac01580110026002c53580ef0041004e53480110032004c4a081b0804f1f3c4a089cd0ae21814396866902521bc40b18c048027004c532815114c1004e5308011002600640fb800b139a25040108001061a173a010c101046a0e340a38c1680371054102845f08d20d7c4bf401994c20434005846d14d20b1c5668a690a22245a009c013013a29a2009c013149a004c53380110042004c00880190792006c0188a68804329942b887cb0bae002c010806b001500860ac869d139a08241e4801f01e61eec5348829061e09aa00fca65030a055a00cc72b11f900360068e6e8027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400400a00000001000a000000000000080008000000820800008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400400a00000001000a000000000000080008000000820800008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400400a00000001000a000000000000080008000000820800008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 47, 53, 59, 87, 103, 157, 159, 172, 205, 207, 218, 230, 235, 243] 0x808400400a00000001000a000000000000080008000000820800008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

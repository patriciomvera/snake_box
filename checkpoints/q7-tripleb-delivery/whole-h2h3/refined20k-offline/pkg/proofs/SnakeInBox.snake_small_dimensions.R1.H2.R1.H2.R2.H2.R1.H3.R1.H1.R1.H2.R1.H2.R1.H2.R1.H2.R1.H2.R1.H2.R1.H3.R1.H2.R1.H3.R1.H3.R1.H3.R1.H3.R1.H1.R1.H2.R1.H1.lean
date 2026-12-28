import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16c6d129c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xc217c2d84f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x118a2f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13a2544681d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b897)) (.fork (leaf 0x14624c41803) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023f460881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1857032aa)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x10a163) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1776e75cc)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1021842f851) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63ac718cb)) (.fork (leaf 0x14227c4b81f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13a2444688b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bd)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1422744d895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844e821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16625449883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0d416825)) (.fork (leaf 0x16e2cc53837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x1f22e45a899)) (.fork (leaf 0xfe17c2781f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b806))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x4e01c)) (.fork (leaf 0x1822c456891) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18bf102ae)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d81b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232463889)) (.fork (leaf 0x108a0f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x160eba572)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xd619c31823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644a889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1181c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be344678cb)) (.fork (leaf 0xf61cc31833) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x1822e45a899)) (.fork (leaf 0xbe16c2781f) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023846c8a1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023045e8b9)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5)) (.fork (leaf 0x1e22c457891) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1887092ac)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xee1a433847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c63847)) (.fork (leaf 0x10116f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f899) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f636c6985b)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xba1540e815)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1021842c821) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1e639c718c3)) (.fork (leaf 0x13225c4a889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc39867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3945a875)) (.fork (leaf 0x1d22a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca31461845)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4748b1)) (.fork (leaf 0x16629c51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16626c49883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1518f2)) (leaf 0x3703e05c8b61682a04c038)) (.fork (leaf 0x10915f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d439855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13623c45883) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x5b036)) (.fork (leaf 0x16e2d459893) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2b5)) (leaf 0x17a2d45683d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2c45788f) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x120890))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744c821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1722dc53837) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(start h 2 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae35469893)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12689c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x15222414809)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1d61b43582b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744681d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c69897)) (.fork (leaf 0x20220430841) (leaf 0x129822))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56891) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be3446788f)) (.fork (leaf 0xe618c29833) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1722d41c835)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc217c2781f) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2d452825) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d61ac3184b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023c470881)) (.fork (leaf 0x1822c457891) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15687c)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1a433863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635469893)) (.fork (leaf 0x1021e434839) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844f89d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1528f4)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842e859) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d639c718a3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x103175) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x1762dc598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x63e)) (leaf 0x10f1bd)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422744d81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d636c678cb)) (.fork (leaf 0xea1cc31833) (leaf 0x121812))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c4768d1)) (.fork (leaf 0x14e29451883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc53897) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(finish h)⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x10115f) (leaf 0x20238440861))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439835) (leaf 0x124898))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19631461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x5602c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x18ff1862e)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1bc33847) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b232462889)) (.fork (leaf 0x1021c437851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844e899) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1548f8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622b45288d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1b235464859)) (.fork (leaf 0x19e2444788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12222408809)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61b435863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2844e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043f879) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc568a9) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0xf61cc29833) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10e195) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21b43584d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c63897)) (.fork (leaf 0x15226444809) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7)) (.fork (leaf 0x1822c4568a9) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15787e)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1a433847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d88b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12781e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1a232463889)) (.fork (leaf 0x10616f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4c821) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xea1541a815)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1538f6)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1722644b889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xde1ac3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x110a1f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x176ee65ca)) (leaf 0x1101b9)) (.fork (leaf 0x10c15f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15229c52889) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c632c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x72064)) (.fork (leaf 0x1762d4598a3) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x2b9)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0xee1d439853) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1422741081d)) (.fork (leaf 0x16e2cc53897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(start h 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1558fa)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0x104177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722d452895) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e81d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3646b897)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61cc31833) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x20230440841)) (.fork (leaf 0x1722dc5a899) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x16ced229c)) (leaf 0x1722dc54839)) (.fork (leaf 0xc217c2d81f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x123816))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045f8b9)) (.fork (leaf 0x1d61ec35863) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17a2744a81d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x18624c41803) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215429845) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc54831) (leaf 0x14f69752c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x185703604)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xde1a433863) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e43a839) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2f45688d) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xda1341680d)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x152874)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842f821) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678c9)) (.fork (leaf 0x102175) (leaf 0x12589a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be2844f88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bf)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1422744d88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021f43685d) (leaf 0x128820))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc31853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13625c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15a29416825)) (.fork (leaf 0x1ee2dc59837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x1722d44c839)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x18e31461883)) (.fork (leaf 0xfa1b43582d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x4f01e)) (.fork (leaf 0x1622b448831) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x18c7112ae)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17627c4d893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a232462889)) (.fork (leaf 0x10a16f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c48821) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2e45b897) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x154878)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c31843) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722644a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x15e2444788b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2844e895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043f87d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de344678cb)) (.fork (leaf 0x1e61ec39863) (leaf 0x122814))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16a2644a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x720dc1a833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1822e45a839)) (.fork (leaf 0x1be17c2d84f) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x202384688a1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023045e8b1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19224444809) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x85)) (.fork (leaf 0x1622bc48831) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x10416f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844f899) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x153876)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644b889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467851)) (.fork (leaf 0xf21dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722c454889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0x11d88a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59833) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21a433829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ea1b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d633c6584b)) (.fork (leaf 0xee1cc31853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a626c49883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x176ee62a2)) (leaf 0x10e1b9)) (.fork (leaf 0x10aa13) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d439835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14227c4d897) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623c45883) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xea15422815) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2b7)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde19c23827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e2c45782f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d234464889)) (.fork (leaf 0xee1d439863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844e891) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(start h 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15587a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c61cc35863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae35469853)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x19222424809)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61cc31853) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x131832))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023846e8d9)) (.fork (leaf 0x1aa2744a815) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2744681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x13224444809) (leaf 0x12a824))) (.fork (.fork (leaf 0xea15429845) (leaf 0x20238460881)) (.fork (leaf 0x1822c457831) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1568fc)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xde1a433827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae33c63847)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x11f80e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4e821) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1b634c6585b)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x7a0d40e815)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed2a4)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842e851) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d639c71863)) (.fork (leaf 0x10d197) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0x108175) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1be2844f81f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x13a2344580d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc59893) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61d439853) (leaf 0x121892))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4748d1)) (.fork (leaf 0x16629451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a625c49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xde19c17827)) (.fork (leaf 0x16e29c4b837) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x10815f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc2a835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19631c61883)) (.fork (leaf 0x1da1b43584d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19623445883) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5a034)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2b3)) (leaf 0x17a2d45689d)) (.fork (leaf 0xee1bc33827) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1622bc5382f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d232462889)) (.fork (leaf 0x1021c428831) (leaf 0x120810))) (.fork (.fork (leaf 0x104147) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2e45b837) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(start h 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722844c889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1322240c809)) (.fork (leaf 0x1722d459835) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61ec3686b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x20220438841) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822c4578ad) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1722d454839)) (.fork (leaf 0x1be17c2d81f) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1d639c728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21d439855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21b43582d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x19226444809) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb215422815) (leaf 0x87)) (.fork (leaf 0x1622b454831) (leaf 0x15269d28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1578fe)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xde19c31827) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12789e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b232463889)) (.fork (leaf 0x10716f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844f891) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722dc598a7) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17def42a6)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd619c31843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e234467851)) (.fork (leaf 0xfe1dc39867) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xde1ac3382f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b859)) (.fork (leaf 0x11718d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x104151) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d636c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xced96242))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1776e72a2)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842f85d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1d42a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622a453889) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c634c61883)) (.fork (leaf 0xe21bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x2bb)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea35469895)) (.fork (leaf 0x104a07) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f63cc758db)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227448821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(start h 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x184f022aa)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x105163) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da394628a5)) (.fork (leaf 0x13e2744d893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f470881)) (.fork (leaf 0x1822c4578a9) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xba15426845)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 60 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdf41bf82a48993089c4b884c7934a0ab2262c69717210bce17982a489732e6429984998136092a242c71514561bb223cc771188e1daa237c123024a0aa2236cbf90f9911ae49a8939054d11a65cc825517d20942233c09b16762e62113cb9b12da089c4b844439722110c1fc82a505760c8222ec37506e20a92221cb9107f201f4073444185ea0d0a21fc37b06f20a9221ec34b06a20aa221dd05520c90cb61968e9a88530cb474c4427865a3a5a212c32d1d29108e1968e9285ab0b546d8442185aa36ba20fc2d51b59107616a8daa882f0b546d442d985b2368a20ac2d91b41104616c8d9e88170b646ce440185b2366a16ec2dd1b090fce16e8d8287c70b746c043cf85ba35fa1e5c2dd1af90f260058d74878f0c4468e43c38622346a1dfc3111a310e861888d16872f0b7c67d42e585ca33aa1c9c2e519d10bf617e8cdc86330bf466d42db999a0c6416d8cbe87170c6465d4385971e18921adcb8b0c150b065c482c081232e240484359915a2e721abcb3706ab2314534434387ce0f5a19fc77118521dba19bc70f0edd0cd615885fb128217ba197c11b17250cb674780011d210c7e5168a2f054d0c2e190802b06510b8e5ca874d18461d2a170ccf319ea023e303808f17350b766bc82b31af50b666cb871b1b310b5e6c38be31b110b566d282b91b4d0b4e6b28d631a6e2f7469c400b8016357c6a7400b863e0b5c1888d1f061a34441858d0105ca33c417182d505b20b7417082d30016418c8308c808017002c64742d385a63272170c2e1194d0b7616e8cb485b30b6466242d585aa3352171c2e319c50b5e188830d05be0b9417e8d331a6a34846918d1d1a1a343c6818cfd19d6337419682db05ae32f465f8cb9195a0504655432d999a331c0818b92863f0c4418682df1a92352c69b8d39063634bc68e8d0f19f633cc5e58cf4863734e469b8d2117ae348a18cc31919520abc655431985ae32b2188cd13056a3452186c2df061633fa16fc30d06220b7c16d82d7199e33446648cbd197e32e4656813f19550c4617e8cde861b0b94676430b86160bf41718ce086170b9467742fd99ae000c66c42e599ca0ac467342e385aa0b7c66942d585b20b5466142d985ba0b6465942dd85c20b7465242e185c20b8c830905f18fd0b8e0058c8c85c30b4c64d42df85aa0b6c66042d585b20b5465842d985ba0b6465142dd85ba0b7c82f905d18f90b7e0058c8a85bb0b4c64c42db85aa0b5c65742d585b20b5465042d985b20b6c82e905b18f50b6e0058c8885b30b4c64b42d785aa327c16b82d920b2415c63b42d98016321216bc2d319250b5616a82d720b6416463c42d78016321a16acc9505a72e34648400b9712320a004c0091842002a168c009183e002a164c009183a002a163c0091836002a161c009182a002a003c00917fa002a002c0051776001a15cc0051772001a15ac005176e001a001c005176a001a000c0011766000a159c0011762000a158c001175e000a157c001175a000a156cb8f17162e9a154cb8d17122e92153cb8b171e2e8a152cb89171a2e82151c00b170e0022150c00b170a002214dc00b17060022149c00b16fe002213ecb7b001509be5bc800a84cf2dcc00542579696002a123cb490015090e572800a847f2b84005423d940e002a11dc8dd000d08b646c8006844f2354003422391a2001a10ec8cd000d086e44e8002842f226c0014215912e000a108c89300050836444800a84131cbc00342038e5a001a100c72b000d0796393800683c71c8c00341d18e3e001a0e7c6eb0005072e374800283931b9c00141c58dca000a0e1c63b000d070631c8006837b18dc00341bb8c6a001a0dcc631000d06d63178006834b18b400341a38c56001a0cbc629000d06562f68002832717ac00141918bd2000a0bfc5e5000505f62f1800282f7178400141798bbe000a0bbc5d9000d05d62eb800682d31754003415d8ba6001a0a9c5d1000d05462e78006829f1734003414d8b96001a0a5c5c9000d05262e38006828f167400141458b36000a0a1c599000505062ca8002827f164c001413d800e1644002413b800e163c0024139800e16340024137800e162c0024115800e16240024113800e161c002411180061614000410d8006160c0004109800616040004105800615fc0004101800615f400040fb800615ec00040f5801215e400540e38ada0022070c569001103762b3800881b7158400440d78a8e002206ac5450011034e2a0800881a3135c00440cf89aa0022066c4290011032e2138008817b109400440b388420022058c41f001102be1718004815b0b8400240ab85be0012054c2dd0009029e16d8004814b0acc00040a385520022050c2a50011027e1518008811b05fc002407f82fa0012039c17b000901c60bc800480df05dc002406d82ea0012035c14b000101a60a2800080cf02cc002406581620012031c0af00090186056800480bf02ac002405d81520012028c0a70009012e05280048093028c002402f80d60012016c069000900ae0328004805301840024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1abe5848b9e8d5b00245be46ab96022e7a354ca4317391a9e5858b9e8d4b2c1c5cf46a396062e7a08cc1191725045e08b8b928a07140c5cf43e3856217ba1dfc0090ae10bf61f183bf1ada35bc6b28d6305a61a8c1df8d6d05a635bc6a78d531a7a0bf469086511a451a8e5c8812b1a9a354c69e82fd1a42030c69143bf877e353a350cf510b363d4a2d6c84f0b5906a60d48b948d3f0bfc18282a48d3b031c06282a48d372e44424860309b102465c8808f01211a666f2877d1bcd047608e8b92866f1dd419b4697805a0aa233dc67b19950efe1df8d568cdb19b481446958cda409a170c2e119ed196632c8d068d2700fc01783228d1b0bd417c8ad515511a2e77f83531e011a1e71c88011c751a0e7a889a71ea502ae19080ab06451a063c581ed055a19fe00282a88cfb39d443c8e728b3f391c7248e391c7638b45fd8e248adf1fac5cc451987aa2f541ef40e59722039c5e980e489ab0ca45df832487932aec32143c382e221bc5cc43b187b630141ea439795aa177c554431b9346267c5d54311926e24ec186c4d5173d0b7e5c880ef177e03aa16ecb9904b2094a16cc4b7030e122a16bc56f173d0b5638c876882c30ec44d38b9a81e70abc2cf40c982c214645ca400b85ae19f416a82d905ca365416e83c3072e002c16f830d062235d46bb831b01e6348c6908d651ac633cc67a80c90cc22e42079ccfb1a1e0f246908d631a0603cc5c943c99a3a342c68d8d311a8a353c6ad4397872e34ac1e482d31a810f0e1e482d3078635146ae800b1aed19f66d98dbc85af37446e7867d1b7e0b5c6e0467d85ca364420a842107e736cc6dd42e587e619f41df8d5d05ca0f0c6a3467d9ae60efc6ab8d4e877f0b946a18d4106360bf616d8d2685cb0b6c1cb8d2c85b70efc33e867f05ca0bf433d82da8cff0b8467c467d8cb2342233dccc70b8a332233cce81000e3a0a33bcebb000a3af233acec905f23b2a207cb931f16103c7c6466f8cde2e747fd8ac31ff919be5ca8ffb093a3ff2336cb9d204a146c8114667a08a0b4482343c7a09a002482743c3872e34c41e38659061a34321cbc3c30cce0b841cb46678cb2342a170ccf305c22e440458cf48ccb3ab44638eae8497092c5cc465b97321c6443787f284ff38e413f8e3a8cb3340c04e8d048caf358c6b286df0db20ab232acef91e1a3c3c77f8f011de6303477546538b4a1a3a325c2ad056a0aa2323c5a90e9d19163108aef0a15190649186408c872ac462f8aaa8b2f2e441f883e70b2e1362320c929055918fe55d8aae8c7b0fbc31b463b8e3602743f3824a89ff2b5427f863b118218e231dc5df122918e627f82a68c6f239447583d68c6b1dac3168177055918ce5ce8a4918aa292a318c96b173518be0f78ba88c5b1da40e8876a8c570dac1b082a88c5312741854625807e0dac1914623973205ac2e8425584aa2e62310c51b1739141e2838b9e8c3f2e7c59b8a211601186e50c8a1b054d18663a48b948a372c5c28d8b9e8bcb096412d825f05520d742f28ba88c2b07c40f982a48c2711bc01e80e88c1f2c4c5088b0a8c17214c1458b94814f029c1544609891a12445d4460797520a5c12c82508c0b23144cd45f787de0fc42f9c695172117c65e682368bdb2e540c38b9502be07640d745eb84b6057c11c45e981d603c442780411729179e23782a9007a03c22f2c48d06be0ca22f1c1f300e9178612d81f102b208e22efc8e311d20a9a2eec0bb1725176e21c84370549035600280d701aa0b9a2eccb9b12e231544b945d7887a0c8a2eac96d1735174e5228b9c8477266c11d89908ba3096c129406f8496094403785cf84ba0aa22e6c84f10a62e441fc85cb8112039a2e4c28f1069171e36d86dd1755170e53e8a7914ee29ec15686d50dae2eaa2dfcfdf14fe3f822dec9b513720ab22dcc785175516de1198bc7046d16c62fc868e8b5f01b4154452592ae14922d6c7b11069169e2a4883a8b471c54153459d909e20d22cdc9b1135a0ab22ccca2514460a9a2cbc5ff173516566f58e008b2738e41308e3a823f047c5c9459192ea2e6a2c7c99b186a26622c6c8c515b629d22c5ca6d18b229c22c4c6f70dd9161e38a8a68858f4034163900e847706d411d45859fbe3f845438a89055904860908b9282372e4c5e7811a8b070f6460783d4813b02745c945819e463ce22bfcf9905863e6a2becad5156515d681785748af7304428445798fea2e622bbc94912a60f522adc55b207115d62ad90368ae729e453b8baa8adf142c5fa85008abb2cdc2ae45478a8e2e622b6c6fd055915ae3ce86ec8ad3145c2834545968215122b3c7490ac71ddc3bd8baa8ac3247c614891c8abb23144c8455ba0660b2481a455998260f722a4c7b30f620a9a2a3cb390a8b1c643f5454192a215020c9c193054d150e51083568a83253c153453f8e8e2e5229ecb2d166a2eaa29dc8bf122908ee11d82ac899313245cd452789ca0d5a292c955054d148e3d48b9e8a430b242a445198e062e7204ec09d0c462e62177c505173d0ba617782e905490bce17d82f2896312bc258876889ff1c543b444f985661bd437644f59332316c4cb44f1966e24dc4c844e5945228ac15344e386ee0dcc4c884df966e2e7a26cc6931721135e21684d58a661402268c9e713e22eaa267c535168e2e62263c9a1098d13361f783d70997) (ReplayFast.packedGroup 6 0x1f0e423883a8f83197c4194741972203bc5e480e88e673ef47ea47319f7a3f3a212cfad1f021092397cf571ed51cb67968f468e573cb47a047299e0a3c6a393cedb1ddd19e676d8ef48ceb19e433a47259c7e394a391ce3f1cb11c863258e288e3f384c714471d9c2638ba309c6131c010f2e1e58ddc8e1737146ee47038796375a348cdc51bad19f62bf87331fa115fe2bf867d0e623eba2bfc57f1f7d19f633e84250e5e3e0a33ec6770e5a3db233bc6770e563d6233bc6650e523d0a332c6650e4e3cba332c4230e4a3c72211c40b0cfa3c1a205c3930cee3bc21c9c6650726102c2118ea48ccb199476e43938d020e4c3918e6a8d0319bc3908e548cdf19b438f8e408cdb192c38e8e2a8c97192c3858e148c97184c3818e028c0f2fd428a8b990a22181a309c4170d2237b220bc3cb082e37621e5c4010796371a174c01d00362e4405d86128063003c00682af00aa0ba4018441393f6104a1b5c36b124e24c41b0864a8ccf1e0c0f486808ad7285415987150df215aa2c4c2b3143e1ec42c4460d96da20722afcb6b1035106e5b5860c8833106c20c40938836024a1b7c55f06dd0b6e16d874086330b6c6a983190cde35aa200c2db0802199c6aa42c7858e19b239bc7370cd91cee163873a8f7f1cdc39d47bd9fba3fb23ddcfdb1fd91ee67ee8fea8f6f3f6c7f547b59f6a3f2a3d7cfb51f911e8e7bb84288f373d347b2478d9e9e3d8a3c4cf4d1ec51e1e7918f3a8f033c9479c477f9df63c423b9cefd1e211dc677e8f128ecf107c773432d9cbe0cb23aace6106591d3e71b8e4a8e9b38d4725474b9c6e39323a4ce091c3d1d1e7058e208017002c6fc4743801637da3a0cd5308010b6e3a082db1a511d066928d3e878f40f41e34421a0760f1a20ad03d20810fce81d904085cb0b946f0438b85ca377a005c2e50016378a17ec38b1b910b963a083f30842105417e82e51b251d061c58dcc8e7b0e2c6e543c7a07e0f1a2add0310ab519b6810866c8e77407c3364695a03a1a5239cd01b0d290b1e7fc82c68e6f3fdc163467b9fea19ea39acff30cf519667f886588e673eec2bfc7311f5510a67c48428884f3e1c213440f9f0a15fc2078f928aff15fc7d047318e5e1cc47bf840f1f1d1cc62bf8f9c8e5f3da4396cf550e573cfc394cf2b0e4f3c64392cf030cfb3bb433bc6651db1107e755841e883b3aa420e44119d4e104233acea30815199621186750cee3a843328eb08cef19dc75f46758cea3b32196ce7106590f3e73783ce874339b41d046799cd20e4a211c723084619e4733867d1ced19e633c8e848e473944390ce3d0e3f389c38ece110e1737fc381cde90d23375420bc3cb1b8510066b48318879719bc34884170802362c6b383ca8d2336cc6da466f9aa2199e6928d3a85c332e4170443b996e0b821e3c43b078e199c82543c7878e414a21dc43b0cde199c824466f878e4142163c2c7201619bc80142c7858e405233dc67b201219bc800467b858e404a32cc659200e19bc7ff4659858e4042214c429081e3e5a214c57f1f49109e213840f1f29109e2bf8fa2884b10942078f90884b15fc7cf441f883e10943328eb8884b19dc763441f8cea3b5220ec41d083e199475b441f8cee3b1220ec6751da51046208841d0cca3ad220ec6771d85104633a8ed08817102c20886651d65104633b8ec0881719d4767432d865a102c33e8e7e881719e474643cf88520f3c33e8e7c879f19e474543a1884e0e8433e8e7a874319e47444393884a0e4c33e8e78872719e4743438b8716107c17e8d8f08210e2e6d98db886330c6420e840b079e363218ccdb31b6d0b861d0865905c20e4c18c838b0cf516ae2d58043172117967be83f11ef50ade12e85e4814f0004194830b014e0ada2dcc9a3133e16e426345358a6a1812037c06f1731178e158809b0bc50556159818d02da0552323c00111c2230445045f5973617fc4d989708bdf0ac42fa85ee80eb0ac403d80748b2f0fbc2cb460f972a1de432345f1856202dc04d80748ba32e5455d87030e99171e12d815f0be217aa2e1c2b30b1116c63078b9e8ae32e640b385d08acb29dc53c85c70b8514264f789fb0bba0f7202bc05300ae2b543b4400980122df2282cb910c9216c2242c2b30909135e26b8b9e866b19743cf8334880f12cc00484070aaa15c2168cb910d2230b426241ad87da0b44248854f0ac906ae5ca81ab17c206b208fcb9f0a12304c282411b8236047a05ac2b501691c262848b9e8a0314045cf450b8a162e7a382c7f317311bee3f78b988deb1fc45cc46f18fda2e62377c00711211bb63a78b9487470e8c5cd46eb80022282374ca4717390b261648b4e8dcf001446f46e585a21592075c0eb17211a3e3478b908db71a445c846d392e62e6a368c96f17350e1604e83848d9f000415b46cd92e22e6a365c2c314191b261598154874b0e945cd43a7874e2e6a1d5c3ab173510ae161842a87530ea45cd46c7856201d2077c0ef1721039e0738b9081d303a45c840ed81da2e42362c2af00610b9e00282e683030ae40c041b183622e52361c1ab1729069e0d38b948d8306b45ca41af835e2e5235fc2b30dd9093e1278b9884a309445cc424d849a2e62155c0070555094e1298b988d7b292c5ce46bb8e962e5235cc74d17291ade3a38b948d6b29345ce46b385a22dd2358cb05173d))) (q (ReplayFast.packedGroup 6 0x2f45d449fd815a02bc26a49f991861baa127cb9904a62f3c12749f582b60a1c11849f387f220a24f6c2a906ce0fe401e832293d72b6c1ab460593de18124f3c86f0f8127965088b371619277643787c293a30aec1524217865e012c08b4193828e085c0c946c39dd63c2c76b872683db039c02e80e883d337946f381e903da0aa2039c1a900e61b0a4e6c23100fe08d20b2c2bd065104a60938129175105660ac81650d9127265ca870115761ada4e3c6f7173910061698401121e35324e2c87910de094a497c5170745236e7f387350e71233615c82ac90ff2e6c46d86d08e07193c41a443b973a10ec7ec87bd12de21fa309c9251ba62e444668d390e06165411686128e6f10ec43f467d88761cda2f2c5e5125e0b843ef89250cf91e8e2f287a2884b24bc2f284248cb310ec32c457f924a24bc2f282e10fbe15fc7ea440f8bca103a39ec9250e7919d63ef8674872724943ef82e107263bd2208c7df082119be49282e10cde396220ec7df08391d9e3ef8766871724941c542fd924a0bf21e5c2e1124a0f2a172c92505c9199617087df124a19947a0440b924a1f7c170840a8e43249417087208cdb2494170866c88470b8449287df08463c6a4e1c2e1124a1c0a340c92505c21a024dec2e1124a19bc72949bb924a0b843094417924a0b8420b4401924a0b8420042d3924a0b84169464b924a0b843258e2e8e93002c3a4474780161d1a3dfc43b0f7d0b1e21d82c68e7710ec39d467b887619ea39ac43b0e691ed649787b48f5f24bc3d744278bca109a214c5e51ef210a24dbc92f1f6126d64978fb29367192432682a68a6f14dc255840d053a15541df49a98c92193418f498f82e21b224c5c17304a5262672385928c332ad455c8baa8c1f2e5430785a90ef218624c3c2ad0fe622ec53741458f4a1e9c4378719042a0a9c0a282d4930b278c359494581da2ef407549439286251415348d1962623424c1c0ad055126065ca86ed0c33310430c497b9dfe0dac780497990f221bc5cc81f508d125de17882f7054925d65cf87a916761aaa4b9c617132925c65cc8b390e321c124b7c5bf1fcd25b61708925082e1a642ca496b850e039a4b4c34d069e2ea21acc9ef13a5023e1ac839f011e17524b3c089011617524b2cb9101d22f1c07649638106097411c45cb972201041fc85ca92bf156c39c85751239256e3788c4b0add25662c588c50ae62b5c5344955909e2e440444919914e174a3a1c9fb13de160a005c9250e8625546e989411232002a4aac38b001525060f08dbe925f3e9c5138fa8924b361c0648d8888772b5480242e1924a0b842d5843a924b2e5421d804505c1248e1fd8b90923b410c1e3491985fa0b92488c4ad091508b634c8dc0843b08741168998921f35940958d628447088c538490987d60f820bcc17902820a9a47ec2a70b321c5c27c405580aa237a475c22d043a266a46fc0350d8923765cd83590c06175246dcc2d0b212366257848a91af231453a42cf859e1b3a1fdc3fb13ca2e6a46ac0390d89088e1118a6891a71dd4386833e91a32844358489195ba246204bc5330a1901de04b807680132cd400443198eea0ab216dc9911122266c0da82ac85a70b6c1698318919f02143eb48cd8876010c17048cb9dbe3bca3c7cde50f1e379a014c0eb0052039a0f0cde503c2379a37ac6f51731080e3878a7104061dba464cfc11fa522de1f9842091370b5438c889a916b37943c58de69167383c70b48b197321c343b782010af122be5cc870d0e0a08043b748ad834a0ab22decf510b7a3d4a004cad1001122a604c80b4914b246462b891a914737943c18de68deb185c4cb81c30de922864cd81b51321227e23780e8913b1c6456782d5113705343b748998d7e0a9a44bcf491ebd01de03b86c6912b3d7c7b9489388122e4a3efce9d057e3a7a02cc0590fbd224645c899b045a247a447c86b098e265a435cc350c2e21aa446c3eb07ad222e35b81530d71222655b8abd1755221e56782d4910b3f14441cfd71fcd22064628acd123d05860b082a890ff1efc39a855b0e720fcc2ba842090fb385c716487590ea315c43dc5bb15aa246a43ac5bb15aa2462438c5fb07c521b60da86170a6a2e62435c4c7055a22e44cd485d97321c343fd870490b308240f1870490a7145c28144a18942122a369cb9b055a131c30086d2909b24bc4958baa906302fc06082a4857f0d6415f8b9a905f2b7425b8914905b22a43234829892a01041904827849e2f94128482581e60a9a121cad10d5908fe11f82431559091e1238baa90472e5405587d70d8520765898b9f0c4207d4283481b95b60b5240ac189054920465c885650fe616a4168480f922a246410e8634901b0a9430a88069017056c404c16f0d91201e0ad81830d91201656a8aa88fff1bfc15647f99426285415347eb94261faa3fac2a50c2a05523f9ca7b14fa0ab23f8cb150d451fbe0478b9083bb2e540ee803f0355146e28b851b0d451fb655d8ab28fd7229c32345cb97220a1c2e547e785761b3a3efc0350182061436247dd83fe07f415247d9886a10cc15241a7834e2fac0d447d783b20774154451b8a362e723eacb95050e056c0d447cf973e2c4c50b86a28f9700dc0c786c4860f0c1c18482a48f93287450f82a68f8f28743e2c8bf0dd5086e4ee83fb1735085610a821b14d1) (q (ReplayFast.packedGroup 6 0x19543b88f210f023cd43c48f490f5e3d7c3db8427110a1cda5e0cb9f12921aaa5dfca1b15dd22ce723859f0d0e22ca5deca1b07912b9e2dd8ae697772d0430e8b58977321a43b548b1973222c461a88ae976f2e644378aa3054e1c4c2bc47939bca1e4c6f348b9917226842c74bb59dfe24c47804bb39c86164a0cbc9a5032e26625d8c5150dc92ebe4738bad8b8224525d3ca6918d629aa5d2c79513b92e8e2dd8931122d2e8658989e4972f210c4288baa8a4f1c542934b8f8b761de43b5463591ea18d2264c4c917352da63ba8b9b0ef22da418c4aeb810603c2526c4c715d6185c27a44c9949a13225c6c7a916c52c065cd89a116012e2e3f988bd14e52e2608081090dee1c4c5b74b87943e170a55ecb9904ba093c55e871b103e1da25c2c71b049d2e0e12f825917512e0600b801109952dfe04c805096fb1c6c12945ef8c2217ba5bdcb9904b605ac1274841908221a441d42df9722048c16f4b7995be11c45584b77973e254c3554b75893a2e745b9cabb17292186732828b1cc50b9643082e516e2376a172c2e51be52dc66f28de717e2374a5b7c7c911312db62ab888d86e622325b5ca7d17361fcc5b4c5ff0991028611880a1046510c60f88431131d2d9e044828704622fcc1174b65942e2e725b1c86f10650b2e16586ce96c32e5442389c896bf087c3844055831601525aecb9107f2010407241df83be076c5d44b5b942e152458643e38bf20f8a5acc99118c6264a5abc9fb13de0f7a02ec2a90b9e021c024c05d1556012405a4b559bde1a645a9cdc10e162e546f78df103c2374c348474f87e21b32250c2eb0e9d123e24784a096a3254c2204b4f881e1a0c7ad4b4d95aa2aca5a5cb950eea1bf435c4b498e322b3c5344b47808a03ca599c08904612c06455887e95d7131c15688bd133526d62ef8a5892870fb45d4474f87ce0f7a3a5c94315350ea65cd83a9179a0eaa36dcf090d161b0a137c74f0e9638e471d8e311c4a2fec71141b98db606e4347424784de091a3dac6211626252a3d1c0c3106910a63d187b4882310a43da43a1874210421c5c38b1be521861728df48f6b26d43da441f936a3f1a20ec41d0fbe107c77447c7883a3b9229cc41d1dc50a3e5a3853917310a2e1458b95051e21845c8421184221f1a37fc1150dfd2b7600a8b009537043454d4a8991de2a22542c109150922a601088a894630434575482d8c4228c202ac0b900a9202e509882c8f97253c3e342ff8306202a17dc2fb0f950b3e17f82ce8ca30444328493d80a62b72466c9270c5624c4466480988622022004c9f700111fae49e87ea86b7022c1ad42c1857e0b02385c73d0e1504765c980990239256e4ad8b98965723bc47682a696532cdc3534b2596321a9258fcb3b0d492c760678ba8885f10bc21882a4962f1e843514b098d9e0a92583cb9f0bb6140a582c5db0d9d2c0e5898b9e91a32e7c49b8b3711a10b3e21782ce884f3dcc21346ff8dfe2e72580c7d9059d2be62d583208dff1fcc37f86e895e32e542d289c895df1be435f4aed84460ab2575c105126a230c54d4ae994422b341ab4ae78ef21db2572cb250d652a1e5438b9c95c7168407948fd88120f82328c10902021e5c47e40c3818619445c847af8f461eba570ced71dbd2b7605c818511bd2b5e20b89bb0b2a07846e94ad3892a25a452a43b5876a1a0c5cd4a9d9f6e3ccc7a58f5f1ee62a72568c9db173501465c9811d178a0482024c04900a208d216fcb9101060b7a564c8e111ce2a8a55fca0f159a1fb24dbcf5b081f26dc7b7840e957b008400c8837106a21e4628806f01322e6254fc84f153d2a7621389b51f8a24744db840f153a3dba55bcaa31065209e4138b9895570184033823480bb01740318234954f2e4426c8c230be50c663bc831895471e9c3d282a6876b3d441da8f5292df35946b1812d172524765ce8fb71f823f643de87bf0ab624742ba873912de1cd2550cb210d65182e3058a9f906e314441a4895912a109a54ecf5b1e7a3d121b4ceff06d23c0254dc61b114e1baa189c3131dfd2a6677f8c0d1e011cbe3978424952b21bc41d4a938cbe19742cc486790ce211441c4a9193b6274a0d8cb9503622f0c0d74a8d87ce2e6a545c833187220ea095c12b0db22e421aacacd06a925164a28b9095132b3c5544a878e022aec2e94a8588d621c2541c0af05512a065cc8e230d0e299e7168e4288032e4469c840094cb1cd4442c9b51109236e7eb88da915311bc45445cf84b6173a1fbc96907ed298e1b985170a1929865638ad30635252e5cf853303ea047a2a2c5451731251e4a3894b054d037e01b832081b3036406f80ab08dd167e724859f1c4638b252ecb370b610cae15d832a94b317042d280f294af056c0d94a55864a2ffc19140b7816e02e4152469381561a4c154442b936a3f12202cb95031228221fbc48d0c1204a41fb84050855294e045823294a32ffc1d34a4d8bfe0ab2525c65f0cba0a9a08cc11717a60462404c18d1011292606486a881db022c0764a4793de2642522c7a916762c32521c5f9114e0a9a518cb9b07f20e9c0444a05940a2e72516ca73188e29b2506c04f0235282e21e83248fdf2124301868e8117022c3f74a09972a12544ff4a078f422c645864a058dd2310435a4a038f522ce45864a01887a0ca24ffc0410351175e17685d6817b) (ReplayFast.packedGroup 6 0x177c4638b4517b90526492815b0d3a132c28086cf118e11545078cb1103e05246574cc5914e2fea63ccc790aca21dc41b4a9b998a041447188bf153532d65a083548293331c2f9814902a61daa658cc790d1e07040a882ad0fe61c3c537492588fa11ec0fb847f12be030c238848115be2f5c492828b109e207c0d48cc5141e331c6574925818611c423f895f09022f5c0fb847b08fa2b7c3478c2502a20c841dd83ed196a0a0449285a515462e6426b8a0f1961331e0a581690ed533160fb847b090211f46608b990f4e1e945518cc38bbe301a660cb9f09ae263c2654cbf89960b5a65ec6df055532ee0618c790d1e07043a24bdd956628d45394745973a30940a881db055a1fcc3a28bdc9973072c5e24cb7918a133c5b58a7283b70c840d583ed03b632d65cf83210776140c280851101c2032a429cb9f06e6214a659c4b509462e7c23d847108fe11f40aa84cb0a06144428a8359153932be5cf8cb106e632ba658cb9f0a06145c657c22719021322656c16b030131e61688c2518f21362655cc3d07bd2b5e24784b312762b5a023c033008d32a606481ae86db23341b64ca7924e0ab2611c8c51845311e4a18ba9065202cc1f04c2397762d045a48aa5175a166260fc0390d8a0ce4192487b82ea21ea603c5c1168d22de7a284271eb610ac2078fd71f823f9c7e9873b1fc6156c33d88b7163b1ce42ba4a9d953a2b5e4a18328953b033c54e40cb86420c940658b1c9313033c4c44a9d92862ea405983de9313250c5d480b307b124ee2598968924b06a45048c2290c30a2c41a47df9312307a200cc0708011e0649d8c470f0110ee623843a8cef26246038ad6884b311c54e42e19276301c4c48861084a1f7c17089250cee3daa48ecc471239184e60389890c2525b64c48c0712d91cde62387368bcb2624603893b10c217922bfc93b1312301c430857e8e5324ec39443939312301c43083928cdf301c4c4866e8f0f24ec3c34581927616021e5cc070795199649d8c07131221843324721980e2624390466d980e26243364423980e24ec4c484229387301c4e14681980e262434049bd980e26244de49bb980e26244dd4417980e105a169cc0705a516564c485948c972624603864a8e9326243a4400b9312002c7048e208ab7311c2ad4575988e15d2652c93b1e3d328e4c48e06994326247024c9f92763c8264ec8c11535027e5cc8b831752027c0f582530e361dba64dcc250e8a06a264cc28103b606ba64bcb370b622e7264ac7b10f66177c5594c85990a0ca2649c32907f6257c611832486b323941ac4c7b90921a6c63d82d0992323145394c8f8e26015a646c71b06a92fde23d847108fe120423e8adf12221c645078be4808f011c362450b973e142c5fb850299172d0c5ac4c89972610241ea45a38b462f92643c3d717b20f7a642c3fb1845320e364869c99031c3c53e8be498ff31d42654c7d83ee20d263dcc2518f30fec1904c7796822d2263ac039018e00c2635c039178d319e34e83d498cb0cec498887a86b3276c327835898c3193c41f495f87de20a2205c9891276301c20587291896108a0e7cc470e76257a0d8c5931c4502365ca815f0362023411b41c98392073c2e94b4f988e3edc3968f61084e10ac5a7891c949303243748c6d1491317e7228e0f0e3d27fe5ba8abb13fe2e5262dcb1301122e6a13ac27517511c8e39183a098b31ec45178b76962f2e7c58a8b1698ab1a946378b76950701940168a8298a7055c3644c4b95323baa623d02b168640b249dcf15188e3c5449d8f16988f2e6c1bb8f168e8f26247038746988738cc2cf4893973e288435748018186224c2c1426d900209b45cc49899bf607dc6fe47ab97323894718898883ef1eac0fb8b98988300fc1914bff820217044524519973614641ef8b9107e22ffa61fc3ef182930f6199832898771a745c94c37807e0d4452a4c33807e175a532cf5f14c930c62158fd6985f238447382a69857309419040df87f2037a614cb9d14f61ad240ac18b1029309e3928674984b16ac0228b94984701143474c21973a29ec5024c1f980e1a645ca81e912de2b5a134ce3904d238ea605ce0f0b26385c53343db87ba302c1ed4c1d82be06ca60dc40901760f6260ac40901760f72608cc071726353c4878416981f0a9c4a386ea914b177c4524c0d87020f52546c953129224dc54683dc9813173c12a4bf997f2301e69080c31a45301670c8e2d1765300e29c8ef697ff180c3184a65884e29925fec87715b21ab25fdc79d0f3e0a9a139c43d04e625a25fcc2d31a9d2fc604580890da1290e5cd887f148617625f5cacf141e2aba5f4c36b0ac12f965378c5b14e12f8e0c6818f09952f7e0c5818909952f7637e863297b72e7c216894a97af17cc26c8aa7008a0a2c0d4494387ca250a5eac84910692f4e3d0883497a33bfc3158f0097970e847218e568f0b3bfc4668f008ddf1e14377433d867a0cec19246db8cf21b6a1d5c71914e901861d1806107550e8643083a08ceb218433a43cf90c20f3a3aac8610ea90cb6430832c88172184205442390c2108a44fcb9100e6227a448c4ad11211ef656a8ab288773f3420f8fd708761ef47e087371f7216fc7f34bc986e60f9c31b4bc7818e014c3624bc5899e0d52467c3ab074e0af446745138a1e144c0ef48858a261b923c0cedf1df2)))) (q (q (ReplayFast.packedGroup 6 0xd6458085df07ae0fec16187a70f4a177c6288aa30b82089c0d145f7832a231449984cf06aa0f540e589fb0bbe2eb423543bb835607ac065434192660f542048b928587229c50c87c4834718b4264417f914e1f120bac67b039d04fe0c88a0f0f3a177c0bd89b2800f04fc23e8b9f173a11c423d847f0902236450781f70c9a001c1c0846b19721402003c48108fe009c23e8b9f17262b7c5ce847108f62364635864f105630e4324864d096a128c0fb8007116e132c5cc82b30bbe05d2003c8c5141e2e7c281850107aa188428a8511099e27ec6238a731336090c0038a7714f2267c18d8619130904fe23e847b03ee009c5cf8b9d02fe0e0409f850082ff11f423d8027173a11c423f848111b22b7c0bf847d08f607dc4298027173e11c423f848111b22e7456f8b93029231ac45b417f97321e943d385df02ea0abc0fb8853141e2e7c5a083550e36201c2658148827f06541c0847108f611fc240847d11b2283c56f8359118a249426783d507ae29a42ff89fb03962d642ef846b034620bc09f85f6829323141ac81f7173e0f541eb85030a0227ec1fd8621099e1b340bf8b58808b2e0c1294027973a01141a08027142e2c4c4a98b371619009e5c980c706822e7c26581f9004e0e040228b9d08f6120423e8adf141e0524640898d173a030c0228b930176009c56f8a0f090211ec0638341173e132c0fc819f0e3611f40a48be517aa383c6a782d30e7a374c6ed8b551942385c69b8c8114f6195c4e18c530e3a393c172874719463874137832d1886396c1e7841d1f9a16fc34183731e4e3cf480c83cd1ece3edc2c98b49173a030c0228b9315be283c240847b018e0d045cf84cb03f2067c38d847d02922f945ea815b07020dcc1dd82c29693390c7758e5706aa0e845a087c71c4a3bdc38f87710e4a1604658498d973221bc5a0889b149a15144c68b48996319d43c481c10f5e1eda161c4b308f6120423e847f091e2e74238886114f229dc5d882c2995f20f43b4876f108a05345d589e109910b0e41a883310aa211443b8bab06360b0c4f08b830bb2022c11c40279726031c1a08b9f099607e40134a9b8c422c9c3848241046d009e1a08b9f077611ec238847f090211f446c8a9b16822e6445b802706412e86045860304710d065ce8341008a22b649b8ba0868311f423d82d708b22e7c5ce8a0f008a030c23f848115be133c4628355169229cc38d8b9903ea2e4c06280c7033e0a9436783411939196e457865b044622b42b74c9d94ee1c5446288351516215442288770ebe15cc18d89e90a6a2454474846a98a71654116867686b324cc1ac41c19dd63b8432a8ef3193e1b0c79a81c09853058c62946eb973a22ac614417b914e23043754045973a05ec0228a17018611c423f8adf0f621ecc2ef8ae3020a301c113832107ce0fec49b8b1319333204632cb010991318e45385d497bb11fc2388bdd1739089e2d9822697bb1ecc3d8833b0bbe2b8c603832495c71ec43d985df0a9223043a547838f061e2c156417b8956127c0228b9d08f611c423f847d02f51f2e0ad843082f71ec43d985df0f522e645898a1703ee030c49b8359172611540bd83bb0642301c2a48745914e1f2a0bdcb9902f6321c12783ed07ca2e0a22acb370a661a9a0bdc17108b61d12022c48108f607dc5cf847d008a18843848b9d0a060df422a8a0f099e0d5438d817b17252a76145884f01192a6e5ce8a0f077611ec238847f06aa1c6c40384cb004e0c8222ac457172605ee0cf869c808b2e7423e848108fe11ec5cf8045070205ec22a81f708f611f45cf83810a02030c56f85ff1249115623e847b03ee214c5ce848108fe2e7c022838102f611542804925941e065449a84cf118a0d5453981cb0fe611ac2ef858a8e8b1b3c34e4455941e06541c0847f08fa2b7c4998c63099e23141aa8a730396177c5c98c8707f618c451a8ab282f707dc22a404588fa11ec0fb804510a62e745cf874516022b7c0bd8925141e320461684c9077611c423f83210652009c26582b3118a177c6324745973a01140bd892508fa11ec0fb8853185a030c56f8744924b2e7c0fb80c3173a11ec238847f090211f422a837d07762e4c063869d02b62a6c19044558a022e4c22b8455018a031c367819f054922de1be837f0996056c3fa4745973e07dc366850082eb3274551414b8bbe05d40a582271182246a366ca0f196e133c1aa81cb0bbe28c4153858b8b6a089e57182a683b71fcc539858b11761c4415641c19e9232947af8f31116d06de38d819f82b61b220a4cb9f08b2052416b815b099505265cf845f08b21b2465f404588fe257c5cf81f701862e7423d8471090211f456f8b9317b2031c02283fb13b627844f1832107be132c0ad86c90e362a6c5078be518f221142b98b3d06a90116063847d08f607dc429847f12be2e7c0618b9d08e22b7c11385d50d9a229c0a4847d08f607dc42986cd0baa089c063847f12be2e7c0618b9d08e2120456f88d9094612d450781b717c2056c34e84cb0d9e140c28088c70a22086428a8cbb109e076c0cf80450be607045078adf05320d6465b8cbd153907065cc87a70f4a2d142ef8bdc836f2e74238847b08fe120423e88d9141e031c4af8b9f03ee030c56f8bd703821d14347828b109e06bc64c81b719661b245cc869d09961e9c3d286cf0a02) (q (ReplayFast.packedGroup 6 0x7d423d847108fe120423e84ab17b6068c28a85111726034e5cc853303ea2b7c124803911aa032c29981f504b20b0a058c47b08fe12040ea88d5116d0246069802701b62e7c5ce847b08fe11f456f82d703ea2e6409f802708fa034c5cf800703ea2e64437809117ea11ec16b80db173a14a40d680b0827f2d14507835906aa23141ea871713f62eec5ac85df0c2e220448a814f03b5034e09f847b08fa140c28080d3004e001c06d8b9f173a1454058419187c218dc1eb89fb13b6274a0a5c317035502c65cc847f08fa2b7c1ac83d513f6308c0708b99099e11fc23e835907aa27ec1eb80b110de02441fd847109022b7c257849f11622ea40a5819114361c543b7876903d6170423585c319521afa0c8c93908d6177c2e08a59180e1dac0f581aa829712bc5cc847d15be223c37a85bb198e12c43b5880f0e26054c31e85df0bf217ca09fc47b08fa1404013800701b62e7c5ce84d7141e2f1446284cf15be29cc64e40db88fe11f41a2835907a9027e0ad8a9b033d0246145883c800f2b7c5ce814b141e001c5cf819119021a0c1b98f271e7a0e042df8fcd0122374c80c8fb708fe11f4327813f0292353c7b38e4f1c1e2e6471282d31dae257c3a485930e7a34dc3a682e51bb60cb46518b550ece386c6508c0b0f56397472b83cf074214e476f86551df2327c3b887871e6a1e247a487af1ebe1edc213842b1fae3f9c0e7867b1fc63f4c7e0840f1eb63d147988ca5042a2e740a58b9f03220e040488adf17260524415800703ee009c23d847108fe120419d8c1f0652132c04f84cf01b5085677581c11de619d478487251dfe3c0438f89270cae06de4e18c52835f131c2ff85d881b70acc0cf89b30e360854518409f97320fec259847b090211f423f848f15be2e745cf837303ee11c408f862101b614445808c1f15ae0f942658281052e0b7404f815b0e3606bc5b4876e83232e740a58091000e07dc5cf802708f611fc23e8adf0a0614040ca8621141e0644326864f10560f541eb89fb07f60e6427f85f7190216ec63241958c9e32220a5c14b0956024400381f7173e009c5ce847b08e211fc240847d15be20ac0db8b9317322f6c29981a30a2a1444124414b812207dc5ce847d09ae2e640a4c64d0f4a11ac1a040f78b8203ca049c933111d02460038dd303ee2e7c0138fb7173a11ec238847f090211f456f885302920dfc1c0819506b206dc5cc8339141e231407b8879103e21a443b8e4f1726353c4af814b09ba038429584cf178a29cc38d875f14f2067c265803906420c941fd83e507da033c4c48b8309860a0412a84d3013a02640498991132a02444f48247046a1864572424794ee29f44cf85730b722ee20a5c5bf1f9a0d647b386831e7a07dc4298f27141e3b5c7128b990b260b4c39e82e50e8e1d3419687671946376c5aa8ca11c3a1eac72d83cf0a723bac77b87710b021e243d787b71a6e320480c811f0c422c0432b89c318a6301472b83a1038219d4392871f1c1e1e743cf821f18f61b342ef824f02960274559871b130e131c27a8ab9156a2f941aa86d7048d1b365af825081ef2b7c5cf8149090211ec5ce8007004e11f40db8b990672283c1ac81f710a611c423f8b930d9a188438480e10a562f1438d819f09962e6446a80390b8a0c84192876b07ca0fb4067898917060a0414b81eb04aa03dc15546cd973a283c1c0802703ee11ec238847f09022b7c4af83bb0996067c38d876917ca0d542dd87f3167a32642ff89e113c615cc4228c7887772c0446a80390b8a0c843b583fb16d232643c581aa836f0e040fb8c5106820abc2e08769036e132a1a0c7a50f4e177c551861b02fd0ce62558b9f0292001c013847d08f607dc238847f09022b7c5ed85330a2a14440d188d50072032c12c82c31726015c3f081f704922e4a161c2810b8a21e44bc89c5172603dc38d82ab03d61db2124c8d50072015c065871b052e0b720d1cb9f0996056c6604195973e05241c08007004e11f423d81f710a62e74238847f09022b7c4888a0f19020924240847d08f611fc2388911029207dc4298027173e001c1618b9f0292120423d847f08e2009c0fb819510f2207c0d14195973e0524240847d08f611fc2388911000e009c0fb8853032a2e745908b2702922e7c26e848108fa11ec23f84711222283c0fb802715be257c60f84cb02b6067c38d824115362f94119828b011631e2161c11f058618843ed81948587120423e847b08fe11c45cf814903ee009c003811f0a2a144456b8c1f05860a0412c84cb10f2207c4e2815b04a22e4c0b18099087a2e8464942c3890211f423d847f08e2009c0fb8adf0966123c56b8c1f01ea0a04265809f02b606bc427883684932e646288bf71682227452684c70fe627ec2ff85d9044f0fec4ed83d883472e4c20484dd183e132c0ad819f0482092408b83391926022c3018232832b2b7c5ce8a0f19020e040fb8b01183e132c0cf871b02c61dbc3b4814d19320ab41fd82b514010526003802708fa2e7c0fb8b9d08f611fc56f85010292065423e847f068106560d1819508fa11ec0fb850101c22e7c28185110a2a11c423f848115be135c5cc87a518a2177c23585c114b2301c1dd876a8347283c2fb4149800e009c23e847b03ee214c5ce847f15be052423d847d03ee140c310847f15be135c5cc87a50f4e) (ReplayFast.packedGroup 6 0x127c5ce87b507c6183c5cc888f073202820dbc4ff08fa11fc0c8847b0a7e214c0038b95109e2b7c5ce8b9f0186188438484cf172a2aec19c8b1b164217fc0db82270ace27ec2fbc8770d5914fe27f8b9f000e2e54427853f03ee07d45cc8a948a7f11f427f847b10a62e7429f45f38dee26ca29fc007172a2b7c0c8864d0c92186c55d8ab3109e183c1f18c650cd214fc2dac6f70bbd169e1fd8c3d044d159e5ca89e10cd2159a27fcb9d03222b7c0038b9513521924427864d15761fb447184ff0bbe169c2e189c70ea60b8a0c8c007172a16d40c845b981320aa22dac84f106a1ecc2d68adf0bbe084418f87ed173913fe56f8aa5152e3252264ceff109a3c02247c7ad08af1c4c35f43e3972a2aec5a543bb813a2d620c8c007172a213c0c8439993f6089a1a2c9f7058727a42b142479176249c48b421181f626d20e4cbfb17a906465cf819103ee07d441e886f173106460c881c9173a283c38c8cb483a326944b941c9832211f423d835910a62e7c0038b9508fe2e4c5ce8abb1696183c0e88381126a0c4449c85030c4208444ae824714361c4c0e44211990e0fec263863111560ab41f786170b2e1a3c0de85a5176d07460038b9508fa11c423d8b9d0c1e2aec5a584c703222e4c255849f06b2214c5cf847f090202841fd8af90d6e032437b81d10c4221fc453809f0421074638484cf08ae223c36481d0839307242e14247927226d4235409f8f4e027a050cb95173e2aec5a5860f098e176404586030bfe0ab445c8b0113f627a44fb862116362c8438485030a52115c1be82c30d92028412342c38ac61742123c69d12860f620c8c47d08f62e7c5cc819107020c442808007126a2e5449c8b9f173a283c5e28715042106460c8800717322e5423e847b10a62e7c238847f09022f6c5ce862115762d2c3078b01098e0ab4264887f07f6229c57c853f01921bdc4c78cc103a20abc153861109e908462ef82c28323001c23e847b10a62b7c1a2800708fa11ec429847108fe2e745ca83fb15f22b7c55d8b4b0c1e283c4c086b70eee1dec37b8399118a064426389e313c2084430889f7048d0e662ef8a3105850d161a285ff06722e721a2c00708fa11ec4298adf036e2e7219ccb9515762d2c3078a0f055a22f40c842c394b20a9a123c995042b2cbc5d541b7972a2aec30781b68423131c0c881d58c2213d20e8c3fb13f62d5c1138b93018e132a0c8cb9f055a1fcc580819114e506de50785d9098e06b65ca8a7d0dfa2f940e882e28347283c3f64191899e188438440279ba606da003c007126e009a0a8c15109b102464228618804f001c01387a9173a2c4c50b8b3b1619015e20183e507b1009e0038937000e2e7450b8b13004e2cdc3534027800e2e645ce8b13142e11ec23e8adf00ae009c3268649126e02445868b35099e2acc55c8ab5042a05fc0fa8a63151621a418d853d10fe27844f485f5147e17645b786610e0e0752048c7b10a9208443a54027973a001c456805717322e740038a1708f6120456f81f715fe009c0bf8549055e132c0ad819f0862091a013c00715fe015c57b8b9d000e1ecc23e847f004e06441f381a303ee2e645898a1708e22b7c1ac817f07aa02442a489fb058612bc22a8b930b822ffc6038b7b157a06b2161c8c5122a29cc2da8b6a848f1c6c1ab41ad8c560c92069ca3510fd02465ee800680af2b7c0038b9d142e2a5c64a88ac800f009c5ce8b9f0122091c003847f090219343248b930c36034c5c9864908fe12042ef82b3099621bc389805711a9034e10a82b3099621bc389805711a9001e5ce8b9915be009c0038091173e091c16181ad0c9a192430d82150566132c19c8b9317b6145428880d286731934324861b0e2a1afc5f28a37156506b623f8471173e091c04886490bbe0acc265803906420fb41fd83250902009c60f8a97173a193430d8b9317320b0c0d68c3907020dcc003847b15be07d408f8a8b0c4214444348877130a034c64c88c50e2a2e8c5f289e90ae5034e238847f090212ac06943178c062c9c2b585d5114e26ca161c47f090219245078b9318d6132c124c2b30491091e123886f000e2a2a124c5df042b193410a89b2848f02445ce847b08fa2e645cf81ad05ad0856235817e835b1924326861b0a662f1438a89b30bbe28c20d1c3fb13b60f5a09fc9db0d1d0246003809110de2a2a06dc8c518ed02c664782a6813f18741f140919732164c712813f1092383c3a4874d173e11f40138481109e370417e82e51946386c7188e470eaa211442a828b15be036c5ce8fb7203202445078c810b7e3f340fa83591ece1a0c1b98f271e7a0e0423d847108fe3b5c3b38bf916a632846058e5d079e14e405888771c9e395c1d08edf0caa3be464f87710f0e3cd43c48f490f5e3d7c3db842708563f5c7f381cf0cf63f8c7e98fc1081e3d6c7a28f31194a027c60f80391dd601cc77981a2813f132c0cf809f0e362f9453b85650ae60c6c4f089e90bea0752058c13f10aa2e7c23e80270902213c1458adf01b62e740038091141e32045cc80b103ea0e041b9847b08e211fc10a8b9f03ea0eec01c88d50c420c8419281ab0b8a1c240d683e5019e1dac070852b03d62ea210ac4cb033e027c38d8b0117ca0d5453b8a79167a32ba0eac6410d95068e4bd8f08827f001c41a40db804e2e7c0488b990162))) (q (q (ReplayFast.packedGroup 6 0x236a34ac6590ab61a5420a8575078d108e21187291aca358c4b78eff1e021b644664135909226cc41a4133826604d232dcb9910de1c6432d4a7b8d0e3892444c8890ce922ee53d88bb14e51ffe3ff8632952b04f409b813b130d1f8655887e1116d2a0647288b6924f107c7eb4361924e0d8433a856711131d2c39247979e123bfc6e08b950db63c2433a8f010e4a249c1b085670cd9076e3cb81da8fbf34dc6e088890b2a00143ef4a1b914625ea503cdc1172a1b6c5038675027204ec39286570cee1c7a503cdc1172a1b6c78486751dfe3c0439288cd0e3e25bc33b4a019dfe3c045da8ca6938f19d436dced70db505460a8868e8d87329454c86c2938b22dc5ce49b581762e4a4c7c4ad0b26390a4c6c0c310652626310811e852b2e6414a82dc930b396c1e749738fb20b5a41cc795109220e21e1c54d07da0f0a4aec7d9129524964378aa315152406020826c91a7186c55848b99bde328245bcaad18da2aa2448c61b1561223e5ba8b651561222669b8b911b822e542ca86771146195a441c34b02c920be3338de6901f0be413647e39e1232923f0c2f916ea09b21aec35d17051f6e34885948f9f07e40fd82a48f8b0a54155424d97e609323c5c7a9151508ce1198be104691dde72787768f03165470c477b92860c9a3bbc47f0f011d2e2ca871e8e6f21bc54587e3056e051455446f590de2a2c3d287a70b320e5a366c6590d771a542ba46818e4e1e1439446698c322ac231ec5df0e2a1da2311c40f1dbe3d6c7798f450b0b3c246528f308407226c10145679bca379c0f482b50f0512b670c84ac8a7f07dc0fa8b9909ff21bc54543c5885640641e244d391aa0a92258c3a11c32395c256ce23150238b462f44819e8a26da23fce5707410b9e154843d05cd11ee2ca8e191c5901e603c86c688e300fc1a88324880310ac1e2cfd71fce1cd40e74135826a2ea21e1c28917610f061e08320864f0ca45e18326866f1a0433a420384062bb215bca0f17390a3e3db842b11061cda0c8ca350b21056643788d280ff001c5c8847f00fe257c5ca407f8322134c23f8007172201fc4af815910de2e642998879172611c426a81f50c462e74147804304d90a3e0fa847d08e20a3429989ef11ca12ac24f847b15be2aec26184ff09f20b5c1b581291122171405d83c5023505665ce847d08e2001c5c884d3051a2b7c0c884af171e01fc4f788e5172611fc26a84ab08f62aec26187ed1432286c52583ef13a60cdc1858829064227544ec85ab006e13fc0ac8b8f056e223c5988b3f0ac61c643b741598996140426b828f111e2e6203fc4d3172606440038b9108e211fc26a847b090211f44af826d07de02ec2d5802b07b210044fd815910f221a443b886f07862e6429981fd131e271412580c900fe027404c82a9000a13d44d289a3133e0c6444486ba82b311f423f8471000e2e442698b93032212bc56f8b8f02b22a5c1f780bb07b227ec20084d504da00ac2d5895f09560a345ce84ff098e0adc2c789010e3212c20acc007032211fc5c8895f08fa11c42698b93017610041f783d913f6135413685ab095a11ec2408b9d03f2056455d84ff06d6220215bc1f9173214cc0b882b7049d13fe3ba86fd0d75134e5cf8adf09a62a9454b8c950f9e2e72269cadf173e2e74261ca170fd90bee3998fe285071cbc7e141db8e2e2bba0c8c007172211fc0c888e515be257c5ca81a31739014e02980b905f5070649e84ca8323070425b847f000e2e44238819108fa2b7c14188c507de13545a08b9303a202ec20083d905662e744fd8a0f03b62eec49885df123d0a0e5cc81f5032207040038b91096a128c0df81cd172611f4238828d07de11fc05d84c300ae0a0c5cc43ff806e1b12146c28d07fe2ec2209c3390e550cde0fb883283832b7c23f80071722257c5ca81c111ca068c5ce41c1800e06445c8847108fe11f419b81c103fa2e4c05d840184da00dc2664337800e2e445cc8b9301760fbc26141c1800e2e4423f895f172a1a646df800708021cf417287471946374c6ed8b55194238741378e4f065a2e44209890f1a9e184c70c8c431cb60f3c20e819108fe134c5b68f270d063cf47b38fcd1a7211ec238847d15be3b5c26a826d07de015c29c80cf0b560f6460d84c313f6038c7758e25118a3bdc602872117461dc472b858107421e2476f8655193e3cd47a48f5f084e104427f89a5134626844cf84c70b0a0c6419b85930e1e1edc43488770e4a150c444867520321aec0e086fd1f7113fe46284f50a6a266c04e8b370e12181a141cb83049e14ac0948ba9052e0a0c155441389a6001c5c8847108fe11f456f841289a7001c5c880bb1725130e23f847d15be0f6460d89fb1845104e26a83ef08260f6220cca21166e281a209c0e3019e0ccc05984c30826106426944f98a560e66288870886731c9c394426d87de0c820dbc8ab149d046608c8b9283232e7c64b414987b2160c3a740e19c7209b471d40a18e2a13e2003c4ff173e06440038b9508f611f4326864901420e0423582d701c214cc5cc8b9d0e2a052430d86f70d7d038627f8b9f08fa064423d80a107020b5c267864d08d619242cc871506a902860038b9509fe2e7c42780a103ee07d45cc8a94814314fc310847d08fe064406184ff173e193c5c98007172a1204427847b10a61c2407084cf036e) (ReplayFast.packedGroup 6 0x64617b81908aeb02042f140958c3a21c203cc09500f1150e5d589f7122d12a62d1840e8877278c55043ed97ca29cc5a1863a87bf406421d43bb830a060c15243a1937a19d2141c25104aa1c6c5e241c785d60fbc61f8c13183506460c28c6a829706445c8414585063f4a071c855108a15ca048cb95012201041f78b4881b72394554409195be2aa469b8bf916a632845c8814503a61a0c6e08b9515be0eec775835911c63d9c04889b31a9e2e7438a854301b62e645e28ed705fa0b943a38ca31c3a09bc3d587550ece38947f78c810ad62a547078c0b0cae07d42c985711cba19dc727897b079e1c7c79e8e570efe14e439283a11dee19d476f8f0d0db6327c65287871e6e1e247a48f5f084e10442ba4091973a3b5c6e082fd05ca1d1c6518bf916a6328470e826f0776036c3d587550ece38945cc88e917220d6446282f9028a07340e98fcd0d062e5456f8fef0b7e32041f68c0b03ea39741e785390982406404883bb11d2130480c8ed71b820bf4172874719462fe45a98ca11c3a09bc06d87ab0eaa1d9c5cc8e25028a0fb46058e5d079e14e47758ef70ee2383c2c985bf17220d647b381bf038e3f343418fef07ce052c7938eff0b023c3464f8f351c9e3cf43c68f491cae3d7c1d084271dbe104477987ef0f6e32943df8f310ab63d142548f5b11b5024619380cf15de0c2c1e180e3019e036c5cc81f5118a07340e980dd06ba190c1298255099e2f1404e89950ec226444d1899f106e27dc04840e387be27ec0718ba306ba17da1efcfb707bd17de263853504a50f7e7b383df06e63cf4793877689832b8c45644a9a0860f1a1f6c8e311d22e444248bfb10690eee0a28b9505f20cec1938907095213040e681d307ca0fb406d8b99118a07d45c1825304aa133c1dd45a797322d04437895a862b21bc3ca883e82970c540a54559967a17da200c3f10ab2089a18bcca70cdd05165ca8aef028a010456f880f116e2e720a2c317028a283c5ce4317973e2cdc2d88b9c8323321419241459c9e2e440c883171dd619340a28adf0c861bd47128b9d1dae370417e82e50e8e328c69b8bf916a6328470e826f065a1d9c6e986911722353c3ef8e191886396c1e785391dee1dc46028e5707423b7c32a8c9f0f0e3bcc32483970e2a2f9455488e30c9e3d9c3418fef190215ac54a8a371c1e195c7db86bf0b261c7c41587970e4a18f4652867511ea3cdc3938f010f1a1ca43d78f330b4e100239bce430e45169e7a58894862f2e440c88b930c9e102417580c315de0c5c1f885590b4d0c5e76b8dc105fa0b943a38ca317f22d4c6508e1d04de393c19687671ba61a445c881911a9e1f7c70c8c431cb60f3c29c868b0ee6030c32782eb1726102445a8f270b02051456f85930e6e38946028e5707423b7c32a8c9f173a2aa45c8864f1ece1a0c7f78f27062e3cd4707878d0e3e1c9433a86db194a3cc47a58f5f084e10444718400916b0dcc55244018c9a131480c8400832306445ce487b955a30120c8ced71b820bf4172874719462fe45a98ca11c3a09bc727832d0ece2e440c88adf155223a437a87ab1cb60f3c29c8eeb1dee1dc40a288e3039238946058e5707423b7c32a8c9f0f0e3bcc2c98e0f098a40641ac8f670d063fbc3f78ca51e6e1e347db87af0802225479e8f4888773d2c21d435d86ba173a3f7cd371722281c6a7443b9ebe109c208843b0dcf103c2d1cf5b08e33cf47a2419195be2aa44718b9505d606441f8833b064d06463418ed71b820bf4172874719462fe45a98ca11c3a09bc727832d0ece1a2c56f814517221fbc577887b0e6e1eac72d83cf0a721dcc7128c0b1cae0e8476f8655193e1e1c23886e71e4e3cd43c68e0f0b2607d46e98691032222d42d18595194a1c7c39289c68b473d9c55488e90b451b9e1758b4488e32e54175847107e20cec193447181ba3b5c6e082fd05ca1d1c6518bf916a6328470e826f1c9e0cb43b3868b15be2e540a28b910fde3d9c43d87370f56396c1e785390ee638946058e5707423b7c32a8c9f0f0e164c0fa8e0f1552374c3488683032222d42ca871f0e4a19d436d8ca51e6e1e3423888e90b4511c657783c303ea0bac23883e70a2e2d241938c25019e0d341a58b8315f20a2c5f08a530d1d168e26290190d063fbc7938f311e963d7c2138411080106463218adf15520bac6408b91098e168c1f388e90321168e3738b94832317640c885f90b4521ee5548b9111d207223f7c35917211b9e5a48327184a0d4c5c884c70cde0ad42ff81b9087a176414585c68cdf131c3f986e7055913162a488ac82bb21ec43a815d098908c60648230800b00142e7434386e60d0a32dc66f07410ade3f78b90828b2b7c15b8b9910de22745a0865b028a2aa2440c7f314e50f464f7888087830f441e04b4995be2aa457782f906412d161b983e719552be62e3851700b90a3e7e68b9d1f6e16fc1474af78b2a1c7239cc9ef175d1c8639087250b2510067e685bf0f6e3edc2004575a0323f345ce85bf0f6e1efc2ad8415078e15d439c87351fce3f5c7db842a89430dcc250419194660642577cb7516f2283c5ce4a3191da28c2373c8bd11561b9a4adc71912b52bb65a98ca095cb3c2c652469b93c21a6a56bc86f15152af632e8b2a955b29ec7214aa587ce0f7254dc97711a92a666b281311ac5236e2078575083e)) (q (ReplayFast.packedGroup 6 0x3d605d81c107ad033e02083ef01cd01165ca804500822b7c50787e08197145c0448234812314a41cc4045972202440228b95019e2c4c50b8a4515be22dc4478ab105f223a45c980f50a922e640fa83c306b214cc0e684fb0866113c21a869d049e0ec412f8259081a032c01c82a5097221e454541cd81ea2c4c5ad8b350a922ad455c8b9903ea14cc50b8a63151621a429e831b13c227a42fa887f148628fc35f870718ca0666320824281eb238c3a240cf9726024422880cf17222b7c048849d173214cc4a581f5043e117c12740cf808a02440678e4f17220d647b38eeb0d063fbc07a8b9115be0cca07acb990a660b5c1be81f516f638945ca8199039a03d20cccfb71e7a05c47938ed70b26370417e82e51c1e386c7188e47130a14e4005826f0ab63bdc3b885810f121ebc5fc870b1722374c3488871181611fc76f86551de621ec0cc8d4e81eb0bfc13840cf9dae37045fc870b1722024402282fd05ca002c5ca84bf1ba61a444388e1d04de393c2ad80f5042e2e6429984a5097614fc067829708be0b7207ace4f0d16129425d90191dae1a0c56f8fef1c1e0f0c29f80cf1c2e3cf442980f51c66167c7938fb704ea261429c87730b021e241ac8f670f5e07ac2ca82e708fe3b7c32a887b1e923d7c213842b123a103c7ad8f451e621f8c33c8c270666389438f40cf85d60f0c06789690ef5011623e8044867b3f0c7e98fe90e6a0b1c20a83c70d7619647f28fb70e610cee5a088c5174d0b9e7078e170e3a263a164cf4b1ebd07ae6f281eb1bcd0aae5cc853303ea252c10f824e84ff383c3368c2703620e82138cb9903220a9409ac1ff0269090e36e86ca842f1e5427f41e7967e090a0b8c5171295037645b87e111d2186a022cadf172a271417c804517222bbc48040cf8a52144408f405183ce0aaa022c051008a21240618adf106a1e743cf85df116e2e72022cb93172a2b7c04889c505f201441de832706763bac47188e9042e2e640fa85331c4a0f4c7b38c130a9a2e747278fef01ba03140638b7b0fb21ed40b88b99019e2f9c0228271049d05c613f888f0a922d6c4c6887902e109fe06380c50fb202ec4a585171e4e3b5c2c98dc105fa0b947078e1b1c62391c4c28539001609bc2ad8ef70ee216047db8bf90e161a0c6e9869110e2302c23f8edf0caa3bcc43d878d0f5e06646a74273970609c61b1835c833334dc5fc8dc10d22383c76b87df0e3e309c3938ae50332109210bcc1315be02444e282f9173a0144061809f11d2177c1a0861b11a60acc4c6886717262ae455a88730d3a0c6c21986cf118e163c4f4861916362cc44ca87e50fa61afc51b82c883a709cc13889688167008404c806e80a302443e88051016504d65cc8299097104be5cc8bb28167180c56f8b9d164e2e640fa88490a66271447488e317f604d45c986f9177e11b45c240518fa22e645ca809106b207d45ce85331826153456f80dd138a0be447480b3008a130456f8b950122271417c87d100a23bac1ac86831fde374c6e082fd1bb62e545cc81f51f6e406476b8e4f0b2638941728e0f1c3638c472389850a72002c3a6855b1dee1dc47b3853318262e4c6a78b7b05a61a444388c0b08fe3b7c32a8ef30f0e04bc45a83dd1e4e0fbc43d8d370fbe1e3438f87af184e1c9c5728f311e9606645a7417197320c9c190830b019e00e41ae824f08d2116c0b88467161101165cc8be703a6129c02240b387ca0f74059832683331ca450d8422825f2e640fa85331826153406e83b708060c9c0678b83049e116c22781710d9e252c288860717522f3c07c810b01360a0415582a500721b140cc832080a30d645cc81f5173a14cc609854d15be037425f84a505d61d1c13f834707ba0f944e28b8311d2242c4818907105e1c6c0b8876910f2014409782a5111e00e419e412f973212945c184bf180207d42998b9302362dec127871b089e111c3b4894b10f225e42888217013a2ea44cc812f134e0b9a417c24f17251f4656f8333173912763ca86031092027c5ce8b27138a177c37c8bbf15161f443e6409f8c92027a199c86f138a2a2c474834084ff0bac19983b7064d09d671c8e3b04fe09d2212d019084903564178de4817b37943c18de680a32e645c984a5180212ec56f84b901361274223816b08d2014401f8063014610f415482e7064e035405e449d97322e4c15884b9013622440b5846900a212740318a0a919f1024454c4cb0761162e32680fb0b151eb65cd83f9119d10064ed84008eab04443d68b88883b1d5420e432d865a10723b3c7550ecd156e1968766882b156c20a43f38ab60fca3c3cc9f0f0d225664f8f3690f7327c79a438b8716328a172c2e519450f3e72e83ce90e337c465043f789220fda0cac0c3032917a614585e882f7284c0bd417f926a05fa27cc4f9173d084608082109003193c400486398b22e7a41fc49d1935203e62a8b9e8fdf03ec5ff47978a662f1237fc1390dfd1dde07d8a848e8f004456e4725803e22a224dc28b10c5076e50a81da8787126c1e1472194922e7238bc7a5142a1c5c2e144ad90f612b233ac7210ce91bd67a48a648db7170443788868c7b2e643d3861d10de15122fbcb93024a2832098c07b0be1013e0278131065d07165f281c50c6502460488a0f173916c614588348b47026c08b409181222e7c59b85b11739) (ReplayFast.packedGroup 6 0x1cc23787408c8f139415385250c8d208e5c881d90fae11bc3fdc08512891a7e34f890a8e4b2c54398426b8e4a09941358ba88e6325244f247238c9e030c4b58b90863721a443b831a8daf1c5444c46d5850e173c024815f0b6d09261248b9e8d8f0a2c423884916ba2e52033cacf1561017e5cd806714a2017a35ece170f5638cc45943b795b60eda32dcb910c06276c26c43a593de2394462891480bf019c02f83a48c971fcc4628a728b6b0aa42e78cac8b572e545c8804103da208a2c7ca99055112b65fc873d1bb622e470c864b095a06c20e7cfe70e6a073a278c3eb09390c1e03f8306894b19b425243a19c4a0e82210c2a5060e2f1a203cb931a9e243c4e143f587ea248a1fdc00d087e020436341e983d21a645ca43f78f521aaa1d8c1f70f4208ca1a8cb9f1292187a197cb9f166e2f0218ec8c519150b9e5c88089050e2d72168c9d9154106c65fc873d1bb622e4348859505ce383c336865b03621c8a13bc815092a122a018c3010061092629982ee843b0fec6434079854a1f3c05b8078817302e436241cb89961b720dccb9d11563082018cb9d006221620c6c5490d45033e5c88287019d049e5ce8abb141e108208dc5810f1100c62ab8030822f2b0421d403184ee2e640938b91109e2e741248b9300b60a640e58a27086e10e419784090d3a063408b840102362aec04e809b0842176c01885ab05a206e436f82ad0cde23ec10e41cb973a283c0938b91109e09dc5cc8b9d04922e4c0e582d9105e2aec21084c7172610245cc829900b607d455f890711d213d429a84c1013a0b5c125811706fa0c72197c38112661b7218ec16d0d39072e5ce8b91157610ec0fa838112660c4449b83e5190e0b5c2678835141e2e441fd8b9d05b220bc55d856d0d7a165c2d286d70daa11ac0e589588493213c25b80c30c9e19245c9819508122f8c1bf837d07b22aec12484390bb60ec401885ab157e16d435b4277824e2e445ce855704ee213c18e8c5110690c7613b884f106d09de25b80c30c9e2e4c0ca840907022f8c1bf837d07b2092451385db04ee238c421424997261934324848b0c360c745e382490549049e398890717260d445cc805308ce155c5c9835117320a6402d8127013a102408c412786a22e645c981c71266163c4d38b93053207d402d84b7081202ec46287fb065e2d64278848b024e133c27c840707ed0a362a5828c8e632e7456781a28b1f2e4c48181c686a32e4c0e389ef06a22d045ce87171726071c49988c51776163c5ac8c2f013a1cc24a1c3ef099612723fdc3ef17c61272398cb93038e016c4e9840912c2046443c873086a32e4c0e38b9d0e2e197459587fa83a70d2c1a881d2853f0a7c1df42cd859a0d2c1a4491d830e1f5c0eb490b80aa0a923c9c83107ad1e3e3c787930559240e4f784f48dfb211c38086b888432e7437e8a7d0c6509de210884283a709dc0e94843855e014c4218b909203284c21041d19682074235ecb91037215b416c882e8adb2e743f986bd0dd615b247acb2b034523ae2ef81a291b72e7c3d0868796321a1a024c5cf00920aa2122cacd192909061208245046d22464278890919f2e7c3d48b1e912326cc41a48859286175a24cc2990931219e34e83dc90bb2e7c3d08b2490b32e7c49b8a5c84c7098c4b446cf90620fbc1f0427b8f4222b20c7c18f0d9d09de13d8277055121462ed848a812310b4048477b97320a643bd42ff83f20bfa2f4c0f90bd1210e38b809f054d20be2d482d102d2260237dc8110aca17fc55346f18de21bec6288b9880eb07ec03a47fb92661c5c21140ef810603ba3f2c8eb05591f8659388dc8fa72cac4e940498106012235dc557014a10e435d420983c6082437847d191ca2afa398cb9d1656068c41b89d31596275439847cb815a173a3bdcb990a6605cc1254769973214cc4c54747908e1d165fd88348e63214442185731576283c5958ab3140a2b1458d8b968e53385c248ca6708fd0b6624a82d8851b1244146471d89ca27e22d1cb9302462dfa0c6cb93031e0634152869d0b451b762048c668d9f063415246bb90621332343c6a518e61a8a32cc8490c9e20d21e7ce43079d19565398c4914dd054e0a982d08beb01041f780e88be32e4469c8c108b3f3c343c3427f984e1a1c13f4547939620ca111cb9916721c642a3897111360694111457987de321a2b4c1130b79085e22e821689f721bc27d441593662f52111ca710446216415643c7882a0f1a294c99718ae265227dc84918c112ee2728a02868f2e644378795068d01160228b9c8973014c26644a783ea298a252c72314f6196a24ec0bb11f911f63e38ef688cf07d421c85db099604c222fc003098d07fe0ff85f085230a44442434797321c343fd834688b715ac15344518312067a227cb37099e0702223c69d11f901fe0c487ca808b01fc0224433854e170416ac86f05a9109603982a88847197c32e8a4b0ff2108645389f887e70bd44af43e58c422c4c28143d3966e32421dec3f308410ede38c833a87631a7463a88ce87331e84424870286c31e54437883c86bb3b5c3f18ae51dfe3c041b08726868f15e461a885c8683214c60b81c08667305c281427585d623f20bfca1902fd083e143820f01c909c6169869084bf3c3443d42439e7a1caa10fc373042f0f9c64341cd89960c320e0c3730ad1))))) (q (q (q (ReplayFast.packedGroup 6 0x63637d8b9082eb06345cf4165966e266a0b0c2bf071a08c42e941438a2e07d45cd808907460e9c4e680ad009104de38386f31131041e3d08bd482073f8c80b8174801321dc00440e986022632068c25b03b20602054c5570a66129a053cf53076a0582012c0251725023609d8137159e2e2a012c9491fde0bd44a9893717360f9c643855718d22e7450b8025007f1e8458a86ae804b285c0748b9112a2253c4a48fef05ea254c49b8b9b07ce321c2ab848908ee050c634803f126e2e6c0128213010e0204110820701a100961458a1702862e6407489491fde0bd44a9893717360f9c6438b9112a2253c2ab848908ee153c2aa8c69011a27ec5ec84090bc62b540758025142e253c49b8b9b07ce31a44a985c50b8215042a482b31516256c3af83a3170e0aec2698b94804b009456a87b10a9226cc2ef88a514b203cc5ca8c250c4a29542e78364804b2a2c4ad86af106a029c43b886907462c4458789b305760acc152802514aa21344628916814f2e6c4ad8835074626cc15d82b3054a1b1446a8c25172a1bdc220408d851603a45c88951129e25247f782f512a624dc5cd83e7190e122423b854f0aaa050c5cc8a8d131e1e8c2a485c10a921ec40b2827306c900fe01f81f712b61abc0538c69142e07dc4a8894f15aa0232053c1f717322e6c15389b311220abc5ca861505760e8c1058cc30351023608086d70e2a28ec46b403f942e03a45c88951129e25247f782f512a624dc5cd83e7190e122423b84830a9e15540a18b9918d213547f784770906153c2aa82f517360f9c5cc80c3011a09cc22482b30b5a1a745ca82bb0fce0cac01f83a90152173a046ca171fde11dc11c8fef091211dc241854f0aaa021c5e682370192030c7f782f507ce040c08382b30b5a1a7404680a6847308d411c895b0f6215247f782f50bbe030c1f382110b8220945ca8c2502b6074c19044d5951a27ec204857509aa3fbc17a8b9b07ce09cc2cd8fef05ea2e6c1f382b30ba2213c55d86f70bc2309429686b68bc33fbc17a8a548ba32e6c5ca852d14a9166e4d9844889ab2b5407584d5142e0acc3d8873f1516256c11b805d0192057c54e86bf0ea6174226ac2a71366177c15785c104221ef40798915172a20fc463815b09a914b65cd8039007e0a942e782bb0fce02a41d44449854e177c1918c250b8203ca1afcc250645074e15d869c814f0aec053410795aa0a9c10885c10fde023431581648207030c7f782f507ce121415382110b822e5404681d302c903461458a1701d22e444a8894f12923fbc17a8953126e2e6c1f38c87091211dc241854f0aaa050c5cc8c6901a231a42f08a8d0206041c23482550e360d52068c0d105163fbc244847709060bd45cd83e70f46030c3d885490422177c2e080eb02ca2e54603832103560aec1af8c8281a32a344fd840308122b5407580d11fde12242418431191a1b22068c73f05520ae4068894f055e1b1446a85410a9230945ca8a8b106a162441087531301034615282bb0fce0ea41908329118e30945d1859b132602743a082a917322dec234852d08920a5c5d480d10b691d062c382a71366177c07b473f8616011c4e845e1821e042c2348c8d04a90d963d885df15aa08440798b95184a0a041d881ab0a3a03444b48ba906ca1fba0b2c323184a177c41240eb97360af40b280af815e0ea2074c9491fde0bd44a989371736050c4a88c69129e02ec4c68a8d01d215243d885df13f62b542e088c5122903a65cd8fef05ea02ec1f38c87091211dc2ab8b9901d217841458ad5173a285c1438b9515761fb407585de8bc3178450b8b9c8bc32e6c3578621105a2e7462d8b1513fa0e8c15d85e30bc200dc2e680b88bc30a9430a85e11556179a2e6c0ff01e103ae37b85890ea61ae2074ca8b10762e6c1f38fef05ea02ec643848908ee155c1458b9b01d2285c5ce40e98d5e188441689fd0e7e03a42e68955006e03ac1d185e308de0aec2f082a48e7f2e445ca80410e81050e46281428dcb0aec1d14637972a215c4e44441972a1adc55d8b9c87b7153c37241438f5225444a78949126e2e6c4a98fef15ae21bc5c8883310760fac4da83db13f6050c4a989490f522b5c5c88fef126e2e6c180898d1725050e56a814315aa0a2c3d48b91136a2e6c5178457019211041458b9b07d63fbc31b848914121d545ce444195661cfc2204143854e064c0a1891488833fbc2208489141126be24a8a5493572e6c28b83730745219e204886681b72b3454980da934f20dc6268832932b2d0430b8b58931f030c32783dc931b0fac60a498b83ee1ea43d085eb173125e655d8041172925d6061864f0b9525c65ca884f0c1d25ae6048b98919f2e7c4a488cf18de25d2358c7a1162a1ac20ffcb05054901f603e81fe92c327bc59b88c5129222820e9c43d03a6257e043823292b7188428b86ae92b32b0c5ce47db9ba62e546df86990fb5248e24f84ab0251161e5128acf0b0d19964d589af1755019e507806685c3199439782e112171a0c794490395b62e9a242c7b1090903a63d087c2807b2e4401e812501d115764f7855c8a7727bc29d45af9eba103a26ac7e70549052e26a814a86bf00bc2d7408f93b6023a139c25b04ba09cc1af83670551017e043805f046522ce24a8019003630ca232c465049d210e1438b328ac323342b047419722) (q (ReplayFast.packedGroup 6 0x25e437d8a97092e155c06184c108460abc33f81890fa927d61fb89748df72cdc0618a21159a208437d814711c62e7455d84c1172a2e6c24289b30b95121638a8485146e235a1d0c1f913e909fe13f83a08cff0bd4266403b90860a1c0af82a908de00ea2f2c96f153219fc32b4279845e09e4382457f8afe17947f24a2595b610ca46dc55711b506960d287f2914b010c1364809857e0fca27dc1110a8213ea212cb95057a125421246b78086010435b46c3914a2e7a19dc8090d921c6c19d414f829e24522fac5f5172105be36187e282db1c6c0b7816d196a2e6250ac953173d284e472894d06e62b444e949c58e32240a286c5170aae10b428647278fc62b946258726893b0fbc24e4741938a2e6a358cb9b138a1f3a019c0330549147e08680fb0212292c3a043e9972201ec06743db941e18fa1d7cb370d610eb61d783ad03bd0a2628f828907d20f6a506c2f50aae122a0cfc439033d282e3278a9e856f2e4432782b6940f2e3c6228ae6900701f42ed444996862cdc224412b9aca358c4b7812b0f09098640182611731281615f852c90bb2e7c49b885c94072e5455d82e293fb1f640e649c984e629524e3c4c710fd229621688a4839f10ac0e745b782be16da4e2c3f9109926f604489bb824a00ee01d80f0933b0fbc1758c1a9337285c32148a982462baa42ac041092a0fbc17a80aa816f02dc07848399ba61a64221480f8d7a261209fcb910c9e04fa3efc933129a2e6c28b85078a0e306417745278a4e191a013c0270e3d1dce422885517551dc64618c0e835306a40534691972a16944c04665918a2b6c5d746138cca3d4221ac8c5148d0bfe21a82fe8b2b0fac3c944ff8ee21dcc6258ef684af2e4c12b44b197f21a4212bcbf91b822bb412b85951ba61a442588d4f0fbe243c30981f709fd16ae2a685531751165657682570a7e37045ca81e10b2a2e4469c8c108b230644454411980b6102408c44ef8c9e20e2258cb9903e904be097847e88ab24cc54844439bb622e2133c3ef0f25095e0fa8e4f096108f6133823d04ae2eaa1adc93708a904de080810902221ec409b41bb83760d6a197ca11065d039e2c883f101cd06165a1895309de203a0c1cb950b56060c0c28442932f2cdc49b8b0c827f04fc5c841ef83de1df45ca496d94da31c45354955863216a43a8494395aa2a0249ece311c8d24864368996923f283c5678a7092230aec41443ab959e0eaa32ac7f30ca923d655d8ab091e72aec55848e785f20bb445b48bf8d322e52207c40f173d1ad63908a050d6a2dd40d348bd8b8e12544598883055109060cf815b048110ee42a843a829f053c48f48bb942222ea458cacf11e922965cf8533089107360e68b9e900f05b440343bf896614c41df488f96ea2aec0ee485f96ea25e4190484d9736022428b8212907f2394402482f973e1ec41974351973e1ecc1a8482d8e021d42412c2bd064d19de33b8b9e8ccb19947a9435f959e32020d9c5df06bd01b603681b290432b3c554481981920b8a409cb43166e1c22050c79d144a02823fdcb9f144211023f6c8ef01e51abe21686ae8ccf30bc4f7891481c3379c6f28e391c76038440986668fb712541768c36839f3f5c3dc81ce8a77238429d47a390922fec41a474190de2ada195c32b17291cfe38281a50add1c765ce8a0f150d1c1e30b89a5133916de0fa85b68df728845678ab08dcb2b342ef8aae8daf0a9c45f8c0e8d8b07dc3d0830c8cef285c33b46a18d42000c05346af892a1aba2a2cb990a8a185c5a087191162226c15687f3117a29d2357c2ed12211a8e18480468cef2c54182464585ea09da31ac3091279189621c84ca89c3188427086ae81cf1b4443f808b01cd15f6472857c8c2b2b341e942d980620b645ca421b929227bc473865f0436274a025c04b104d17d605d896486bf2884126cacd1551086e32f88e70bc60bd410d88c513de28845668ab3092e17041a9424b849a092a1a9c915124203cc1a9835e8bc728845668aa8881f2cdc2208c4f0d55090e20782431eb917862ab83010b3505fe471817e86672e7c19985068ba7004400785c5187623522e8c86f1079166e1b984f083af0a6402d81d68b172e4423787fb055115ee5cf85410c3d009e5fc80268abb25b433b8b948ab31d3c15f83208aab2e6c0898139098e24dc36841c383861fca296c2ed1855129604e855c87170e2c6f282e505fa37046df8bef1bcd0e3e5cc8261103105861c78160836312940d8450185d6250a234c82f17290aae1558b9e884724cc211428388d20a0a054c42d015112b64dd84ac8843063c21042459442091227dc10d0e39083e1078b9089ab23cc31a44d3820a162a1fdc1fb07f502460488b9e87fb17d45c842d985da0b62148c3fd0521025649c8094838307045cf434186822e7a267c79509f5122656c855882e305c45cf4477892a223a20cc937083111265cf857b0a010c165cf86af18d21a8a181cb0b173d01f61bd807c80b30c0c02c411790be045a098c1f3026101561828054813f24e404f40a7814e3d42220cb29173d0fde2ab82f5043d0ea6011801f03d10d965cc861512d50cae02087d484731fcc15688bd145908de50b8b16834f069c5ca423183ee188457a85028443133c32242138dca2e6a103ca11165107661fb8b9e83530ae4350414382862e6a013c0270fb5) (ReplayFast.packedGroup 6 0x3e41ec428fa03206443418f3d1ece21ec7a48f5f084e10441478b9902e61f64155433b97222b7c19a8b9307da2b3419d817f08b623145dd8905116d0cee0c880bb0af212e40c3862502b60cea1f6cb95108e1c0455d875c866b16ec3838adf066a195456f43359726283c56687eb118a116c5cc82990f3e0cd432e85ef013a1fcc1f64707972a211c3808abb0eb90fb63bd83ec8cab283c5668933168223144f78a810e0e12bc32a4a65918a299256fcadf172a211c3808abb0eb92b7e5cd8b9305cd12be257842d154f061c553479393261e4a400c2eb10012b760c884ca87571fcc1d54ad98e4e3cc2568c07d0d3d29ce0c885da907b2124539879f0eca192441e496f9c4a25bc5cc463b89ea14d431d4a7395a22e6c5ce817f08b5078e4628acd14e6078c1aa415582b60552568c84915a21e7c324876510792b463b28adf15b219342cc876510922b742ef8b9315a20fdc4024adf973e1e845454add8f3a20ea56cc765109220da22dc5c108b52b463b2864f134d200e029880295971e84392475d8eba1ae213ec78114c507365cf842d0aae073210ac27d042904865c980bb02412b1600b801512ee085a561c7e311292b06061883495530bd455449f5881227d2297c2f10fcd08760ca821c853f14bc206829e888f0f9c175844689b326fc26c487b84be1f1c79387e3043e3bcc1758eea8d1f3b7c43d421d843a1a3a4b7c78112dd2ade3c08af691030afc55b8a848387228444041a5834a070a55bc6ff098d2ab60a388348827104c39748eb959a23aa43dca5d10f504fe0208c25027d00fe5cf8a11007d2aa617c8acd155125764ae8b9e82432e4c04c8123024102ce5cc80190165284e4f78a129473289c23a8b750c85194e08081050ca528a62b58414943f24dc586406d82be01b213ac37307ce09d2444cb991c4a164c44447298b261ca24b7ce2d125f164c5e541cf9e921e347af87af084e073a460c303147228b2398cb0f060503be5c8812301dd1c46044892e893312645cc43a590f221bc1284063959a0e92025c06300951ab676f8a1e829330340a44679973e1f3c1a0452595962cf435644bb89621d2c6138eeb067204ac205417b82f62e72007c00f0fba05520bdc17b172612ec1fb417b9736238c0bd450d9dc219e225dc105021a0444323850d173214945148b39097628e456688e1118229d43888a968a1b1cc40fb89ef12c21fac5cd8373118223845148acd029e1fcc1e98a950a191cc608881050fd62e6c086864714521cc451c80a9159a0f4a0bdc93702f525ae59c89c48fe300c402c8b94897f15743a5896f01a90b363f88b9e80b712fc02d840905990b2e152845d059516e65cc85b912d515e617a857883bb2e540c3849503b92a9e24a8a0c92bf167c550878690731c2c41c8dc084bb09744af4a499ba6292243dc25f10f62a866258ef28bef2e4c20485f6953f1c045ce4a9d821204343d9889090e311dc52a470b8e1622e44388b71096114264fd850918260f624c9c97705ee132c5c9813083872d0c54a81c3132506960d28a9493bb1e544ee4a9793de0b6a54acb430a6629ca548c55711e92a360a38bd292d314ac2988968836f0ab43f981b68883254c2204a87917225041694a8597362c9c3684a7b909e20f2329c9b3109e194a37ec6fd172929c648087aa94db0a2c41a4a6b8a6607d42864a679c461d2a2b7cb9910de15ba532c2f905da27bc0a7491d895e2472531cb991c4a164c71683ce89233b5c12f887b12f63bcc1d482691dbe1e0424842d385a622e44388b7104e129265248ddb10e220e46e08270901f1d24407432d8e3e240413787ab06590f2e52483ca90f73c3c43d48959e1e22523c3cf0f0f0d1f1e786889489ff1f1c27f4a5d8f8e3be229cc53909fd287e29c8ef888ff391423f438b8716386a49ac38b1c39002e1c5800a85cb0b9470d490185ca387238fc2e5001515762ae871e8fbf157470c470b97f21c2a39ecbf90e790b4e169870a8daf1f7c5cf44338f4e1e9421945d385ee174a256cc2f0dad06c625681b088d311a45c8448594561212211ca2308451276175849c833f06240cf4207840e2e7a08cc11917250cbe1978b9e807f00fc5cf48f3942e23ca269c10109a508de11b8b9e8bdf24e42f744e5818a139227dc10509f5141e2838b9e826f287c09b480783e2201a351c0c70d451e6649a8900812b1e6404a4a53863220b225cc2f50aae12e2528ced713f1203e137880e865b2614196480f901e0cb2517c3b7173927e64fc8e4f0ab527e65178dc105fa0b944fc8aed05a6353a517ca2f05ca1cf41698d4e945f002c5178e1b04de393c2ad4a4985a61cf2523ca17079128be727855b145e383c5d2493d973238942c9893c947f048c04280f0945f38945cc800b0e9a164a4fcc00b1c3a09ba336cb931a9e243c1e5457596562aca23cc87908f109fe336827e89cb0dd42ba44c18602306a1fdc01307f5121638a89ea828f051c5ce442391c627e20a3cb3708462e4432786490c9a12145668b930982051c5cd83f7116d121656684e50aae190c0d9848517391e2e437878a93eb0bac45a47d58e2a162237dc3ef05ea0f6216dc14f05b5108e2118b9c892f022428b83a088471bec2ab8147159a284459b8ab3090a1bec55d8b9508462e6c4fa8b92828f030c0a38bc909822e6a211cabb172a))) (q (q (ReplayFast.packedGroup 6 0x1a04395474d8e1e235a19ec7bb06791d2639e88388a4b2e7c59d85248e77010456945b1926a1eaa081cfe71f823f4c0814525926e1a92081c42b02050fb67758f3d07d9103e5cf89491442103a1f6cedf07663bcc26085250f5e3cc43db87e30796006c1f683c7035216c238fc33b078d18d62158fc1066a142431a45f198623fbc2f847118e022aec0db47079576019a35dc6bb0e151be67f78734849b239412646f5973a286448c46558cf61952374cfb71191195617786548daf24cc54b46b195c21ac2369cae112bd083e107872a801f003c5ce46c186fa10820f3c87303cd17de5c980bb0bed144e1e585128d77250422146b785a20f1a32ac2d107790f162608f450f5e134c1e246539e8a0fb42c240f585a6250407a43c58f6e109c1e245f1866a3f9c2f883bc8c6b3f9c1e385f18e6a0b422d8c6f50675152e7e084f08a5f3b5c29c452589823d143d784930f6e109c1e58c310a270f1c7f387350675107e20f87b88a13107c7ec442b88561ee2278c42b1fb1134e7a58f6089833d243cd44939e923d8222dc71f0e9911063a4874c84df1c7c137400b801609ba201c74904dd0f2e80b87be875b405c39d433ba02e2c7219ad0190f7d0bbe80c873a85a3406458e429f8ee20a9a120c84714a507c60f882408523003454d42898c9e284a13ac441173d092e2a9829e848f1c445cd405b85d6016a115c9490dad08962a5829083fb0dc429741df8ca62e420edc24b1731073e2498288833f07e40cf418391d2134a0abc70b0fbd04864bb82ca823327dc43b852481b301ec2f3406b85ee1952007c06b001e238c4748bfb1451003e0078a0f104101ae112806b01b2077c19d8b930532071c08c89cf11da23bc04e8bfb0eee15ac59540f5879622e2072cacf15610366007833b17360dcc1f5806b044a0be450780f5172602ec0fe84f1159a273c47688ef15222fec020806716ea116a035c06b01762e4a035c00f00d6106480c8683164e1cf450783c91b821c2c480822505f20cec1f780e501ea010452888e311d22fec4728f67118a2b3472781e11fde17c43c08f3d18862614090806b001e0cec07a81df141e0f2411282f907de2e4c0c8804100fa073c5ba885f0156060c15d839f0e0e208c1dd89450d82055c06c41cf941e190a090cf27039e2dd442f8323057e1bfc09082a708d617ec3688ba3098d073e507864282433edc50785bf0df21afc0ed86e912de297c0e7406b801e0cec07a81df141e0f245cd822511ca0be444685530a9a01041f788b506e6039447188e917f623145c9819100fa100c090864316ea217c0c182bb0e0e0a2c2d883bb0fba0acc55681930d820a9c035817d1322145c5a182ee844b003c56688b6824304845cd41fd86e60bac4c641df83be2e640ed863d0bbd077e0078a0f104105562c0878c8243077c28982d081eb2e5433b800f801e155c19d400f97260cec13a800f101218d459380bb066a0fcc1f782f5008212543f88323075a23140fe8a0f159a039448b8247122a24c407a86bb0dfe24cc4df86d281eb055447280f481cb27bc284400f8676014c17a83ef04ea2e5401880bb0242231426084cb159a0acc007879f0cce14242ef8914801f0cd41be80530c4a132c00782b3172a2aec13a83ef0e02211c0bf86b7044a08ac44880e489832e543e8857884eb2e6c1d684c1017609d403183f689832e7c1d78953159615e219ac3350aae0cea19acb93066a13045cc88250fe31fc416c84390a0113065cc8335104a13045c94825973e2cec42e44c1866a2e642608121118a2d041f782f5095e283c0208495104a0c8c566893313de0cdc49881c289832e645ca83350fa2209219acb9917360cd45c9830107d613042cd88ce866b2e4c5cc8b9b066a0dcc09080630af12096462879511a2048405d83ef05ea014c266850905662eec56685df1229048641e81209007231c3f34135973205cc09a470780fa27420fec05310061c1c0aac1fd02a900fe2ab803e8fff0bac55247c787ce209215bcb9113b60ada3d6cb9f09ca145c4ae4337922e317448d404d809a24720b7c7e3066e05ba1d6c83d07591d7649b88da8523124c148470780fa0fe4179891105491bae5ce8b270dd61fcc3ff46df825619d20e7cfcd039d098e131843c8d631f1c55088948cf3359436f8d628cef283c1e441cf89fe0ecc2c081ce8cdb2b5445b43379726353c19b4655958a19e219bc12b066d12e67708ef302dd116e2d8818284c338ec1308e388047008c0108bd087db044c08a8a00827b04ec09e8a008037006400d8bd0875f2e7c50883ae87673b5c34743ad82420cee5cf87a10ced0cd65cf8b39007d0b461d687ac851f2e6c0fc843f0d61083e19c89b10f0904860908b95108e1c0455d875c83bf2e6c0ef85130fae02141d983a682432e441f7804102422e4c10741a590962ae416841218b762b7c0bf845b06762e645c9833507da06445c880bb0562048425c85db02a9048656f8b91066a0fbc5c985c506762e6414c8121034a24e4780878511f218444d284f4834b17ec3cf82b107da010420c88c5159a283c05d8b271dae3fbc14788470e020f6c3e6846d05f224142fa81a50caa209a147cb9117261a0c79e81c71dd6393c69c873d0cda353c5438a71130a300c52885390b3e1e240f08dc10be225bc76f828e81eb0fbc4c980f48cab) (ReplayFast.packedGroup 6 0x109c31a41759dd6261460183b304be2f2c130897a82d717e40a840f393ee122206ace0f1e623d144db85af1ea23d4c1da872b137205d2059ce0f112e124c7a88f53076a3d144dc80d501663cc2069c4b91e6102ce44484b880bb2e4402e8183004a2e74059817f0a9102ce5ce8025115901765c8878b17262e6456a8b91004a2e745898a170d1a03cc5ce8b91004a285c3468b1317322b5443c81cf03ee1ecc3d8882b072e177c411849515662ad455c805d06b62dec059893702fe0c6c2a485c1168e1fbc31589af03860c9202eca1715aa1ecc3d885df15662ae455a8397004a2c4c5c8816b126e01741e9831b07ee034a0b5c859004903ce54581f70f661ec41cb816b0bbe2e540ed835b16f624dc0bf8549136617040798b470fde20dc316868506d626bc63241db95161ecc50b87b1072e2b542ef8ab3142e2c4c56a893706b20f4c1af885907ee28d44e341cf804a2e7445641c3857e21fa0b5ca170bbe02f655d8b4c80bb2cdc46288e51442078c36b402597263ca439e8e0f05ca1d2435e826f173a017405e8ed70ece385c1db8a630a5e16047128e2d004a2e7c5cc85931e7a283c2df8fcd15aa2a047b38fef1ba605ac5488e4f1b822f2c25883b305223cc47db83c482d72e7402e8ad515022e6c0128b9f141e087c55440bd97262e7402e8ad515022e6c5c88025173e0dcc28b806b0aa61534336853f05f223a44718925173214cc12487ad144e28e41e48b95007229541398453049d01ae5cf806b043d01765c98025173e2e7402e80bd03ea0edc5cc40bd804a02f42ab8b9e817b2e7402e8b91173600945cf83f70a2e0dcc46289ef0cca2b6c28385031686289c4818c810e2a251c0e182db12e229945d18c2f135e0ac401c8b0680bb00945cf8b910a7e2e6c0128b9f0aae0d02012cb93173a009456a8a811ece3b5c7758d370e7a383c17287490d7a385c5cd8f291ba6291c6e084b11c9e26146018b910f162e642c98e251c5a2f2c5ca866d11d2238c6a7835d0d623cc409b872d09a6109c13787670a5e16042a48a8b10d221dc43c83e705f2266c55c8ab508ee3fbc79e861300ba393c7758b910f16208c5cc8e25030a164c7168bcb09723cc47a289b70b5e3d447a983b5041d017639584c10e5e10447e18509067a3f3405e85bf0a2e051c29f853306e6107c7f3886116f602cc075873517a201740f48fb7058e2a642bf8694816b34dc5c8816b0e9500965ce8b91004a02d40e741379ba634dc2588b990b2638947078136839f284456d89ef12920f4c6408665118a2cdc5fe8adb12c208ec16d85bb11c20cdc2a4864101c61c0a09bc185097502d60128b9b172202d45cc8b9d0152239409b41758f0a1fc209bc94913de193c4e989d713be2b5450b800915662ad40ba8845026e1dca0bac83710d2186409bc53d0e6102d63c58b90804b2e7470787491c2e1cf417286bd04de02d42df8fcd1ece3ca45cd83b71732389453185931c5a10742978b930b023b5c1fb8e4f179600947db83ec804b284456d83d3004a1fec30f8a33048902f644b842708221cac3978f45136e073a05acf291a6e1cf470782e50e9202d4727880f0d7a261429785810aae3d9c5ce8e1717223cf476b81db173238942c98e2d17960ecc26080bd1b7e37044278a9d1726353c1ae8f311e8a134c21383b108223edc7e085090f721ddc1d683c706761cd40ba8ad51576130c7a88f530bbe26c44d681370dee255415641759722353c54e884f0d322e740ed8e4f1e523bac7078dd31a6e009456a8a1700122aec26182fb11d2238c2ef872f02ea15242ce85890dee1cac5888b0f15161d4c43487510992198c19c8d650f7d02f679e8f290e7a383c1728749016a393c40786bd130a14bc2c08b91173a155c0ed8b990b26385c7128e2d17960ecc2608ed71ece374c25882911e623d14269842708220e1c25f8f511ea60ed44d887851ea23d4c4d889ad017a2e440ed8e251c9e3bac6e982fb05c112fe7948f67016a393c79e8ed71722155c0ed8dd309622e642c98e0f0e92385c7128e2d17960a447988f45070e1cf417286bd130a0ecc269880f0a5e160426084270822353c6e98d3709622e445ce81db1732164c7128e4f1e52383c411818505f61cbc39584bb17250ec66e98d37172226dc1c381a913850d767758ed70e92385c7168bcb1dbe3bcc6e987e306ba04ac4e142e19a6e2e445c98d4f03520b8217dcfc30a1216fc20f8fe7075a0f1c19d82fb0cf50e1e7758e0f136e16bc7a88f53076a1cac4d889ad0f0a02f43ef42919dd63b5c76f8ef31732164c7128e0f09720d7445f888883b71ea456b41cf9f8614242df8512830b2e642c98e251c1e34dc5c88889184e05ae451855d097e04ec32b40b5904e2e745cd8b910f162b545c98b9900fe12541f382f5039e321c29b82170316031c35182910072160c08780ff021621c419080ab04e60e0c1c38389016a0ec4154818502d6076a413cb9110462e72412cfc30a110cfe2b1833e90472e5456a84c3153a23a447185df0a92162437b8a8b0ea6280a3f8c0d50fbf222419c47bf9386222225dcdd30f7e0ea425d47bf9dd6374c19c8a1b097506a654c867903511ee62df8fe68f572b5450b88e50f372aec5594513883e144a3c0cabb15610bee7db82fa8eef16fc215477197d20ca21a1c2f506851a064db85af076a)) (q (ReplayFast.packedGroup 6 0x6440e18a4712e50f165c88b9b0c0617540ef8cc48623229c54242498622092460643b590d2211441b4009942e2e6c5898937100a00240bf8643120e23dc4748ab9156a15245ad8a8b165a21a418d861913c21b2c2ec8a430cc219cc09b43b19bca379c0f5862e875b2e7c5878b2d0d4d0e8e55d881884472ad411140a7814e12a2111cac70ae907ce04081f304450e1e26889d713a50dae4008b9086bb2e7c4a78a1d0605085e10b84e512ed0cee42b833a86b73b5c34743538ab21b421a8cb9510ae2bc2170c2bb05c103d607a8748867f17b4154433d827a19d219dc7790b5220b219bc1dd05510b365cf8a17126e0b320f3c9f703cd0c6653e8acd141e235a134c26917950bee38985c2809b2e7c17d86aa803b007402640d182ce0342186cb9f166e2844589893706050bee63786a485c30dc416742dd82ae38b2163c9b71216090a158c50f0a56141a148c86f09dd09be50780e484871cb4121426188e2134a068c15f01a1092606280c70fb1088e11983a70f960e8a0edcb9b134a076a107c2451159076e2ff8630839f23a41a941c385fe2b720d7c9fb08120b6a026c019009905be3d989510d5504de3d88834825b353c2ae411d88121ffa06acb990f522e64437822281670b94137404f8166013c15440b588121a742c140b3972604b408e40b19ba62e546e084b10169027e5108351104220bc595406b8b8a18e202ec1af055900965ce805d173e00945c880b3013e02c45ca806b0aae19b45de85de80d702c45ca80b302b22e745c88971076e2e4c012886f00ba2e7c56a817f06b201ac06a842d026e05ba06acb9d01662e44012809f01a904de26383b703ea0c443da8b0118ca0ab44f089e30c2e14a45988b3f0fd20cfa058cb9d1722009402e80b3026e02c456a817f02dd02c61db8b9f085a155c0fa830d00fe2e4c04f886f02fe0bd45ef837d09961a7415780b111a9070633688e9124902d63a5822d016905be4378a0f0866151209bc025173a02cc5c8809f01ab05fc56a886f118a283c38c8b41144a227444384330d7e235c51b87f317d624144ca40b39a6e1cf470782e50e921af41378e1714c6107429780d500ba2e440128b9f0166155c5cc81f50d863c9c2c086831c4a38b42c98137172a1a646e98dbf09621d2c39b83b30f1a213c5ce842d062214cc384862116023edc775835907c63d9c79e8b930cae1ebc44b8b7b1dae109c4bd8edf1de61f8c7988f45136e3f0428487770f7219546a78e4f0afd04de5c8802501aa01745cf8b9903ea02cc2ab842d06222e7436185330e1218845808b9900fe12545cf85570a6607d421687090a2a1884188809109ae1b0c56a835905ea0df41bf8bdf039a19142e98039000e127c25582bf10fe269409b83190f0606aa09bc76b0eda2e4c43c871b0d3a0b7402b8ba881672e7409b8f3d016504de33b8b9481672e6402e80d5172200941ac8fb71ece2e7c09b8e4f173a19b417c854d0aa602cc793817114722e640b88b9f0a6607d45c984530f5a093c01c89c881671a0c7758e0f0e92385c39e82e50d7a298c7128e2d1732164c5e5847d04de107429786d30f121ebc05941378e7a383c17287490d7a09bc70b8a63083a14bc02e8b9f173207d45c8802506b2035429981c11e4e16047db8f671fde389471685930d062e7477585bf17263b5c5bd8e4f17963b7c77981751e7a1e3444b87af084e10ac19a83bd05a21cd47f384f11f8226dc7a28f31026e1f8c6e0812712f5035639e8e0f05ca1d2435e826f1c2e298c20e852f1c4a38b402e8b9f1732164c0128683173a3bac7e685bf01aa155c4a186771fde3d9c6e08ed71806393c5e581370da61ac43c68fb70f5e1edc19a83c705a21cd47f38c31084e3cf444b40d5804a2e441ac80d4826f383c3a48e171c4a38b45cc85931796374c258829081ab04dc02e8b9f038603540b78b931ece04dc02e8b9f07ee393c7e68b9d0b7e00943418f3d1e4e383c69b87491c2e1cf417286bd14c638947168b990b262f2c1d9889704de107429785810f12109c20887b700ba3edc6188fe70caa3f8c7e98fc1136e3d14798835d1a9d05be7b38dbf173a00947e685bf0d063cf47078d370e92385c7128e2d1732164c34c8dd309621d2c39b873d05ca1af45318f270766225c775847d04de107429786d30f12109c20887b700ba3b5c76f8fb71de630c47f386551fc63f4c7e089b71e8a3cc40b741c387ee2e4a06acb931ece04dc02e8b9f07ee3c9c7278fcd173a16fc01286831e7a383c3a48e170e7a0b9435e8a631c4a38b45cc859317960ecc44b826f083a14bc2c08789084e10443db8dd31b8212c45ca805d1dd63b5c14880d5124e3f9c32a8fe31fa63edc7e041379c1e34dc3a48e170e7a0b9435e8a631dd62e7476b8c0315b6283c6408a811ece3fbc79e826f083a14bc7128e2d00ba2e7c5cc8593004a1a0c6e98b931a9e393c5e586d30f1204dc31f82f9043e3c9c1d981c307be12c4798835d1b7d04de7078d370e92385c7128e2d1732164c5e5873d05ca1af45318eeb1dae300c02e8b951b8204dc1ae8f330d620f7a09ec023027a159a0e1ce0f1c2e38947168b990b263bac5e5829109223cc43c683de8167383c3a48e171c4a38b45cc859317961cf417286bd130a0ecc56a8ed715023d9c7f78eeb1ba616fc33b8b951b8212c414880b301aa) (ReplayFast.packedGroup 6 0x164c00481f30a720a640fa8b9d141e16fc7758acd118a0f245ca8dc10e1621f45e5868f02aa3cf40538eff04e60a0c04c8bd1049315c40688a7f1529070e44484171a9d016e20482eb1732002414c81f50ef605cc2998b7b00b6092404e81270b72117c4cc41b3973207d47b380090322164413e8fcd05fe27f209ac73d0b86383c172893d01661d9c5cc800903e614e414c8b9b0d0607d47938b9d141e3bac56688c5180606cc09a825f1e02008c00d85cf0506027404c8bd10ae22a5418e8a7f11e203445b98aae83671cf42e18e0f05ca24f40598767173200240f98539053207d47b38f2711961a3c0d985850046006c2e78f3d0ed23f3413e41b39e4e170c39e8e0f05ca24f40f9868f01661d9c29c8c031736232c26b8f67173a16fc1648f3d084e06ca09acb9b1e7a170c3418b991e4e164c7128e0f04fe3d9c0048b9d0e160ca46e08dbf173204d429981c286533f3413e427f90fa393c5e542439ece109c208818483e7393c4c241b39e8a10441de41a997362e74058c8ad0f661ec40d940a79ece300c12f8897084e1044311809f883e0cd41e38fb704fd01c66b28d630cf217c2004c071013e170c5cc85931a6e1cf470782e5127a38943a4887d079e2e74038830d1e52283c5678b9f11e6353c058873706b600943458ed70d5a02cc20e85391e7a13045c9800911ce03945ba8f67172a30dc6e08dd31722393c613850d0b0a09847a2842708220f2c4db8243014e06a41d4840a80e301c44a18b9c82c727c4244407182c600241f385c3004a0bac28b8b9903ea2e7450783ed01ca2e545ba825d078630dc4418af90552173c1408233073e0e54194834d069e25a427785ab0a4201c41278b9282c73ca4004837307ce170c01282eb1ece145c5cc81f50b261cf470782e5127a38943a4887d079e02cc20e8ed70a721a2c5678dd3173a283c5c883ed01ca2e546e08b7515722ad412e84b1186e220c0f48e4f15f20aa42e781f311122f2c145850f0a1a0d6c27785030b0a09842138429172627d406380c3076a20dc43b8f3d0c263d144db851506e62e640fa8b9d141e2cdc27984e9049e2dec38d816314d2200c34e451592ba1562277c4a1172500265ce8009061a2e6a004cacf173a283c0048b9511e90ef64db8185883e0cd41de82d10a2a3edc2a54009973a250c7db80090b8600943458ed71732164c39e8e0f05ca24f4712874910fa0f3c2fc8e4f17961ab4059841d0a722e6c3418f27173a283c1ad84ef1ba62b3c5488dc109623d9c2df87af1a9e061428685850592109c2158335078e0b4428a854b136e3cf47a240098b862e740128009172117e62e180251ece2e6c3418b9903ea3c9c2c98d370e7a383c172893d1c4a1d2443e83cf0166107476b85390d162e742df8b911f6e17e45cd8b9d141e22b441087b10f66177a2fcce4f17961ab41ad84ef0f5e3cf413e88971f9a109c299842b066a0ef416885150a9626dc7a285850a1a309c5c98b7b1a9e02c401381270bc917c636c866e8ab33f342ac45c39722170c32686490b320e5c2b58b9c8b872b3c2e188e9116e2e722c8c013018a16422eacb910aca1a6c2b9431186222e6a22dce251732116c2c9432d8e7a1d245388985065a3b5c29c427d9f6e055413e457f87e2321a09ece251732161409e857e8ba72e440bf856b1365170e5c88849106a1e8c3ce879f14460e5a2d9c799054d0576462815c82af27bc332412b9dd634dc39e870b120214bc3bf89850256055a283ca35145909f63d7827c85b720945ce8fb70b7e1ddc28341e383c60b6a1f6cacf141e1e021c9cdd309621d244b788a307d90e1e56184c1070e1ebc79487b70d060e4a1f6cdd31a6e12c43a48e25172204bc4b783ed05b90f2e5ce8fb70b7e10ac2a583ca8a0f145428985068b5f143456c45a1973a283c375427f8a9609fa26bc68309ad09f644b842704f915fe69b80d30dbe16122b4c569027215fa069ceeb01a50f2e1e585150e3d15a67938b9b136e15a42bfceeb0d0109f65ce8fb70b7e15fa070c27d01c20f3a2cfc9a3133e29843344387958616142818261070d16267b386e7124d160e76b8ad889772c8c25d45818b9e09cc620450981d60aa2283c5071fc614241e3453d9fc614f2281cf3d0a050bee55182fa8aff1edc2f843878f5e109c1c34559924e1eec19a83c705a21ba42ac4393912e0cd421382a3078d0e1e618842b05de145435b42a3986209fe28a82d0836306c413f8ee107250a4e14982a3070d159e39e86bb0e9115667f486f88a7b3fa433d42ef9fce0bba28acfe70df1144e7e087328a1f3b8452e45099fde1b3219acfef06690f2e7f783ca8a0f3fbc33e44c18b3e1302281c787098113c62c084c089df167c3c644d78f0e1e320abc1571885134e3938f3289a30a2c41a421d843a2e420f9c1f31735013e0278b9282430af409044bd87de1e4a0b7c16f173d027e04f8b9e84eb0dcc13a424b897a092a264c41d0a5d12fe4c2880f0a5d128620484a08977277c55c86b289730a2432c8943085a1b12255c8150d5d12a64998c0c89232e6c5938c6288fb2e6c5c889db1266193c0a88c6488e316842d987ec88a72e54427860f1696319202ec05d17350bee17d82a6838319b447181c0886724dc50b8b1314890fb61d485e48333267c4f489e103310f7e2dd8916849324cc12441c3895e)))) (q (q (ReplayFast.packedGroup 6 0xde44f9843f135e20541c48383069a0d3c1358c290bad036e6df8dd304e2353a034c585067a2b62028c051001e2e643ca886f15b62e74507854480a3036c0288b9300d20fbc5ce89a710ee21a42b5826f141e0b7455c859f072e0afc49c85fb0f3e2a1441a839f0d8d014602882f901b619b45ce405180a22e4c05d806901b60fbc1ee89fb173a04642b5826f141e19b455c839703261e7c0be88410b3e13d207dc11b10fa1ebc05987b7112e0cd421382a3078d03b61a9887f01d9036e028806901b601442ab85791725036e5cf8b930eba15e2028c0fb00a201a406d81298252269c43481d3008206945ce41d3972a1c1c5ce41a582c624cc5678067164e15ac50781a5116e239c5ba859f04a62caa094ca93139e208206dc0fb00d2036c4d3886911ca036c49989ef07a2274c11f89d913aa0c6c10a860481f701a42078b9300a22e740428b95013202e2074c2d1078d02e65ce87eb0ad624cc0ab89ef07de0a9c2fd82f5118a12540208b9d164e2b6c414832306a60afc5d184c7141e1bfa04cc557093901f6300835280a301444a18b9c80a32e4c05c82ed01d201044d7834f069a01a44f9839f07220e7415d83f900aa1b1c04c8b9f00fa08943ee8b0704fa154439d812904d60a5c142805081d32e540428b9c817302e441f8a0f173902e607480b9173903a6074806901322e4c03486c7073e0bd44f940e9973a01a45ca856b0fd6292c0ab874681331e8454681d280d30b6c03482eb187e2e4a034cb9d12860b6c5cd806901d22e4a042c56b01f501a65c98b9b05b60bb418e8b9513e60aec02089af07f20bfc5cf8225116601f402a8ad1102a1f7413e82630aa21cec14b8285084a1014042809904ca01a45ae829104a9098e15d8b9f172a01543ee827d00fa176c40a834f069a089402082ed04ee2c1c259893b071a0e6c1794051892a175c131805081f722c407d810d0cba1d1a18ec31d173a15ac3cf88b0863b211c5ce856b106a197445842ff95962e7216ec26f0cda0be442f42db97360b6c5ce83ed0ad619b45078b95072e238c3cf841517260b9a16dcb9b05b62e7c16e82c885e709ac142842485bb2e6c16d8b9d017302e45cf83f905ba0bd42b58adb108e1f0c54f8835118a272c32e8a4b0cce202c3ac83f30dfa1bb44ac88a485bb2e5402083f310aa125415d8b950ad62e4c0ab8947017601f4405881514961054536889e81bf055c3fc84ac817315ac3cf8c2f03ee2e7c2ab82f515b60fe45c980bb00fa0f8446289fb0e7224544a38bfb0b8a214c40585db01be00dc23980b885b72e6c16d82c90f422e745088b1506090b6e3d0872517390b261fb8b9280d72b3c157806b11bd0ac61f98041084909fe4fd89ef0df509f61588b9e812727bc0494269940e2932129c5fb06a50936179869284931df43b7422d9226206a113cf270d1e232c7938b9b112e124c32985bc84171d246e989c30415084e6a78a491ba6101c105c2dd045a11ea0f9c6830591074e5cf893f0d0d070e42d84ba838312642ed4033806610820d9c0d1055104d65c88acd026906a65cd8603018626cc113849082eb177c261413589862a742ef40b3930a02ca038cf2701a63d140384103924e2e747db85bf020503963f9872081670ecc1348174816330a4154400b8016159c49a408797222aec122859c80bf021c02f82130f9d016e55b805a801300245ce81c11721016e4978a6708fd00260048b9d141e0932004c009173a283c1e440098012170c5cc8b9501622e7c5c9819100b6139414c83e7173a283c566830d166e05bc05982f911d2238c2ef88d30a920acc4318b75060a256c15280eb1466084c15d86150c520394030820b0fae16d4222844d0fcd03965cc85cf02e60974154825308960342059cb9f0bc502c62e1800900b62e545c980b11e7a2e6427281910a2e25747e68ed70b261cf470782e5127a38946e0870b10fa0f3c7278bcb0d5a07d412e82990166107429c81e11ece2e7450785bf17222b3446280e517a23edc1c3850d03860d7c2f240b18012170c5cc8b950b26383c7128dc10e1621f45c98e4f1796016c28b81f504ba0dcc14c873d05ca24f41e780b3083a3b5c29c83e71ece2e745078acd026a02c45ce41359e521a3c79e8b37118a13c40728bd1026a2b342e18b9d141e383c69b868d08ee353c075858f0ab904d661385af04c23d142138135173a283c0048b9905322b3446280e50d421c3c18c4135936e04d420882db1dd6104a09ac37307ce047417584a1087a13cc193880703a503965cc81f50491016e5cd805b06b22e4202dcb9d1736016c18640719e4e15a202dced703522e4c02d8f2717361a0c13f8e4f0e7a170c70782e5127a02cc3b38e251732164c00481f30a723d9c5ce8a0f0b7e2e4456683c9172a37040f0870b10fa2f2c34781551e7a225c2138411013e26dc7a285af038635946b186791042039408c86d90dc21b8c47b87f30c3219bc597874c80b73b5c5c981a9173604d402d8acd0b862e642c98e25173a283c7078d371722393c5e5887d0e163704093863f11ee353c03880f480b7170c0d48b931dae04d479e84090e7a383c172893d01661d9c0f9853917361a0c7b38f27173a1a3c56688c503662e541ed890700b63f3413e41c39c9e383c69b81c284ff393c2a9854d0e7a170c70782e5127a02cc3b38e251732) (q (ReplayFast.packedGroup 6 0xd443808abb17f61f34236863708d206b461281b70ffa2e4c2f781bd17320a64153859703ea0a0c1598c8701361b0203ec00900d20fdc5c940699722193c20780690aae0022034cb9100d20e645cf40699722212403e8b9d008a2e440ab8069021a0722034c0690ad6011406f81570ff2251c5c8884913de23143e984b9038615f441b822313ae28d4434875f042a25b203ec361173101a65c8804515b6055c29d81c880cf00242728a72809f2f9454a8b7c808b2e745c881071736180c3418f27001201f402785571ece21241768d370b7e15ac13d8b271dae049418a8b991c4a31f402281390276269432b80691726393c204813f1a9e3cf40a48dd30e920cb410589c3018e16c408d80e1025e1a3c44b84270822021405c8dc100d234dc03e804f020e2e6c00482ed0ad62e4402288490aae049424a8b93027e04e409d86571ba60c545cc8d4f1c9e3894105812f0812019c41a879f029620dc15a8c7d1dae09ec79385af0cea37946f383a903d605fc2ef81ef0eb213e40e48b47110902160428b9b0d063d9c7a289b70f6e16240a08fb7119102e65c8800905da01f42ab81070ad60494424883710ee21a45cd8a0f0e022aec08b85d50c6501a60838b9b008a26945c8800905da01f402785570ad604943018849172a0d445c980e906220722022cb9100120bb403e804f0aae041c2b5812510920c545cc8b9b025220d45c9814b00d201f40278107173604a45c8800905da155c2b5812510922e4c0a5804517220024176807d009e155c083856b024a21245cd8129106e21dc5c98835092a283c59386030e022aec08b80e910222c041e28a4f04820fc45024045881220dc43b886918fa283c5678b270c060d7c05c815107e2278c2008c870baa031c062838106fa2f7c5f284cb04ee011438d86c9057e1c82034c0690d5d052e0048557086e10e407b413f881200242ab82d9032216442ed4129941e2c9c5c88849172a0f8c4b88710824b06541c08b93081206a2083c00900fa013c164405198620142027c07d0012155c0278b910c9e2e4c004807d109231f408382ed06e60f9c47e80c7018a176c429404f9722013c2fe8b9b134a276c49985d91739013e0278b9c810b3f3435781890399013e5c8812505222e64424864f1736196c0428603027e0adc49989db001212541768b270fc211f40a5852d106e0ae41a583b910f20f040274125801201f42ab8b9d1722193c424808500122f4c2678b9900fa14fc3618b93159e0bb45078c8106e60f9c47e8129018a121c40a84490002049411c41299722193c4248b93001201f45e9853f05da0dcc1f388fd18ea03145838516824b11c40e44085972a02145ce411d80120fdc5c940fb82d2054a07bc00905da1b740e58bdf18e903be5c883510b6503a600482ed17220e0423585a5043902e65cd8b2700fa00241768b91055a131c58088ab07021462058c373088d01f65c9807d173e1e845c88849166e28842078b771582047203ecb9f08322e6a034cbdf0d89019e14e83be80a30bbc46480e880870144034804300fa003c56780671732147c3ca89e70b3221bc2a28b9c80fb071c5c94069973e1e844a9861e80cf010c03381c71725019e021806900fa2e4c567804300a20fe45ce856b141e019c47388b71512217c4768abd07122fec363883480fb04a45cd406980a2010c03e8b9300d22e6c5ce856b1462292c4d38879172601541be8855079a2f7c2fb84cb0c4a1f742d180b080d301541bd8379044a176c3ee81a5096601a203ecb9500862e7404281c7172501a602a82ed06f60de411282770fba15440d24043972601440218b9f12a608dc5ce404380fa003c56a805100d22e74028804306e60e0405c4069973221bc44d88870db62e641c083731736169c31e834710d6166448288048087003c028804310de2b5444d838106e62e6c4628b4103a203b45ce404380a2304c1c0837317363c9c5ce8f3d1dae2944727800f1a721d246e985b1130a14e4341811b083202ec712890f00fa010c0208ad51dd62a042b58a0f0b7e3d9c6a78213016604bc44b88cb084e104414380ef030a26dc7a2858500d23c043c28dc1134a2aec1ed86e511e20752076ca0f075503761c58e251dae16c425f80fa81732e6c03e804300822b5407b817f0cda03744748649039101f603e8b9f00a2254c11b8b9c80fb2e4c17a8051024a0e04021849500822b5405c83ef182602ec19186fb13f623145d1807d15aa02e405d805118261bec4fd8043092a01041f78323118a2e8c09283f300ae21545ef837d070210b4506849f01d901f65ce8b9b164e283c1af8317098e01f20a0c2ef01d314f407440ed857e2e6c5ce82c1164e283c16286ff06de131c07640b9824a2e6c05c804281ef2e6c593817f0fc2074c34481c911d203da092c37300a103b65cd86d101da1804092812306d9010e11f8043173e1e841668b9c80872e545c9823f173a2d8455d86fd04a6211c1f18701111601441b984c70176304c1f78b270dea0e040218b950f3a1e7c2ef8abe80871f0c41a875302822efc153817902fa2a1429482bf16860b7437d89dd1732010c5938701108e1f0c41a88790ea619ac5df817903ea17d423680f904a1094e0428b9c847f01445cd8377047e08dc5ce423f97360dcc02841d38ce223720d2c055092a0104176837b07f2) (ReplayFast.packedGroup 6 0x2e445ca884f0faa2a742ce8837172622c457f8af510d221dc1fb805d1736278c4f08c2d0ae6155448f88a70ea61a442624045973624cc5c889db173a04e409d805c80672e745078005001600945ce80331726017c2dd81151722044c0228b9b03322b6c462800900ce013c159819f02fe046438d89b314de1db407180fa80cf00140058025173a0edc5cc80331726017c08a8b91022601145cd819915b6231400482f5032a05fc1ac81190306052c64382d707ea2d0c54a858701c605ac153405f808a2e6c5ce83b7173207d400482f51722283c1ac835f0296131c02f838106fa0dfc0278277033e001c38d82bf06aa21fc310881280bf01145cd8b9106b2052c5ce8a0f06be0edc5cc81f50812002424a88c505ea065464383d505ae0f941fa80c7018a2d0c3cb8c650472161c38d893908d6076c0cf85df057e301c0ff83310649013e0048bdf18fd01165ce83b7173207d40048853086e10e40588b92806734dc39e800b1c1e0b9472780050e92203c35e8985173a0edc5cc85931c4a21f45e584ff15b62314012868b1ba63f342df8b91172a36fc4b8869900662e6c7938683076605545c98a0f06b204641af8abb1ece10ec79e8897084e10443db80450702013c09d86571a9e06c476b858508163d142c4872b136e05140a0404f898e002c5ce83b7173207d456d8025130e08e43378b2f11fe23ec320856308f218ea022c4091722213c00482f5173a065464383d507ea031c062818d0bb62a5416b4033973a0edc5cc81f50012214c21b843901622e4a002c009173a017c5c98005166e28440228191159a0d5c1e988bb0e3629f40cf84cb009e13f42198032809f2e745898937166e002417a8b9105b205ec1ac8b5b07ee321c0c183f500b901165ce8005028e021c5ca403389da0702002c00516822e7446289c4800b2e4c5cc804f000a00240c8862500cd001602f8b9d02fe2e445ca884f157600cc0058b9d0b7e3f340278f3d00be1a0c5c98b99008a3c9c39e8e0f05ca100c49e8e4f130a00245ca80310992046c2c98e251b7e1c2c43e8bcb0766225c5c883591ece109c20887b7141e2b3455d81ad118a0dfc1be8381000a3b5c03e8e4f0016383c385887d179601c40348c2680fb249c0a08fb71191019e40384ca806711a42f9888a800b2e6414c81f5173a00245c880050fe60ab40198a95160210e44c4404f97323edc5c980451e4e393c39e800b1c1e0b9449e89850b2638945ce8a0f00be1a0c7e6800905ea16fc2018b9106b23d9c64383f51e7a013c09f8eeb0992046c3d787b700fa2e740bf8acd118a283c5c8884f1576049c21d8067022606640c185a90a0a0a9c37b81c50ea229dc53c81770f2205342a140679732353c093800b173a2aec5c885bf1f9a3edc1ac8f670d063c9c69b873d1c1e0b94201893d1c9e2614264811b0f5e1edc7758acd118a164c7128a0f00ce04ec2ff865700ba077c07a846b10fa07145e58a7f0766034444b897b084e30c40a088c9136e3d142c28ed7119501f66e0870b10fa2f2c1d98897084e30c40a088c9136e3d140698c2706be01a450085851dae232a027cb990012002c0fa8b9106b23cf47b38acd118a3edc7278d370e7a383c172893d130a0a642c98e25173a283c3418fcd0b7e100c5ca8dbf157600c4093870b0876132443e811b17961ebc1d987b7112e109c6188141119226dc7a280d3184e353c2ae8d650bca04642b2825b009d01a60058e0f1a6e2e4409d8657025900165cc81f5173a1fcc1568005009d019e5ce856d0fe62a5440e405f973600fc0348b9300122e6c1fb800b173a284428b837307ce0bd430a87d114fe2e540ee8495032203ac02f8067055203445cc406997262e6c01f837307ce002417a8b9107ee01145cc8a0b172a0644033cb9500162e6c28b805f001212540ee860b0bda1422022c00907ee145c1b98b9d0a16019c3e88b94807f00245c880c30c9e0d0a005c00b007e2e6c2e98b9c807f2e740228b9f166e002c061806900120ebc01f8b50808b002c06180690012155c1a1400b80162e7c3d08b91109220d2005c00901422e5424a80451722212403e8b9b0c06026c0ae800b085a155c17a8b9d164e283c042838117be122c4408006810b01f45cd841900162e4442480090aae10b41b08b990a660b5a005c07d010a2e6c04a8b93083202845cd86831ba6002c39e874914e20114727898509923c9c5ca8d4f1b820e4c1d981551f9a01a47b38eeb173a3edc2df87af0f6e3b5c465813d03e6109c6188141119226dc79e8f44814302845c8821100fa2e6c5ce8abb02fe0cec2d08bfb017102565c8884906c1021603e8b9b0012021421684191726037c0048085095e2e5403e8b9b012a19442ef80ef1739037e5cc8173055502e62f782a6810b02145ce409b91c6026a042cb91107a3f3403e8b9b0d063c9c00480690aae21247b38045118a3bac39e85bf164e3b5c56d83b708b6283c0bf8419010a32045c9849503c2061c0c88e4f0136156c6a7891513f616442ed8aa7094606fc00384b5057e1c747db8f3d1b821c2c0958a71023626143d787b7017234dc6e0870b173200242ab825712de105c6b28d63078613e409940b99196089c2138c31028223244db8f450b0a0c4c0d5409b91d21d12042c07d173605fc5078acd164e2e44301800900d2155c42482f5172a))) (q (q (ReplayFast.packedGroup 6 0x2ec24a83ef00820a34506892306b22592040c06d033d01de01f8b9d004a25243d4886f07de010450b8a4518b61c8c41940718316030446f403f80ee0bd45c98085172600945cc81f500ee2d0c115855705ea27bc01f8467173a00d422788c515b613d40388b9b098e2e8c24a83ef064500fe0128b93017601dc5a18b9903ea0a1c2ab82f5094e2e6c42a849507de0104191808106b20ba401f85cf00da093a042c0251732015423380bb03ea0a1c2ab849507de01042808081064622a4614843c81032d0c2ab8bdf166e0b5a03bc077129a10d203bcb93173201660128043003e24cc21a401f81760a1c5cd801f07d626f201ec131060d007e5cd83eb028500665c980191732009414380bb007a0fbc02088a91416007a01ec287030e215424a83ef00820b7c01e87d7183a0aa200ccb9d003207d45cf8025050e0fbc0208b93017622a43d5801e80431fac10d84c480332e744728019004a2afc00fc287030e007c0af8a08803f215419b401993de009400782870032007c01082b512c601245ce8621118a01644048acd11ca053c072405b8082039a02cc621096e009402c8301001e0a1c0c3896302b6016c24a80390aae214202dc0bf00ee0dd4265830d173500e60428b9e804b002c5ce82f500062e7c5088b371292009418688cf065e0c0c5cd8b9903ee18841f3825d007212dc0c384951166220c3eb82a902ce075c5c94039973a000c5cf8a11166e25241818621061a2e6c005832f03ee233c5cc825d07ce009424a82f504361524000880b06160c8401c8081173a000c1868b9b07ce125417a8b9f12920cbc10d854910160c8401c8a11166e016c4178c2f118a27bc4678b9908ba2b3403f81e2810303ac1548b9302ce0a642528364804b002c0128b9d00060c345cd808b05c2233c5cc807f065e07dc5cf8b3712922844353862107ce125417a88b31106173c1198081102a0a9463a8b9281172e7400188cf17320c345cd800b065e07dc5cf8b3712922844353862104ba2c441f387b30f622e443278163004a125417a80a1020a230c4598883117a230451685cf011502865ce8003065e2e7c10d85488007155c001408b851608cc607856501161362022cabb008900ae015802d01e1026e5cd843f0e81025e5cd851d046a035c1d34095815a091a046cb0f173d00de1f782a512ee00dc055408792922e7a042c949040d01f6005802480530e9c0148aab130501c6513842d15b63202034cb990a662dea033c3ef006e0ffc07e810f0bea0a241ec405f9342131c4be897f09aa0f7a02ecb9f1676076202dcb9f12ae1ecc355404f96761c4c027848e801f003c005404f819209e2022cb95050e2dd44bc81a6800f1c2c43e847b1c1e001c258403f87fa07b434b4033972a0a1c0208495065601cc12681aa800f003c6e9400597360fac123400380162e740048003000a001c1b9837d06fe2e6c45687b10f6600cc0028b9d000e0dcc5cd88ad0f62000c00484af026a2e52019c02509562e5456781751739001e00281470012000c21682f500162e745c88007004a1e2c29f8b9914d6025c5cd8621126e00cc03f803f1726013c5c884710089013e07b80010306131201fc009172200143c58b9900060bd4535842d0a7e025c3108b9b126e2e745808b37007e0d645c8403f9726321c1fa805d0e1e0c62019cb9d173622b43d987b117222e544b88127116231942bf8b92800f00140a38003173a00245c884af172a16b409a40058012000c216800b173a2e440028b9b000e0e041be837f007e00942558b9512e2213c1f1803317361a0c0058f3d1e4e1cf470782e51c9e1d2440786bd130a2e5434c8dd31b7e12c402d84ff02362e745c8884f07c62aec4b88025141e16fc2c987b51f6e114c580856d13b63b5c32b8f670d1e1ebc44b84270856013c5a08a4d121a0742027ced71f6e34dc258868300163cf45ce85bf1c1e389444485af1e8a26dc2a581410a261cbc395840b1a9d00ce5cc8b41149a24340e880ec800f00145cd800905ea000c216800b05ae14cc22c846308c22e644378007095e067c01288870b8a00cc1ac8b9080672e4c2048c870dba00cc1a44007801210b416b8533173a283c0038b94807f0dfc1be838100120bd42168b9d141e2e442578be3172a25c446c8abb118a0d640038b930a662f6c0b981f509f21ed4125856d03a20a5412786090432015c06387f480670c3c1674007973a2e6438b863d172205fc2ef82fb13662962002c009000610b417a83730682001416b81fb172a116423087e70c8900165c8884f0012000c216803f068205c40fb85d11731000e0048005000e2e4c00183f700162e740198b91173600944b8804f0002060c262404f801203dc0cf871b15d1000e0038033028e2e4423880451736001c019814717220014238800b173a00244b884950006284456780d50a7e2cdc01282f507ce220c57c828b10c204dc3d9854911ca15d4461850709f501165ce8a310989001e0058b9d006628440028acf01aa2e4429f8b3706be009400482f50472013c24a8045023a2e6c49b8b13098e17fc43f874f057e001c5c9814b190e2f7c245404580160f0c0048495056a2b3c17a804517261f6c1f3837309ca22f447e88830502031c15485db094e25a419388710576067461480b0809f2e745088b3706be08e404681470012) (ReplayFast.packedGroup 6 0xbd41f7804917762e4c05d857907b20e0402f838116822b34462805309960acc2ef8127035d017e0ac805e80c710b42ab8be311b1017e56d8b4104d1016e2bc8b9280b3177413f404f96862482025cbd1008f16140104013861a2e72002c013000a2bf43d887b30bbe201201dc083009603c2002c0130012010c002402987de132c26682f112ee01e406c4005808e00a4009800907de2e7450b80050c422c4c62d8b9b009e0dcc5238b9500820f0c1d088310b961a3456a878b0a7e099c4388b99046a154c1394005973a2794023801300120fbc1c089371736013c002851701120af41d38059172a010424b883101e2019402d82f7051e00ec5c9405b8026002449b8b9b011200a41c083ef0a2e0e9c0238af315f6001402c8b950082013c24b883101e2019406682bd07ae13dc119809702c2273405185ab16ea27b202ccb9d0026291a023c0130012011c0098a471739011e5ca828680532e74009894280433cf43418480803302541d34013973a2e4c009800300322e6c1b985570af1004e0098b99004a00f200cca1700262e643d48b131676287a009c01300422e545ce8b1315760914023401397262e740098a110032067c38d89ea803300641bf8b8100062cdc5ce8021162624dc265869f055e05ec5ad40198032000c2ab857880432e6c1b980030032155c2bc8b928033252400c81f5002a2e540018b9d028e008410d8b9b07d60dcc28b80891356202c2a48b9301762e6c044859d00b2134401440598b922732023ca21132d00f63d4886f10650066021800a8027004c2ab8003003226745c9401981522e6c0108b9c8027004c03e801901762e4a00ccb9300b60164009807d0aae2e5403f8043007a15e45ca81f509ce132c5ef804710aa006201ec07f0612132c01e405b81522e6c5ce8abb041d016600a8b950f562e72009c013095e2e545ce8ad50985004e0548b9b11d2238c2628b9c801b000c0068013017e19fa02ac19f14ae1c6c124404f97022132024cb9d002a1f445ca40079b7e001a01fc549173d00d63bc8775149900960128015172a273c56a879b1739009632e865f0c362e7200fc28702be262c28d8b66802b00545c940198b9e0a1c2db8048802b005404e82f5004a02ec00f8b9f0aae0a1c01a801f05ea00fc3108059009e00640128b9f00860a1c5cc81f500b6009405d88df00aa1714031405b899618940f8811e806b2e6c1f583731212145c04483fb006a0a3c5834035831600d42e688de8033007c5cf804f002a30d430b801910de00941be8b9d007e188417a871900b61714443405b80e2132c31287cf033e2b3c08f8463141e080a027c059173a00fc012801f173e155c05d805b002a027417a801900ea013c513842d086e10e42ed869f11be171456d807315b617145908b9f103a2d0c64089ef10da192c4628605122e24b402f891480e70b545cc405f8636017a027c025003e2e7c00a809d017601d45ce803f0c42155c1f2850b044208c4027801f173e00940fc805901760bd400087cf0d3e237c2e28ad50a75013e5cc886f00e62e64437871510662e64437873f0e0a0424080883b007e2e745908b1b004a010c05d864f009d01ce525883280b300fc5ce8b2116360094310801f173e010c2ab80bb002a02740c58bdf00ea20542ed8b070002142c1108231173221bc5b189e7151620ec32e8a4b0e2a1c1439f804f8c36083444c82fb0de6126c432860d102e0814067403f973a0094404801f173e0a1c2ab80bb00b6005417a8855092a0fbc02088a9007e0c8c237804f00ee009402d801f173e013c143804101760fbc454801500b22394039407780ee015404c850117be020203bc043050e01cc1db89bf1732259c0fa85ea80e727bc22a80cf17e206d44bf856080b3155c04c8bdf0d5d013e02083ef1382259c391403f804a0fcc020805907f9007e00f80211739007e01280bb002a2e6c1f5803f00860dcc002801f050e022428b82bf173226ec1d387a90c3a279c056804f0f922e72027cb990f52279c43784ad009e2b5c2c5403f9736016c00a8073173a2e6401f40738f522cec0ec861d13ce0c7a02dc94900b607dc5cf855700e624cc5cd8341145d01ce4a680251726010c5cc8933003d016e0128b9312922e7c021894d1266007c5cc886f0a8d016604780f0807f009405d828701120fac4dd84e507e6010415d87ab147e20541584015802a2e7c4a48b370869005601f8b41172600fc0398019010a2d8c0fb886f106e01dc5ef8bed0312062c01282870aae0bd405d805900b6009405d855705ea005403a807b0115016e2ed823110a62e6c404893300b6269404884c707de010404c8323115223345648874812321bc38682090de208040f2876f151e1aa2045c0bb07de17a4367408580e600fc061865f0c9e2d040428aa300020fa440a40859726193c061807317be00fc02c856f0e26292c00083e9102901de5ce803f10de00943d48b3b171a2a2c2a389b50f8219743e48b0d18b6033a039cb9d007e00941438b93017601dc1f78041115202140128043050e02ec1f7804111521254437855705ea0dcc044849716ba24244ba89bb01e229ec1db80ff01f201cc212842d00e201d4165846e810b2e6c01283ef10de147c0bf83590f820fa430d82fb006501de5c98077007e155c0fb83b701220d045cd842d004a)) (q (ReplayFast.packedGroup 6 0xfdc5c9400f97262e744a183ed002200241f7806f1dae010c01586831e7a27e47278023001e374c707838b127a261429c8b9903ea071c77580bb1ece16fc5ca8dc1050e0f0c02082fd1152006c2a9826f16ea0c8c055827303d2032c2218fb71e4e006404c811b1f9a02442998b7b17a1006e00483ef0176010c5ca80110d063cf476b81c71dd6393c6e98e0f071624f44c28c0313f214e45cc81f51ece0f5c02b83d9043e1034793811b00363b5c00489f91c9e010c707838b127a261429c8f3d00221a0c08d83ef01762e5402082871152370417e83c3173207d40e38eeb1ece389428884dd1f6e0ec4221887d0032026405988cb1f9a225c5bd802c8037006c12f8897012e00842c288cb003229246a7402d8096025a015ca0f1551003e03780231732003c0fa8009173a283c13783ed0d1a2dd44bc8b9507de0c8c055826d050e0f0c01d802d004601bc5ce826f00222e6404483ed172a00241f78b75141e1a344bc8323015609b47758ed7001e393c7078dc105fa0b9449e8985180638942c9844109920afc143804502be250c7b385bf1f6e188428b82290d6a3c9c53e897b04be00ac05d8d4d05a6006446584d70b0a1ebc0f9842700420252015c28707de00ac07882a902462e4a016c6d500be0d8c1b3802f005a14c42958053175100ee004800f050e01140af815b07de25e45cc81f5014a20c403d82a90daa136c01d407b80120a1c447802b00f60eea044c06f00122e744a181c7172501be5ce830d0021008e01188c503ce2d04437871900221e9c49c861d177620ec06087f713d208345ce861904dd008e0118a0f1739008e5a08719159e0e5c46b86430f4a115c51b8b9c8037008c00d86d480cf12bc5ca40639e8a0b1a028cf291e7a13c200ccb991c4a1ca2008cb9d002219dc5ca401180122e6c00c801100a202ec5c94051973a0024143808907f20104078866d05f203142378b928023004400c815f00120a1c5ce89ff011d00660218b9b0a2e0024143808900a2273400480431736145c04483f9172602dc23783730031014629f82e71725004600882f90cda2e72008c00900862e6c02884970022145c143808907f201041b98831074e172c078853f139a210c541819b14a901460048b9b00a2030c2e5808500c62e645c9868d003e03145ce4051973600240338b99173a00dc34680c51726007e021828701120fe402080bb137628fc2f385cf02be007c037822f00a2256a062c00907f20af442f808e815f2e6c15e80af0f8d02e605c8b9c8183268c5988528817f1ae43488a41053d02e656688e5116e068c00a8b94816f01041438b9b002202241fc8497016d02c63878a7d141e235a050cb9d00060c32029c2590f8901260248b930aae000c0298579038e0284002409b941e05b200fc089003e2e7a00bc29b05420a4a008c011002e026a056cb9d026a2e7a054c4a90aee2e7a053c59b000500160028002814717840014029805220ba001c003001102860fc84ca813f0e0450a40438086002a003c00b1c1e1cf41724005800a001a01ec03d173d027659d8b9e8133001406e4097800a090a04ac005013d024600280a6811f266c5cf408b8faa2e7a042c78b173d020e2428b9e8103149c5cf407991762e7a03bc4e1173d01d6002833280e727ac5cf407184362e7a037c98b173d01b60b28b9e80d7191c5cf4069848a2e7a033cb8d173d01963aa8b9e80c726a45cf405f800a047a02dc541173d01564a78b9e80a331a45cf404f8f662e7a023ca11173d00de50b8b9e80672c445cf402994562e7a006c7b1173d001e01b8b9f000e2e4c462855700b22e6424a83ef05ea010419183f3057e0054006828710aa0a3405d83f70af20f644548b9b07022f7c2068033159a16045ce8423024e00a42ab80150af20df4006804100a610842ed880680532e8c263831709ea14d404e8611049e0e94036806b00aa00a201bcb9f0aae001c00a800d050e01041f78b9301760fdc2bc88a917362f7c02f8032800f2e5400387d11739001e0328b9f0aae0bd41f7800d00b60df400384390c4a13ac23a8487172620c401b83ff0d46019c1ec810b00dd001e5ce806517322e7c2ab804309f23cf403886831dae27e47278e0f1b7e0bf4172893d130a14bc02d83731e4e046c1c08f671dd6300c2c98e25172a0bd450785bf008e252c29987b51f6e049c0dc87af000e049c5cc8533141e2aec462855700b20bd41f789a51142065c27a8a5b17261b4404e86110c6602ec03480570a6e0afc30386f7091a177c3b8400794021e3c12f8007112e2f2c21388cb08561614010854b0282144c397872b0672222406d817300c60a545c982f50176015c29b8608808f16fc5ca8f3d00ca2e6403886831dae27e45cf8e4f0086383c6df82fd05ca24f44c2852f00b60dcc793811b0702155c7b38eeb1806164c712805905ea0fbc7e68b930176015c1ec840d1f6e049c3d787b7008e269427a804f1a9e027408f82d30c0e21f41b48bcb1196089c2c2842700420142023cb95024e3f342df8b9f06e63c9c34185931e7a36fc7278a0104be225c213804711962f2c43e870a808f3edc09380511402011a02dcb9f0aae016a038cb95173e155c5cd8b9d10a60dcc21b84390fa212f2032cb95173e155c17a805f17362e7442983730fa210dc21c859480bf23145cf855700b2) (ReplayFast.packedGroup 6 0x5ce807117262e74015800300022e5403388ea8003001400080111736215400f4003800601ba002cb9900ca001c5cd8005172a0b9c5c94007973200c45ce802100d900165cc803100f62e740268041007a064c01280bc80032e74015800300122e4403780f3000200cc00a864f007200a402a8c2f00ea2e540118047002e213c51e8563017d00060098b9b172600645cc84e5000a00240018b9d001a000401a8073000e004c00c8b9900120bd40058b9317360f9c000811115b60014433807f00362e52003c07d02e6001c0c8842f1019001e03e8003173a2b6c05888c50016004c5cd83e700120bd40158b91172a25c4427800714ea1d843b18085131e27ec48b88a10fc9003600c8b9900120bd40058b9300262e6c1f38c8715b600145c8800f03ee003401b89b3003a00240098b9b172600645cc84e5000a0abc217854f0a6e002c1f382f502e600b424a80af0b02203401381fc805b2e745c88b95109e02143ad8690803b01f4170886700fe006c5ca400f973a00ac001800905ea2e4c0098b9b01e600645cc8adb016223140028b91009e2a2c011887910d200b44fd840900fa05cc3b0875b0eca003c48b8a7f146628ec2b9864112560b8c15a87c7003a06ca016c00905ea002c5c9801317360f9c6438b9d0056000c02d8019173213940028b91131e0f7441a859d018e0a2c5ca842f092a01fc34e812105c20aec03e806103ba0cfa00ccb9100622b5a005cadb00262e6c005807d00322e545ce80670035009e5c9846108c9006e5ce802b000601bc03c4019800a00245c8808108ba01fc0328b988017004c5cd800517262e7400581910032026c22e40198012004c5cd837106ea00fc5c98b9d00560644029842f101a2e62005c00900262e6c1ba8371031e001456d88c5173a00ac001803f00962e4c5c88b9512e2213c0038a750e321d5c5cc8981184a10841d18430800f2e540018b9d15b602c44628023005a28cc51d823b068a1ae2002cb93173a00ac00480a1118a01640348b9b0e362e64272800506e2015c00c80070322120c4064007973a00ac0508b9b0086001400c805703ee016438d800900fa020422e848308a100160178f6701422e6c4628b9d00d22e6402181f71c9e002c7078007080624f42c9801b079e1074712800315b601745c880b10cae021c27f8b93005628b453f83e700b21c6c79480631f9a002417a8d4f1a6e011401d8ed70d1e014402488790ec2207c3a98dd300fa009c6f386910fb6309c05785cf0b7214347db8f3d02be171c0c080890f5e06842138dc1000a01da024c0a1118a2e740018b911736018c0228035007617044d9800905ea0f9c079802b145a20dc04280e3172a27a424a8082800b102c0024045918a2e740218003005628b40258a33008900be4628b9d008600bc56d802b000600cc02a806b00bd00660508b9b118a2e740348b99008603cc0178003005628b453c8adb01622e4c0058009172200fc1b882750046159402b80150032022c08985bb00922e740508b9b0056231413a8023000603cc5168a7714f2002417a8b9113d21d0c3b98bab018621a441b404989c601241c286270abe106c1c781bb011a21a442286ee811b002400a849517222e74011856514ee02845cd88c505ea2e4c2b9823d1252245c1b580b502b62f5a045c00900062e7401588c5145a02845cd8275004600fc0798adb172202c453b8a7905ea08ec4f487430ee62eac0618869106d015e5ce80030056231451680a1173609d451d8a33004600fc0798a7915b602c45c88b9512e208ec16182e28087000c5ce802b118a28b4031804300ae28cc47487bc8113160c1d98260810f164c00d8e4f179502065c9808100110216427883681072b340e74081831631d2001c00309bd004e0018012803f000c00f4039800600e201ec003007901ee001809c80f3000c0ba8b9e80ef000c081407580060eb2039c00306b90136001804c80e3000c186406f800605ba036c0030a4901ae00188c080d3000c4b58b9e80cf000c045406580060212031c0030105017e00180808053000c014405d800601e202dc00300ed0166001807280af000c2bd4055800601c2029c00300b9013e00183048097000c1814049800601b2023c00300d5011600180688087000c44940418006019201fc003142900ee001805a806f000c01f403580060152019c003010d00c60018522805f000c027402d80060232015c003008d009600180368047000c019402180062c0a006c0030019006e6a78003173a002c707801b10fa0b4c6e0808b000602b200dc003172238942918ad68033000c004818b0312004c10b8b9a801f000c5ce804709be1632002c4d300c5000e0078003003207d400240038172000c0e38b9280332e645a0801b00322e5400a8b93038e000a00ccb990036008400c8b930602155c00180bb081202a438c886f0046008400d8b9910de08b2011c035159e1dba00cc0191735008600d802100362e640188b9d00ce0eda010cb9b01462e4a00dc01b17362e6443785570006012456d800503ee23145cc8b4100b22d645c9889b115e21ac049809f0af1006e007801980320bd42ab801b076e2e7200dcb9903ea00140538b928033155c28b837314d601d45cc81f710de006401288328033))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000809000080084004000000000000010084020000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000809000080084004000000000000010084020000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000809000080084004000000000000010084020000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 86, 91, 100, 158, 170, 175, 187, 204, 207, 215, 231, 235, 250] 0x400088000809000080084004000000000000010084020000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j15.mp hpred)

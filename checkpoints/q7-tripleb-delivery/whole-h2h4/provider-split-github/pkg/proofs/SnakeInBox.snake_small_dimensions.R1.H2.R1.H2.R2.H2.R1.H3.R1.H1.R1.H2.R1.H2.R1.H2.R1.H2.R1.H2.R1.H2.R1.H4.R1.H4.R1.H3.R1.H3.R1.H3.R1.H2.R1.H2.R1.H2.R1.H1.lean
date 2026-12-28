import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2bf)) (leaf 0x1101bf)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x112a23)) (.fork (leaf 0x1d62b45588b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21e434865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623c45883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xea1b432863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1422744d895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x102a03) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x20238460881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14224446889) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2ec5983b) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(start h 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe619c32863) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43284d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x14227c48821) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215429815) (leaf 0x620bc1682b)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x14622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2d459835) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1111a7) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2744a893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d432855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fa3ec758db)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15a2744688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a899) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f879) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x6a054)) (.fork (leaf 0x1762dc598a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1131d1)) (.fork (leaf 0x1021c436851) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da39462865)) (.fork (leaf 0x16625449883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e324638c3)) (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x17627c4d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x10a177) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c456891) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629451883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e23c4580f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xba15426845)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2dc59837) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2644b893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x202304588a1)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b45588d) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431825) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x87)) (.fork (leaf 0x1762d459893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233448851)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239462865)) (.fork (leaf 0x1a228448889) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xee1cc33863)) (.fork (leaf 0x1762cc5583b) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619431843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c63897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1da1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822844e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1722d41c835)) (.fork (leaf 0x1822e45a899) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12222408809)) (.fork (leaf 0x1722dc598a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d22a453889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842f821) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x17a2b45282d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19a3144684d)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xea1941a825)) (.fork (leaf 0x1822e45b899) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x2022043c861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae35469893)) (.fork (leaf 0xee1d439863) (leaf 0x12681c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ca31452865)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17a2d44e895)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe619c31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456831) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x12223c46889) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2ec5983b) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3945686d)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13623445883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023045f8b1)) (.fork (leaf 0xc217c2d84f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc32835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62ec5588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ba334658c5)) (.fork (leaf 0x1d61b435863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x15626c45883) (leaf 0x130830))) (.fork (.fork (leaf 0xe214426811) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ca1b432863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2744d895) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x85)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1a224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x20238440861)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0xce19431823) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1762744d893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be33c6584f)) (.fork (leaf 0x1da1b43284d) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x10e18d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1f22e45b839) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1be36c6585b)) (.fork (leaf 0x14624c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822f45689d) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842f859) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43584d) (leaf 0x122814))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f89d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a839) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b234464889)) (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744a88d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646b859)) (.fork (leaf 0x2022043f841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c428831) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea39462865)) (.fork (leaf 0x16625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822f45d89d) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f63b4758cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c456891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023846c8a1)) (.fork (leaf 0x10d18f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c27847)) (.fork (leaf 0x17a2ec598ab) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be27c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1922a444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda1341680d)) (.fork (leaf 0x16e2cc53837) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22e454889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ae2644b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822fc5b89f) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19631461883)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d432835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2444688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x1ca1a432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e895) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5702e)) (.fork (leaf 0x1e62d4598a3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x1021c437851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x1762ac4d83b) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10f1c5)) (.fork (leaf 0xe619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227448821) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45a839) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f636c6585b)) (.fork (leaf 0x15224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1722dc59837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1fa2f45689d) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca31461845)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc33837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f63cc758db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1822844f891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105603262))) (.fork (.fork (leaf 0x10c153) (leaf 0xde19c17827)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x20220438841) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec59893) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x104147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x10d1a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17a2ec5689d) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e42c839) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e470881)) (.fork (leaf 0x10e1b1) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16224447889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x10f1cb)) (.fork (leaf 0xd219c32829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623445883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214426849) (leaf 0x13a2540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1da394668c5)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x63e)) (leaf 0x2023045f8b9)) (.fork (leaf 0xfa1742681d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1cc32855) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a23346584d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19623c45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104a07) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5)) (.fork (leaf 0x16e2d459893) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233464851)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x16224446889) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(finish h)⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431843) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33837) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1942682d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc4c839) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d6334658c3)) (.fork (leaf 0xee19c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f63746d85b)) (.fork (leaf 0x18622c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1ea2d452835) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822f45a89d) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10aa13) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844f89d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744688b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0d416825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f861) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x79072)) (.fork (leaf 0x1762dc59893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a625449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae324638c3)) (.fork (leaf 0xd619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10c177) (leaf 0x12b826))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1822c456831) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e634c59873)) (.fork (leaf 0x16629451883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023846f8d1)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19426845)) (.fork (leaf 0x17e2f45d83b) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19226444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2cc53897) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22c454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16e2644b893) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822fc5d89f) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b235462855)) (.fork (leaf 0xf21d432855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x114a27)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2444688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1b434865) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3783f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x5602c)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x10c16f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239452865)) (.fork (leaf 0x1a22c448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x2023c440871)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x10e1c5)) (.fork (leaf 0xd619431823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b897)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822c4568a9) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xee1bc33827) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f636c6985b)) (.fork (leaf 0x13224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021842c851) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1da2b44682d) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1da1b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x131832))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822e45b839) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1141d9)) (.fork (leaf 0x2022043c841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae35469853)) (.fork (leaf 0xee1d439853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0xb956b236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43a859) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023f470881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x14224447889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2ec5583b) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xd219c32849) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15623445883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xf21d439835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023045c8b1)) (.fork (leaf 0xc217c2d81f) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422644b889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2c4568ab) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d61bc35863) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23746689d)) (.fork (leaf 0x19626c45883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0x1ca19431845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ba2744d895) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3b85f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7)) (.fork (leaf 0x1762d4598a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d2394628a5)) (.fork (leaf 0x16228448889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac32863) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1dc33837) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x110a1f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x123896))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422744c821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10f18d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce19c31847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4d897) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x18624c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x18620c21803)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1da394568a5)) (.fork (leaf 0x17a2d45689d) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842f851) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xea1942a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x14227c4e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15a29416825)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1ca1d432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2f44e895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043e879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea39452865)) (.fork (leaf 0x1a625c49883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43b859) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b448831) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124898))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629c51883) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11018f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11e23445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19631c61883)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b43584d) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227c4e899) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1d436865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2022043f87d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x5b036)) (.fork (leaf 0x1e62d459893) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1121d1)) (.fork (leaf 0x1021c437831) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x12e25449883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec5583b) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1111c5)) (.fork (leaf 0xe619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1b62744d81b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c63897)) (.fork (leaf 0x104177) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622b454831) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21bc2782f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63cc69873)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19224444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x19222424809)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2b44e83d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xd619c32863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844f891) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc54839) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1a433847) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d459835) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1101a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2ec5683d) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1a432863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023c470881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c48851)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3a472865)) (.fork (leaf 0x1a224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec598ab) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623c45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1541a815)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea35469895)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x37c3f8600bf1742d85703e) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 95 [96, 93, 91, 87, 127, 31] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x235c498432783562d32192caed16a50c8e21883178a4613b218ac997133e2d7a188c52515fe2d3a179c94105e50c3e1fc83e1061b0e541cb81a0860f0ba448e82f3928a06ca049c09304190bc65d4876485df208c50c89de85db235446c81a285d72d3c10a8b9f04210ba648c818312390b9e1c6838903410b9617f824285c70e4c1c881a085c30dac1b881a485b33fcc801422d845a38ea168c22d1c710b261168e36858f08b471a42b9845a38ca0edc1db1a990ac60ed8d4a855f076c6a442ad83b6351a155c1db1a8907960f28d3e8553079469e42a783ca34ea152c1e51a710a8e0f28d3683d307a469042a183d2347a14fc1e91a390a760f48d1a853707a468c42998016344214ac203197d0a4e1018cbc84f3080c65d4275840632e2139c1e7193907b60f68c8c84e307b464541ef83de31fa103c1ef18f9078e637820703c63182136c20718b909a65a485b284cf2d142d14261968e0b6212ecb43059104565a18114812f2d1c04b40859686021212bcad30bda1d92128caed048b210c504424387e20f82120c69d0d3e2d7a117ce4f108a3942116ce2f000238c2115c8c5118e2d7a113c1a7169908960288b4c83fb2d2c3928bd30e4507ae64a8c970bdd07a668a81b91a2d07966998d35025b2d3409686d9169d077e6a78d5103bb05645a641db9a8206f46a140f79a0634045c78cd881cf039c676400b801633f467681d9001607fc1018cfd01ee32bc65f8cd10016080c0f38cfd01ee33fc6728ce719b2333465e8225195907666618b8d198903de6768ca51706329a005c22701ee080c66081ff196607f465181ed192607740ed81df03ca07a40ec800b20023ffc611400b801630c20ecc1d9187d07a60f48c4883cb079462b41df83be319a0edc1db18ed07760f58c8481ef080c0ff81e703da07bc66a8cd7198a32fc6578cb1194e327c6468c7f0456078c0ee8c5f18c2316c62780f7189908ae637867318d5089e10181ff03ce33a46758cd9042e334465f8cb1044b327464a8b7d192d085e66c8cc3170e3312103c207189606d4626420783ba313a101ccb5037632da0ffc1e703fa32820f3c1ff0406079c0f181dd18e231cc6358c5f18c2316c62780f31899080e0f78c8083ff07b464741fd83fa07bc0f58c8283fb07b464841ef98f2000c63d41ed990e06dc64441eb83b6079c63a41db83be076c63241df83ca077c62a41e583d2079462341e983d207ac7ff8ffd184107ae0058c2e83d3076461e41e783b6078c63141db83be076c62941df83ca077c62241e583ca079c7fe8ffb183d079e0058c2c83cb076461d41e383b6077462841db83be076c62141df83be078c7fd8ff91839078e0058c2a83bf076461c41dd83b631040ee81df1fee3fd460c41df8016309a0eec1d91869076e0ed81dd1ff23fdc60d41dd801630a20edcc3703b32d1c619400b96863092004c00917a2002a0eac009179e002a0e8c009179a002a0e7c0091796002a0e6c009178a002a003c009175e002a002c00516de001a0dec00516da001a0ddc00516d6001a001c00516d2001a000c00116ce000a0dcc00116ca000a0dbc00116c6000a0dac00116c2000a0d9cb49168a2d6a0d2cb4716862d620d1cb4516922d5a0d0cb43168e2d520cfc00b168200220cec00b167600220cdcb3500150666599800a832b2ca400541939606002a0c8ca930015063e546800a831b26d4005418b9362002a0c4c857000d061e42a8006830b214c003418390a2001a0c0c84d000d05fe425800682fb2124003417b908e001a0bcc811000505de406800282eb201c0054173900a002a0b8c803001505be379800682db1bc4003416b8dde001a0b4c6eb000d059e374800682cb1b9c00341638dca001a0b0c6e3000d053e35b8002829b1acc001414b8d5e000a0a4c615000d051e3068006828b182c00341438c12001a0a0c607000d04fe2ec80028277175400141398ba2000a09bc5cb000d04d62e380068267171400341318b86001a097c5c1000d044e2df8006822316f4003410d8b76001a085c5b9000d041e2c38002820b160c00140ff8b02000a07dc57f000503e62be800281ef15e400140f38aee000a078c0070aea0012076c0070ae60012074c0070ae2001206ec0070ade0012063c0070ada001205ec0070ad6001205bc0030ad20002059c0030ace0002058c0030aca0002057c0030ac60002056c0030ac20002055c0030abe0002054c0090ab6002a053c0090ab2002a052c0090aae002a051c0090aaa002a050c0090aa6002a04ec0090aa2002a04ac0090a9e002a046c5390011022e20c800881070ba4002407b85ca001203cc2e3000901d6170800480e70ac40004071855e0002036c2ad000101ae155800080d30aa40004067854e0002032c29d0011018e09c800480c304dc002405f8266001202ec1310009016e097800480b303ec000405781f2000202ac0b3000901360578004808f02b4002404381560012020c0a9000900fe052800480770284002403980da000201ac065000900c6030800480570164002402980ae0012013c02b000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x151230ac1bb0c31184e0968b490db5025e30280968c230004159460f839a26da306c1b901f910760e6841c8c1706f437b406f836e01ba016c1b5005906b60d68b4c827b06f409e44d7839e135a0d4c1a9169918260dc86b8841f083c5a7421184222d3a109c213169d181e3918b4a8be71c745a545f18e4a2d2a2efc71f1695176e0ea8b308bb32ae45a945d7957a2d4a2eac0091671174e55a8b528b832afc5a944ef956e2d4a14fc4ef16a509e60db85da83df00242a641d994ee14244ee40bb853e02ec6858d010d2e340a05dc5c104f233b40ec827919da170405d81ef19be331c13a81ab03d609c4103857704da31645b98c5a83b3336466e81d903dd02ee66180bb198917460e38b5c8a932d4c57787550a91173e06680c9034117363ec85ed0cbd172e39b82f28b932d340a98125044d07065a6811f038206a220bc59d082d02162f78084885710ac0d045c7801215322e2ca57180e29422bbc57718d909e613c8cf48ad715ac7e345c38ad63f122e0c27919ed07ae0f58c98835706ac65445bf94f6295a2dec1f5173207e22ddc825124116e67d08a851f4516d675083731d4516ce6ea87951bad16ae77989471de916966ea879b1bad168e70a82871c2516866f18de51baa375c6e48bab1b81162e75088b71d4516263bf8b4e8b0f0f7c5c283e68b0b0cdc5b883328b070c3427a458194ce158a2bfc0cf04b106be0d78b4c8afb2b2c5628b5e8af70f945dc83de8af3250c49f8b5e881b235c46d8317862e2d4a1f5cb4f0432084a1bdc3eb069310141f34299969e180c1a442938df61c040d14287850e1ff45a742738816103410bc6030d01080e2768b5283ff1c0c38281a283d306d42c441e78d9e2d2a0f2cb4f0daa1e3c3c141db91c223740d140e79d420dec751400b8af215ec0ed81e503da34c40f4829304e6002c0f381ff040634446808d131986085c0738cc51a06190464b40e7993a32c40738cc51a06199c65340e7997e32b465e8cd319ca039c67c427384e6333414c80f719c10a4e14c80f70526339467d800b1a2515ee0ef8d5a8af335b46ae42a183be35620f6c2a10af209e467d81ed0526339a2bccd0f04f233d46768d0d1a062e44680427983da338c670821703df078c66441ed83c609cc66741e384f215e42bd81ed03de15dc0f1457b83d6326a2bcc1ab195515de5a68c6b00a631a22bace21000e388a2b9ce5d000a397a2b8ce6b060639b22b7cf2d135a3cba2b6cb4b1f2e29e47cc456b9f8614247e045699fc607547f242959fd600247f6429384e6334c14a81ab03fe32ba139c2930ad207ac1394569835632b2106c20d169d08fe6ea823f1bad06ae6528605194d069e2c8865a80bb2d340d3805d0355159e4c4898316bd159600082fd057a0aca2b1ca571812294a2b0c5e70ec9157e1fd85e90cbd15765338a548ab718742c885888ab323942f185da8aaf19ac32f4555825a18143be820c8aa7186c30e81a28aa321742a7ca6514a9152e4f08bff13c515265a98ab518222af210ac215169d13c62788b528a8f2d4c5768ab48a7f1c845a5450995a214245a9450f8d0a143c29ec691036514ee067840b07c514e65668abe8a6f123c24a8b5c8a6b210c49d453387f20fec33045318fba2d2a297c86b10e2068a296c43d08760682295c9ad06cd144e48e8bff123d143e34281410d01143649d83931261142e10d821280bf0834108805f09ff08740d244fd8d521aac5af44e39436285c50a8a1903661a8c3528b5e89ab3de450e8f7a89a70b841b244d194ca218c52944cf83e62dec0fb44cd8bc6196a265c7350e622d7a264c7330e722d7a261c05d034913063ce879716bd12be36489e689532e6c0d644a787422ad2251cd8b1b3d127e6ea82211bad12665eb868a892f2bb447784939082122e49d8bdf126904e609c814d0345122649d8be11271121e42081a28903210423d447d8d861ae2237c8c108dd11ee5768a0a88eb3eac0e78fac872705141c9447385020932237c695136d0f0e4218aed07850e7e3ee839e88db2684196446b95722fe455f446987c62f041ef44659d8a3b6a231cf3b039a3cf2221cfcd088511765e184f288b71e245a7444d89720d821dcc3b91fad110e1dc8fd48883285c50a8b5e887f188432e441b880a2d7220ccae915c62d7a1dec4210779105e3ee861f0cb910565a587dd0dfe0ffa200cb1715d21fe459c43ff96961c840b4871e87970f2c5a543f38dfe2c7c52b43b5876a2d2a1e7c61b0bb50f2e0b7816b0e390f2636481b2878b12e41b143c3874224c21e0c50709e10efe28384f0877b2d4c29183868777254c5af43b99fa207447e943b582c2058c38e43b38eba1d6c0d143a191e20e821d8c68117c61a0a1d7c7590eae068a1d6c7dd0c3e196a1d5c6ff14ad026e313865a8033006404d413f827e068a1d0c8ef034506c60d88b4c873f1fbc127439d8cb62f8c32c4261908a09820a4c14903650e1e1c38b52873724e460a8932872706240d9438d904a2b344ee43878a0a13ca1c0c8f70eb2189c2ed435b86ca2ed41b043558eaa2d4a1a7cb4b0fba1bfc1a6cb4b0b3a29b438f434b85f60bd40d0417f926205fc49b4349969e2bc43bf434783721d3436086b886872b4c55b4341969e047c10a433f8e561cc4179433b83721b0437d86b886732104498432d9272301449b432995da) (ReplayFast.packedGroup 6 0x203e1f28bbd07c120366d98dc88313062449c480b8c0624dc0bf81490d0d20262f58922900f0bcc0d98837127520164ee816b13c9163e2c781e890071a2c5ef86849003166434886608fff0bcc0d9881f123d1da653287688ffb1a3c2fc86868fd72d4c3efc507053d1f362ff82788f7f12ac24647b5931616743d3c5ed0fce196a3cec88f112627922f3c68f0bce197a3b4c75f0ed1157e1fc868f0abd1e6e05f80c303411e561078b9b0421193636a864c8f1b2b3428484f08d1b17dc347868c8f13164c0f4478789c61d7c2cb86528f0b2d7c2208a7113c11e0e14082588dfb1bf437c81a28f0317dc3cc863e8eff049c306477d86622ecc19a47738df211f23b8c5e90d1e197a3b7c63912f617a434787dd0cbd1da64f289e310421b2c0d9418593c606144ee47638dfe1f4a22dc45b17d619023b0c0fd03411d7e50c8a1b036512a65a684a9064d1b8637f8a6714b519b617f80c30dc110ae40d866c885310a4215473d84fa0a3c5ae473b857618421e0c3c116a51cc65a98505053d1ca615f86108e4f04943064725887210dc0d04723885e1c8628184f48b031bfc2c046e18066056c01646b38c6209e2358c83d0c550b467be82d08d5f3d647b746ad9eb23daa157cf4d1e460aba355cef91e191aa615c8ee88d4f3b3c77446a59d9e3b8a351cea71d791a7e1178e908d3b39f474845759cfa3a5a2b8c5750ae119fe6ed8dee8b6f376c6fa45a3855637122bbcdaf1b8915ce6d78dca85470a8c6cf456f9ac635f22b6cd631aed15ae2b6856b0d663d3a2b6c56f1eb515ae2b482af0d623c922b4c5430d5e3c3a2a1c5430d5a3bea2a1c2b90d563b9215cc2b90d523b4215cc29d0d4e3afa14ec26d0b463aa2136c22f0ae63a4a117c22f04da0a7415c8e44845f08bc73f426d8a8209b43528e068a8311bc3518df088df104c34f8ddc88270aac34e8dc685570aac33f8db085570a8c2bb8da08547077c1558d8c83bf077c1518d7883bf0a6c0ef8d64839b261c0e6846e879f23c42f081b70e9e17fc1e742dd96021b8214bcb270b6d027e14b809e81eb104c07a42cb8a860b72158c5410595021e2a0808683c7078c15841eb83c633c40f5856d1a110a6e0f1829b0ad233ca23ac4750ad51ae635c856a8da311d4368471f8d721b4238ecf771f0d1c6e7ba8f868e333ddc7c247179eea3e12388cf551ecd1c3e7aa8f648e133c6416446f79de23c1a37aceef1e0d1bce7788f048de33bbc78246ef9d8a3b72376cec71db51bae74e8eb28dd33a7c75946e79d3e3ad2372c2ad1d1108b66fd822c8dc737f411646df9ba6379a36ecdd31bd11b6e6d38dba8017002c6cc42b199e20a6a0f1c2b103c6332a158ccc719bd0a567ed829485533f6414a42a19fb63f7a103cfd91fbd02ee05d8d80801702ec0058d8283db081c6b340bb8db60a8415882a9017607b469746db840e35aa36cc2071ad10a567ee829487733f3c1dc456b9f7e15aa368cfbd0ad5170e7dd85c28d9f3ee42e144759f2a11d235ccf9308e9156e7c8855a8d6f3e3c2ad42d19f1a0b4235acf8b05a115be3598f4a85933cac16442c79e520b1a231cf2708c615bc79a446388c63d0a359c6b10d663c842b78f308d67118c79f46b19e161abe77b86ad9dc21aae76686a99d761a9e75285a39d1e15ce1178e7a855b392c15642a79c920a9a152ce47054915c6721829c845f0ae42b885731c8208bc72945738ae639822b8c5711cdd08b6707822c84eb382c13a42719c1209c22bace0504d90ae635282b90aea380c2d18e168aeb15d471246a59bda1a8e6ec869f9b861a766d6867f9b3a15de6c482ab9aea0a8e0ef8d608537341c0f541df8ada077c15582a31a4e341414d41df83be354a2b6ccef0ad3331c66d41ab98b606aa16ccc5903550a5616c82950ad23fa214ac2951fe10b6616c856d0ad23f9a2b6c2951fdd11d623a8fa90ada3e7a23ac4751f65156e2ad8fa70ada3e722adc4751f610b461688fa50ada3e6a168c4751f5d0b26164856f1e710b262318f46858f0b1c2b78f36858f118c7a242af855e15bc79942af88c63d02156c2ad055e08bc72d42af8ae639a2156c5711ced0a9e15382ad045e3962156c5731ccd0a9e2b88e74854b0a94153822f1cad0a9e2b98e64854b15c4739429d853a0a941178e54854b15cc731429d8ae239c2116c22d053a168c70f429d8aea38b213ac2d104ea168c70e42758aea38aa138c2c904e2168c70d42718aea38a2136c2c704da168c70c426d8aea389a103c207055e02ec69582a6840f077c6ab41eb83d60ab4152829d1a5107ae0ef8d54835709d40d581eb04e2081c13685768a6b0a4c29781a30b5e156a292c5250a69017e02f8b4e81fb06e40a9812501f919b60008869107e204a335cb4b14ce1b3c3924559836e186c2ac4539836a156a23ec1b908f9142e29c8b5289fb2d3c08f850a89c7285450b84fd09c50ace00082bd08460aca333c1b902a2049c07e44cd8c4a1332200c1b7079d0e060db838080130024200465794c229ec52a432386462d4a2a6c4b5001210242a646538cba2f6c3314545849e2e9412941d587ee075424a854489e713cc5a940b5837602d2327c4f316a513b62768b528c9b1e1c5a746478f062d3a320c785169d18fe3c08b4e8c5f1c9c5a5462b8002204a0e7c1cf152907460e88b0a8c33001442c461783aa))) (q (q (ReplayFast.packedGroup 6 0x10241f34b5791ae2d4a072c0c501c92d565a5859114d12d46362860896932d3c140812504292d1e50c883b14152d1646a884116150946541825096872b7c2ed4b41929a068a391c42d085e0682390c7210e4610b40d04b3f88160fa20e5c1cb038a2d724a6c0b1015a1d044a64b3d8e121c3a029c05316992cee01d803f03e92ce643b887512252cde54186e0966b3bf4599ca391e22118a598c4410a951e56011801b169e13fc0488794965f36142648d86965b36140e58d8696571e545a74047808e01540fa4041808201340fa4b298046006c5a7828300bd2c9e32f8bd30cc12c9637f87dd12261f4a43cc879134e0cda2e5cd851b0e1cbc2e549138ea61d440d149119222244c4ee4b1782de06ca571c6050c062b8a587cadb0bb52c2e40d862a96133a845df8ea28d571aac1574ab3969a055c5594b0792f625ca122ca8304891e9631385e10e861e92582c6cd14ce2772581cb4b0b3a1fbc2ef4b0183e2010c0fb4afd969e36fc2d98aeb9b92377a4dacb4b0b3a26d2415ca35105513fe10d84fe95c702d410e8b4e95a30e2c28384f495971b244ee4ac5818a271a55fcb530a4613ca55ec8e711d6068a3d2c8eb0c0209e22d2cdd51bae16943d28b5e87230e4415d82f5118116866f285a11b7e372255dc75f141d2ae6576850a8197032c01645118a2219040d94ab786662ec41984ab5946a3d82559c4b9044d2ab62f481b28eff054c3bf4aab8eaa2a9e5788ac095431fdc2c44a9b80a2113254ccacd15212a5e3ee8b4a952b1f642f6865a95271d2c5698ac09523277c5f389e4951f1d545778ac0951b210449a4a8b908218aa543cb4f04262e04107437986f22d72542c28d044d04fe5768ac0820f041c0bc813e94fb0fd41c7880e94f318cc3e64a7395de174a29ec68f0a7929be3428bdd0d1101860f8806103e90476080811d0c1929a65a586cd14ce177a4acc6230cbd23de28288ba902b23dc48d45b98b72205235cc5b90d711c264ac8708855f3d244ac82ae85a316e416846b58b721ad22b5c2d91e9225640d588490ad63dba231c95908c51b6616c86d88ae321242b8422f85b221240d5822f1d2d0a9642482a488df0b640d5846f1be90a9e42482a68dcb212437240bb85b202ea15cc1ab10920b6415c8ee284db0b6442481ab04d91a7e0d582d910921a7a2d1c2d90356168a209c2d90356104a14ec1ab05b2212414e8ebc8a830b640d5854094bf06ac16c846f1bdd0a8e16c81ab0545077e16c81ab03bd0a6e16c81ab053503de16c81ab01ed0aae16c81ab0556372a36dc00b0db51aa616c884903561aa238fc5b90e3d11d62dc84748da316e4368455b8b72156a35bc5b90d6d1c467a487108e1f3d2438742c792b20b1a164c9591e360b2251ccf491ea128d67a48f529467189431481a2825304a43064a3182a205540d04a2d8256084a515c15d02be0682511c49f1bc5287e52e8a6316bd28160d9875f1072283242bc83f10ad280647188e5034527f62598127044d27be56685d893ab2d2c3178be70a7d274e6ea823d1bad27461b880370669273e58f8544939b17ec49a49c784c615124e1cd030d2e34024e0ccc30c4633124dfc75f13c526f60d1881b13cd256e4ad81a29377055c1408254828325140a089369373208c0d949b7969616444dac7e70bbd26ce0d582d91ae60a8a4d8cb1d0b81269e1b6836f16b9268e4ce8972933f0b84169836683d316a42c681e8933316d475749979b0a1ccc5a549958b6a3aaa4abc3b90d9e110c4ab49898c7e2fc42c4498794da20b24c1c0c504c615124beca6514b1257e422852a92b72b340f6c81b13b9002e16c8d5d03da002a16ccd2303ce34920d5cb4b0356167c16c49599e3e264478e49579fc20a520f6c1ed017517f631985fd04f10116258848c805f0114017802c92ab060c0bd893892a7055c0ac8a5292a30fd41f446378c6618dc0d1417d830e05f4499494d83461b5c19d4947830605ec49d492b822204d434149298d0e0434340418983020622493cb5315e21762492c6930d2a2d7a48ac68f0bee1a2a47bcbdb124123d60d985ad0a1d23b634785f70d0d2346259848c880317f420048cd9086284a464c157118f0a2412647e38d261f8c33148c596961674536829307fd0afe15f88c091872d340278b4d097e04ac0aa822691830b5430843b18c060ec245fc4f709e91a6634d869916bd22f6576888e8f17180c3c5437586ea069245dc52309e9211e14088469173181410648b795e222863018930913336140e48d868a2337543cf8dd683d735cc2b641e38942144430b40f783c603dc0f548979d023a52397cd850e5e361a12bc6c70fce095a447c2f309160cb441d888e91270bcc245488f8bf206ca446c5ff0345221e5a586c70e5e17c2442c9450bf224da440cf5d1ed921fe3d181b290e720ec0d9485f9b5636ca320cdd50f46375a0b2c64102ca162242cc82514ca201242bc8170c550c2e18583050341051649d81451261215641289e68d771aec304485395e2180c14c81650c8121463658a1b13b5213e5a7878f0c9921360e384d690973bac78048499c7a209c71f484782ae093216bc2d70c2120d6097810b0d0520c61798936905f177c09885f0905b0a4c529482b9ec220a67b88f80903b055c5a648158e3e1adc1dc86cf040e110c15448138f2206ca408c28b16b9) (ReplayFast.packedGroup 6 0x284264ccafb1675325e20580cf07bd204e3c78812992b264419745cf8b9e0f7a4d1c97b164618b44d14c93964618b43e94c918c3e26a43fe88f4853b0c3414f426d9b3631fc4e0826d0d462c2414e495799021b444ab4c8f893e36fa0a6c14d13b9277e0f389de991b37846d585769917299c37f8a529913366c4e08d5d0545163e2d4858e8b6f16dc1384c8783ce0ff25c0cb53159e2e0260cc109183132165338c46990729945294c4b904a312a584cb091d1932067e48afb1f9531fe75b88db1d7131f66e785a098f72d4c58f85d697ab197c5ea866298f308f411c81a494472d3c6e08dcd144531de5a9850307160a7a63ac0c507f20f825e3cb53178e13b2639cf6d1dfa30c2437cab51ee121a6434886f034531c650c89e498df19fc2b84c6d8b3e2d2a635ca19152131a65898b1b16bd2bae6d5849f1b662baa633c15102aa0c32632c40b01720f8a631c1a3157a18aa630c39907bd317e25c82f906b9317625c830906b9316e27f82148537270414d4c099b6a37246044c599322197a62bca391d3131563e58dea98a7218c43381a298a317bc0f84c4f94ca27925e3cbc709e1303e3a38749034508ce1708233134d263648b8c0f12350a6e4e1829a92430f8c1ef898d11e62482626c9fd07bd312e4bb89209893055c3c14c4794ae302c52a4c45850e1f041264c43875e0ecc6128b4e8ccf1c943334c418e06182261fca0d180a283a61ec15302b60c321f7c40507de0f8a61dc75f18731b242a54b9387da2e4a61bc2711bbe37ca3cbc7970c1530d603181a4986701641064c3196663d72617c5ed185d09c65e68270855b2f341564571979a15c213acbcd04e91b8e5e686e2845b2f34116426d979a09b234fcbcd0d3d0a765e6829c985f2b4c48c4c2d95862492615c62112fe25ca614c6cb0a7910a621484910919309e4b880d507c13096140824c80970334025802c98470c441224aa791d22a9a610c053044d307e4c5859d0cb520ae5a98ad311ae1762376ce811d3630743738ec30dda3b5c3788eeb167a3c0438b8b75105616e260ece9b13310d0e5a988df0685306e30f87d90fa5217e6f185a10b66217a60cc51703e1305e57c86011675304e24d84910a9530466c287371b0d302624f8dde962f20bc58b85f0921b191432189d48c2f140430b4375921a24244ee40e79d423a8c0738374980f2b3409f4807910a201a601c59103452ff600281b297f70bcc5cc85fb06592fde10d81f697eb07dc0f987ef0bde196a5f8c7ef050e0952556caad060d2e6e4a08b9a965302445944bed85c20f125f3c21f04322d7200bc01700220c325f0c15908e52a1e00b80110619048e5a7821b02462a1a3a7c74d0e9e068a5eec4bf00a20d725edc6d70c1103661498b4a81af036406b83348907131c2418a5697b32d4c47985d297a7299c5a54bd193722f4c3b84bcf96a62c743c04bcd9c021fbc6ff40bb817635cc6bd47898c521e225e5c6cd104a27725e2ca1b0ebe17a41834bc3850e09625e0c83d0b5e068a5dfc603125118d65a587d714d118c6318863503452eee028840b06b92ee61d98ac0976b178c13c4b3b9262303449940b5834a13fc03f80418082011c59d80b4806329645f68a50805300a401881a897631c8c3064baf87f624725c7c2f7171d2bd657a85d4975b1fdc30f86868ec72c7c3fb861f0ec52eae58f81ff0fee2ea630f87d2974f23bc19c4b979696165c5cb43bb92960eea5d2c9a1135a0f8a5d1c7f50d261a2a5d0c225044d2e7604081f09737208c40a4b9985e606cc41d893a972f04444ea4539815e14e25cac75f0daa282a2d8c5b10b5e0d825c9c3f716b92e4613180c5049d2e3e1f883e6937317a43478660886b2b343af89bf15321b244dc4433886610d44fe4b8d93520ec23c0c8df0f01232606788c88a730a4c29c4b8b8b22198a5b1cdd50472375a416c87510ee0eba3c0cacd0f011b7e533882c8dbb1b7c36e8dd51bae37346e08bab1b7d2bfe43b8a52828f19740a3865a946b098c12c419393ba064c4f049f18a122b3455f478196a613bc5fb85c08e230424333470f93e22d3c220875f13ee1e02384c7090e210b261648710854b0b24387427184e20a9205dc0bb1b291c4651a87108ad328d47b1446388c63be478942ad855e21240d582d90ad10a9e1538849055a3a2a53cc2a71d0d28e61538e8488c7118c51c42c79e2e0b1a4fec0d116c5131e2638b4c8a532bfc2948b4e8fdf1fbc5a549bd959a26f24d8c263018a055c3c142bf860a0e2415f485b93622d4a42bc85b10ad25360a989fc90a7214c5a744a5892212945a586ff0ac523763a485e50d651dfe05b894c872310dc1c846f991d629e21fec4350efd078e1fe81e28d831d1c36086f90c1110ae46e842a970b07743e4824c84bb209c12e4997932e361a2b7c6d90add0e062f18601070121e64328b8510f126264c48b4e971321dc43a81a2970f2bb42e04b85894212745ae4b83886610d40d04b818e9613ba5bfc7870a952df65a9852d053d2dee06983e096ef2b345a949ef96a6235c57689ee96eb3c541634b7381a61c925b8c8d90bfe0cb25b7c04f00592db6132825b16b92da65b48b528e531ca40d04b6b959a17025b4c8d715a61d144934b6791ae2bc449b4b658e42034c4074b6381a606825b0cb53101e0a7c069872296b716742cf832e96b3)) (q (ReplayFast.packedGroup 6 0xefa6b3cae1195534f6283808103e9337628c8cdc8b733edc68686f3167a1c5c2dc8f811ee22ad45ba8f011dbe3baa680cdab1b6615cc6804d1b9dda3c0257bcaf70ba92afe2108505157d34566d5841318de323c52f4383928a24e21bec51909f613ca119cbe707060df2118c2330462269a048c09100bd189607480bd15591806312860098e731cc7bf4c9f9ef228747bd4bb1963a20b455348c1872a23023b1c1b305e61852388c0131761199e00986668dc71f743b146178e8e185a212c4250e210a9e37182a6845b08b415346e58dc61b921dcc22d0dc90a861dc82a0840f0ee410346ef993e1bba686cc9f1db1328e64f8ed6817702ec65142759bf209d2650cd9119412486234892097732c7c5dc4cdf9a1a2d4a611cd3d16a5302668d8b5295932b245a946b191aa1ac2470ccdf16a521ee2918c228a7302ac29c47818f022d4a3a1c30310f5120e470874288472f4c24142bf88460afa4a6c94d16991dce3a886d70ee504560f3811484d3014c1344afd9a2a2bf233fcc0915f915c633f85709acb1b5c5504d6380ee07c269fc1e71a7d0fd61c583f5101d2a865a786031541358657c86d70f15052e61f814b0a95356e50d86d3187d183e271860f08811846282829e859f0b3c3084d598fee24a26abc7f7192135564c78b0e9aa730fc5088afb0aa9297e52f857098cb0bdc1fc8c649aa33a647574d4f8fc21f54220461382961b2c3094ce5967a3c0467241d383a6084a6a6cddf0b6d345668a8c0886fb0df427f4d4b96663bf46a4cedf1dcd351e4c28a1e9a2f0bcc3af8d17036535161d98c069a872c7c6034d418a96079c0f8446f8716090a138c46f04e134fe532882513b934f628182e3053d34ee1d786d7053134e63af8a109a6f034c1864d35935a0f9a699c5050e460a7a698c60315f223b434389290ebe30fc50886d51a5f20ec29e4d2d9dbe3baa4bbc9a112ed34ae2fc8614993b28542208579130a144a287c53d193a143a694ceeb167a3c045ba88299ed23d5c26a88289a4f0b5c59d4d2598a6205c0d1491f928a247a691c4a30ae5348617b853a99ab03a466a467f8b46127c33f4d1f935a15ea68ec38b171d2b265868ac90b81346e3a7882a992b25ec3108c949a3321d45a24d179076208c30c4ca59d5a329268acd111bbd344e29e85530cc12ed65da81a29a2316cc6e047418e8215c241cca1910722842687c5691ee134363918c768e831ad433f46bd8e821af2685c7230ac9336e73c8e8d0b6a336a684ca21124904be097865a9a0f0a043f782549a0b3a5467d4d03897e2d32680cafd093e377a1f5cb4f04fa0faa47acdf704e9126647a853d093133fe0bb881499fb363c65047438bca1d0a67dceab19490906120875e99f3377c67c437d86fa2f9a3a1c7430bf933e674a8df304e23a0267bca5517de296267ac4a31b692f5e3028b2a8d6b128c2bb45f78bee2f5a2e1c6b50887170c2214cf39d063a52678cb331d023bf474a8ee719df3aac6528ed2932b26546524c4f904a313a646cca7000a144257ecdb51b7e2bf46e48c8c99d73b9c59a4ce9959a2b02673cdf304e133965ba8717156a3dc47c086b712ad0d0e5a9874f0685338e17b8b93134e0cd22a0c5410ae120a638b8ab5105216e2463c0cf118d2b7e7bc8a1d1ef51af636b8b508c2f1af43698c408b4f2b843b44403852e169a13bc2770806185a4bbc97710ca25ca56ccadf15b22d7a670c2f316e123760d186a38bfe237234fc69f0b6a1a8a549cb1f15da2a4a66fc51b19bb13ec3274cdb8d3a1a8a40bc8171515335e3a087430345335605e82f30bf211b2669c3f9065d334641189e6999f0f8c2348bae999b02440d24ccb82121832664c5970d22194a29ac5350345331e1408b4e8ec71d543b14535836a14d2662cb4b0b3a29b41ff48079352201a661c6051675330641d848a997f09ec12d8254997b14f43294cbb904a245a4e6c945139918063a9860099732d2c50d86c9187e058c0fe4cb78a12193a097c12f0cbd32d64c8897b07c118063008bb499670bcc2f48512996326444bd83e28d63206c3584caf825a079c30646b38bc617fc3594c0791ae301a4cace8d1d063a544ca45d5935617524d1c8d3134523d647688f4995b037447a4c7184320852200c5e3080120fe4118c708c57206c41f862a99572e6c5564ca9903624625ebc0ed01d214f43458bd711d9329e6ea8c791bad32765ef868a992b2e24640c9a112e531fe29e865e8fbf2d4c1c587de979b06ec0d949c18ca631b445fcbd5192a197a424c51b117d1bb664e81a28d9f210c4d485438c062be459d44f78d9e110a16ccb5309ee146c32742af98fe320437642ad98fe27046cd82ac835731fc4e08d9b179a0abc42481ab05b2150c78649b39b3627044d945b9990216e22b5cc7f1b3627045e6856a8d4731fc351422f9b3627045e6822e88df27046cd846e8ddf31fc377446598fe119215ccc7f1382366c5e682b88d3f27046cd869e8b4727046cd85a2882727046cd84128a8327046cd854094bf27046cd8a5e854727046cd82a283bf27040ef40f7938203da251cd9b09450aae6cd89c105551b6e6cd86da8017366c0058da71b791aa663f8d9b13822f3435443b999020ee2221cc810885329663f8ec09947366c6d24ca19b36368a64fcc7f1d85268e43689a2993b1b5c5044c9b9086) (ReplayFast.packedGroup 6 0x30f4533839706120e8c1cc8067010601f4301839900de1fdc61e8a670612187c3ee8cc9056a209c21886ff11a20c4c12e89ad135226ac1ad8a9b00a6013c345830d07fa079c335819313c227740c88adb124909763018a2d0aae0ea2041c6cf010614b43c2804f135a0ac2041c6cf0972299c184848d0f0a0c4c295808304b91a36346843109ca14b4027802f135a26a4158468d8972299c1848827091a2a9c28484f306220b6c44782f3100e2f7c49a831312bd00be16d82f3009e06d45a78309065a2dc430285f916561d7c0d98d17043608742a5800506e60694361802f03460f4c545889d08990b6e3648a1b13c10ac60418c5d04bb098412e82b105b5173e0da8591061a321c2ef4557928a23b43468489081622ac1ad43a983122a442a585090d9213cc0d9852902fd06260c481b30d922c5a165c60305e620ec57c893c82fb2c8c5c4897280fb01bc03e861f0fba332441388d313421dbc548878d0622223c3648a6713c101f6037807d08620c2421e80690b9e12e4533861f0fba3324413817d1992209c4d689a9059505f61d487f30ff205f45e889450bf2263c4c2832d088223ec548417d8ebe2a444f0878d0d920c440d98d17111e05f447f88fb0aad0ea630f87dd19921ff43af8a9113c21e3436186c90622223c17688ff11f616441d642cd8d9214f2165c08307ce0ea44c8825d0ee20b343af82cb13c20984364852b06e6345a03ec30900de187c3ee8cc9056a209c533820319360c4403e83e7135a1f0c50d8a1913ba223c29e86c30dc20bb23e1c82715211b862c8865280fb332441389910ee21d7c548406f897201bc1848da700f9023e20483e280fb01f40378309056a209c25c86cf04ee13740478a670dc20e2c1ca8399187a0c3424683130f0a14ac041825d059a0b2c130847107fa193c0f389048dc3299c63283f915f21dcc30187f7104e161c40789ad0812101431d8b3b1252085c3438a2d0f8622f4176836f020a0a7c64d84fb15222d7450a8a1713d61d7c00386e10d3631a2482c50913b91f0e301892915f22214405875f0d92326c4ed478595f21b3c3b986030fee2cec19c88450c622eec03bc60312522be4442807680fb26c45a7404180fa0102047c069087a369203bc75f1872202a037cd9b084e10c421e80690f360c2431c882707f21374296830d036e01dc0378d6d07d218144d688d308da33544a1808f0fee1dcc57c82170d0e24a419c880b0ebe068c36486d51522152c0828c3f15b62414538897303322492047c30907f20fa403b806f0c0a234c236893f1282250c66a8d6d135a06dc31c84b9169e023c6d487f30ff21e1436186c903662a646d6897315161f0c6d74da9945a24a43af82f3152206f43c682e1062236a26d7c1e9034536b63618b88953325e44828a988f0b1e1453a878515b627726d4c8bd1675366e31c89a11b52180c3fb8a2d11a60c2441384b919aa1b3c57c8b3b14ce21141ae8bbb07aa24a464d8d9a9b5326c45a74bed8bfe24c259bc86d166d2a662208a908483285450b8240945b014c0288680917b211442183628d7721145f6420d969e148c095820c8cdb2d3c2918a2c810701d4041852a84ef125413b41eb8ade07ac650426f8d86277210bc7f7042d07ee13781fa8b1b1b4c35d42b5856a19b42c68827084e2a643b7c62d0fba1dbc664875e8b1b0ad4336862d0fba1dbc66488bd061212e42c648bd94ce10d2336c2b50fba0c24413866d084e13ac30f8a99143633243af8bd113220f9c4d688d71179173e20585ce8cdb0c2425c866d07160e6461e8da9091919b615a83090c3e1f744138cc90cda0c2425c858c8cdb2b345338acb0cd936a65e982b50fba209c30f8cc917662b34553c81515960bca3d7c153034119b641388d705e620541d483e715da26b4447458d9766055c24642b5856a16343aa8aa68b1b26c45a742b587f20ad403484eb087a163215acb1f0612235c25c8da7159a2aac5a78a67104e27740f38acb160a1bfc26e80fd061a0ad22c6c79b101d1376027866c856b2d3c5668c6507f2235c2c3880f135a18ec3cd8001056a2bb409f8d45111e16a4001858d09fe133c26e8b2b0c0a24a434487af026a14fa6d3c427176612340ad8153057a36963cd830e9b372e643af84ae97d7377c13a4a0d94222fac5064d65969e2be46b24a5195f21fdc698892d0dda282450881051b351eee3de87bb14a1368e06386cb0d7d36862cc86910cb9116e22d8b4e9b3f2d4c3aa8aef18f5367675786ee9b371b5450c850e9b3331bc2d98d148b4734542d18d988b17162c73c4d998b6631ba5c2c0cf05122e126cbc8251135365617b8c749b2706e44fe4d058c0624da150c2a11559230674685b51a09207e2f487628a9f314c2a74305860a2302150c81f10290a561508294980324dc60089349b231f646494d8f964618e44bb4d8d92461d7a6c5c9a91a6134462db8d1104e1362677e82c69b0727f42394b3f8faa197a05cc0b9167d360653c8e989aff000c1794809928a20226becaed06220efa48fc5e9123d248e2f48945124535e640d8a8a8d7f1cfc40987648c131afc3044c9b8a122b3414f42a995da326a103c20705512c862f18918954f2c845668aa69aef26846984d758bd617ec30a4bc98fbe2f241df4d6f97920a7a6b6c2f7167d35ae07b856c9ad33abc65143bf8716)))) (q (q (ReplayFast.packedGroup 6 0x299c1fc83a3135a03141f146bf93622d3a335c59f0972299c1fc863b07c626b43c289b1169d167e1cc8c7486d30b4c1b5836886f324a44054377823e069211acdd51bae08fc653823506ee0de226ec72f182206ca242c7d70d9a17c21f5c6c91436152a1e4cc3b1a2d08ee13d8810846308ec11843ad8bd61afa1d1c7f700ed0c8e422852a851f234c56a89431895001e0038b1f16a509be361882e800f2c8c003425d9286097204fcaf91399019e42288431775001e58f8006805b0ffc0d64007800e109c04f843d04de0e6461e84e5061a1f7430f8cc914ce06d416d804f0612019c2428b1316360c8c329859f16b60f34016426f800e109c218809f0612019c13787dd0c3e33242138431149612145898a41146e2c6c5a283a30d1e138c14743a38ca627042c886550bc60ac40a581a28647013c18484b90d1e138c032854b17fe1b240178d17135a26a418fc37306c10b6e57c83a31036210416d889285bf1d7c147c0650a961e343648311035909be0cd87dd0c3e33245898a41146e2c6c0a5826f11f60ac2130c19b0d861f7430f8cc904de152c47d8bd10ebd06b61798cc10365066e3ee861f19920bb42c886530d1e1d7c0cd8a9111fa23e41d6419b91fe23ec1d6409f800e10f421d879b013d06265708bca813f0c2426e830e80df266c2204007861212e4003849102ae1232003c06f000e292c5898a4116360c2453387dd0c3e332437f819b0fbe0c8c1ca8c3d072e06b425c8309187a12342478495072e0e543ef88e114ce1f7430f8cc90dfe06d40278189051e32e45a282f307d626b44d48c5f089a21141b5837106e60c7c245826109fe345c025831105be2cac0dd809f012d06b61868761037206b40f3866b0bbe05bc2c882f3168a068c2ff85e30a26194450c8c9d02ea1d8a191c7df0406326c1918311173632e40d983c9111d066e53387dd0c3e332437f8b4f0fee1f7c3878c3d03120c340d6873d1336066a39ec30909721e12387c61f0fba2d3c3ef8cc919362a9c5cd881b04ee16441d1469b90362c121f5c32d16e217e40d1875f02950a3e3ee861f1992019c4f88523051e04ac5538b9b07d6209413b859f19c50f262af89ad07cd062625c8309187a123430086030fee299c30f87dd0dfe06d40278189135a26a462f844d108a0c7c58581a303720c34069802c831306d40c486c90d860bcc0d1893710360c4465b8aa68313177c2a5859f0312012c47642778c3e1f741ff8be480df26c40378c3d09ba12e41cb8309085228dc1fc800704ee26b406283e284ef1e145a741ad8a96079c1fe860d025a30fa0cdcb4f15f21d7c38789cc80df01bc282829e80df0c245338587135a001c1018311110a0fe41f0863b09ba1bfc0338a4b00de326c5a2806503d206b41848c650972001c5338587135a080c03787850dfe0fe41f0863b1496326c188888500ca07a45a288e10812101413b80670f621edc49486050bfe066c0d188ab08fa04b42cd41ad905e079c36180fd034617fc0d6406f89720c245338587135a001c3c28b4e800f001c1cc806e80cb1d7c4f1883f0791001e53383990dfe0a7c28489b707320c2403283f90b0e10145a7829f0406148c28085090a42238418888d911aa019c0cd80070c0a24bc455859b025a2904504400786120fe41f0863b0b0e10144d684dd18ca12e453386ff00ce06b40dc815301fa04940d1848d03ce292c5898b1b091e14dc4f181e90e7a001c3af8c2108821a6c34449b78fba187c15a826e929b26dc0d1426f907e09bc3648a1b13c509be30f8be5036616445e882ed11f209ba455c9a70a6e0cda0ecca4b03d1066e18483f907c218ec26e829f0406142418886ff00ce20940ec8a9103ce1b0c07e81a3035a17e43af8a4b03d1019618480650816033c63040658732080c18888d911aa299c37f806700ca1f7430f8c9b0336208c47e88f90cbe1dc429e86c9024d066e30f87dd0c062a444ee8acb0d86068c2c8865313aa2f943498695032206045148b3b03362c4c5af41ad8b0e0c3c4d68d270f35049e58b89e280cb180c3fb820306220c2425c827707f213742c383e1135a102431d80bf1676085c516884505ae22ac1b1815b03420dbc2468a41053e0c7c19084fb19c634c4093894d00ca06b25f2c7dd19792f2e53b8bca808313fc02081a48d071a245f2868297531f745d44c3194ee1b0c1c64c1f899e07cc2f78c1e8e3b0b1c55a8f710e3a3e044ab855b1efe32547b68f0918612cde0ab848c80cf2cdc033871096d7070c0d24b3780ce2c7c5a94093851a024a55cc72f18222e620c7c48b141628240c78578953301241b04a7194ce27722cdc27d18e1097649f82f30b36097237bce81183a3a6c65186e71dd61bbc37b8ce48e232d4c46b8ab88a9b2dac5a9428f8a4e0a3c2a641038206046438842238446269a4edc74b180d24162bc848a91bb07445af47af85da23720adc15b0f5d201e0968226847708ec11b81a48f8714b4246468d886233722abcb4f051a083223fc1eb1ab911de28c812108fe11da1d4c77303450e8e3b9860103450ad62cb8653026a2752158c78709c617a4593425d899614fa041cb23166d01f628d853680cf0ad4033806f084e12e41848c3d17661232037c505084e0a7a033c07d07460e64033806f0c3e1f7466482b5104e12e41848397187a299c34684b900fa) (q (ReplayFast.packedGroup 6 0xc0c5338c9b0d8616fc6238bd7150224ec15e87111a662f7448485791872279a49dc96512d2152c1ba89e913d624ea61cc7e50f0d3076211836697ff299c0324bdd85ae2f66576893a97af1fb42ed43138bc612e44b6896507b625a41eb83031696055c06980d1166e10a44368a3b171206e436189fd06ea0c4c49d871115da0c442764313908a0b5c189836697971fbc3ee8252839b25244cd81cc97772d2c536859d08292ede3f789ba973b03b45b547378e6e14fa5cac40907cd2dc636489be96d714f40d985f90d112cce5a587dd16b6177a595c5a903652c3e5a587e714d12c2e1848c9695fb01fc0f94acb834a07240fe4aa780a60ec254dc8d31b1d2a2e5f381f6950f0dac19a830317a6294a1bbc4a9035e01241bb402b835e00ac11345fb95f217ec59d4a73825a089a52fca6716950ede25f8051076e2f72520cc5b169d01f6290807c93eb1b3456789e291472114451835c85d72d345a784bf0256089c0248a2d09fe181417542b385aa0aca4e0cb1d136f2a0c43680308a5726b42958b7906c90a765a985050e460a744d8c15102121c9a4c4c2630a0e2e7249bc50700c105be5a585970c0e177c3f684ca82d705bc0b581fc864724dc191893492af0c4457884ec9033206454545fd8eb217f249ec0c507e91ab615c86ab0b550b4635682d091fb20c467348dd9dfe2cca261c60500bd0e164d08338806f00dc27f4149825e05221bfc035098508ce10d821d04660dfc1c281a491832d3c3fb8988876f2edc1af404780fe011c1db48ab83420d2c454ca3116dd217e6d98a231b9e217a44cc1dd1909070e0e18b4c9127188c1ef43e5935a26841f24887858a0eda418c29b0db235ec67e8db505562bf4138481194ce294a405cb530a0a108414f48079316248a3dbc9f51ed11ec63af82410b5a1a123c4c4131a211e166e08a5e8eef26a42fc893c8eeb262c26642798bea09e23b1c9a11a091d866c28d87169a22645b5473d89ce084238ecb530eaa29ca387cb53163a23a42a346f793fa3092359c843193119fe1c58bd88afb15f446e44a392f22c3a138c29b0db235ec67e856d094634046d5841304e2323c2db4671935a102c3fe465982ca20c2003c309000d00be4c5859d0cb1001e017800716a62bb446b8acd0b81173e76f85ab0ded17261768d248b8f234c64045a1910e0c9a017c02f084e12e40ab84910919167e20485210b8d01e61b0807906b9147642288a906b914561438806889b20bc03243c993420de2017c02f000e1c421e2c82318d5075628a81d4874714f45934321880a0d9a18cc51d0425098653383ea83d71194378418f8eaa301a03bca751aa900be2cf818f0c3e01dc3ee8cc9135207ac21e8a6704c200ba0f5c59f031e26a43ee861f199207ac533826085b7178c593418f831e234c2cf861f00ee1f7466489a103d610f4533802e83d7299c0f5418f94ce167c03b861f031e10ec21e82db0fba33241f5802f135a27f41f1857b0abe0c3468b804f06e61132017c3eb05e6223c19683110bf206cc16f8823187a00bc18642db94ce09820c7c59f0fba001c5338d550c3e1bfc15a818f0fe61fe413087c1180e1acc1f581eb0fbe0bcc4cd86710882194c2a585910d86068c40d8841154e0b6c24541eb87d60bcc447832d06222bb42fc873c831f167c3ee861f09721bfc15a8a6700ee2cdc24a848f0e1e0fac13082f3031e07ac029850f01da208c635843505b606b20f5cb4f0502113462f8373108a07ac24581bb0622066a16dc509062213ca0cdc4fd05c1063e1798b4f135a1014204888f065a2f9c1888bd680ef1b3c03b859f086210ec21e819b1342063a0f5c2b50ebe345c5338c3883371dcc30f87dd1992066c0f58845031e26b462e804f061a31320f5caf9013e2e540d6418f8ee612e40cd8a670f0901de30f80770fee1d8203bc7f7000e167c3ee861f09721bfc5338d55056a1f4c59b870f0c0601dc6df87770eea07ac4d689ab05b6014c5d18915031e0dcc1e4418f92be063c4f88064831f09840c742db85022cdc226831907ce0f8c54385c913f907ae13083a280ef167c66c861f000e12e437f87dd166e1c3c6768d5d138626cc14d86d9017607ac6dc87d30e7e36ac6d98dcf0b421d543ef8ec91f6e3c2400586dd056a299c74685ab1dbe16d47ab8077135a19fc2bb8275054e1bac23286f1167a0f147ab8f091dbe16ac003859f0fba187c25c86ff0fa61d543ef8ec91d1a16d466c829b0db202ec6ae81eb1b721cfc6d58db31b9e168400586dd166e1c3c67689c3136619fc13a82a70dd611943788b3d0aee01dc4d68fb70ea21d4c15a8a6706e20c641908adf191a0f9c73c85b7073228e47408c1d1182328c6968ed31e023b9c77e871d1ed2173c16d43c586c2257c29580530092245456f8c8d0b6e29e474c8eaf19463bac7808b75156a1c641e287dd0fa61d443a98c530f122c941768b0a878b39e474088c11da63b9c77e8b331eba3dcc7c089570ab63dfc7b683c50e791d8646986010fba001c37f87d30ea2325239ec64f0a1201921e2c4711ed101de30f84b9166e1c3c10b80530b3e187c25c8b3714ce0f1418c8d2104c201da1e2c3c5108a150a387c40b0a760c6454d46bf969e146c10f821084630dac1b882308cd70a440f7459f8b3e12e453389a111a61e144d88b4e8b3f1afc335859f18ca) (ReplayFast.packedGroup 6 0x17bc2de8b4b0bba092c5a68c690dc62d3c10e86ff0fba14140f881e70bbe31b41a7810900c2092400383f3098e0b841bb85dd0a0a2d2c250849d17661b8c5a78219043e034c2c1852119c50dde19982c315960dda634c5ed048e17bc28281f1021234dc30845dd96a62b345a988d7163e1772631c97b13420e4c4b9441994f6106262fc9ad0c062eb262dcd7319b2270c644416982d205b43b2426b84d609625f1c2c106692de64d482168b3f2bec5768bc6805f1ed43f385ed17c600ba25ac285096a167a30ac81305e635d40d941b18bd61852060c865189900ce57d864e802303040198010835f2d340d78b790361313637f8b2314a50e163018af90709312e61e887514b130f61498c469877180c4d087f70c721a1a5e6c72f179a1d82047c2f7011d0d0e43a8877068530e637f81dd184a2d32616c3e3182b26b42a14bf3950614bc52a483d834620f46314bdd950620e241bc83716750d9e1b3812103492f5e5a586cd14ce06141498126926f020449b44ef959e13ba5e4c2ff166d12de25684b716b92ede21e830c9757209451741858d9a299c0c2420f8c0a180c107499f933e06925c6ca3108e52e1e54182a896e3001c5a54b3f96e206ca57ec24d184a0a1c5c68b4e95ef2bb42ee8bf30ba521ae5788abe8d6321ac3584adb96a635bc2784abf91ae33a255dc24703e92a4e4c5859d14ee365a544cb4b0dfa177a4d7c0071695002654489af001129d6636866294a32d4c1d08546874725ec2f183a29487145c57e46118c222d4a517c0bd01d20bcc46b891a8c83127c3208b4e93d7187c2f4898b0d1e16743ee8664903f03b405e80e9103d14a64238528919705e4528478986e6232a133cc6d04cd11362268b4a84bb09745a5437786ee2d32138c78904e109de13b8b4a8543262c15042b5856a2d2a454c8d3192920c63aa8baa85470a8c4184011802222a247ec2a311f925de3088b5292ab34cc5a9493b81e2368a471c8d312ed228e3ee8bb68b37166c5a7468d8d1a2d4a081c00f02050efe1df8b5291432f245a9437d86fa2d4a312c0ed0c49205e46a88168baf235c549445d96a6117427644ef96a6175c60a84ee88d711ac5a948578606228a159c2f5056514764d6851c80ef1fb403b473191c6215a351c7fb15ed199e55f8b52860b10dc182460191b2180231ec8d90d4517f600786668bbb2e1c5a9401f803e006c3b0458d804a00843b0452997c214a22b2c693167d14a652a8a67169509e62ee8278872704ec5a543138a122a9414f41d584ca0752163c2c71dfa16aa188c9e3195e283a169ca75158e2f5a166c7dd025d04ee09d89690626053c4b283db059a0b4c4fe81b90e6217f45c442cd818a2584189814f0c7a2c9c348868f07b6299c64d80648277053c1ed82cd0a520b345a7896912c225b4189814f027625941ed83030c7a0c4457685c10a0a031445d8b270d222d344d889fd057a0b5c5ee8a09126228440b383928a532d4c282829e8623053c1ed8c9a859b25a44b089650626053c1668a670c7a0f6c0628b270d1e1a4464d89bf0ebe2bb43648a91128e06ca166ca6707b618f45a9829f0a12031459384ed0d1e1a44188875f1522278c4a382cc827728bc0a7831307b6258431e813b0a5204ec0a783db16a6141414f4529853e14240628b270d1e1a4403242d38aca2114118caf9114104ee521831312d204ec2fe882d17121b5c23e413b945e0c4c4b6896112d218f40628b2713d62584189863d046203145938b4f145e053c4b6896507b625a41818aa517ae04ec3498a8114f62d344d889fd057a2f742bc413b84622a940628961062618f459386910d1e28bc4b28969137e0b4c361813b17110b4e348868f0ebe26fc54886c912aa14f2118c313018a258431e8b270d221a3c521896512d21f345768b890b1a2e620a7c93b10da21d4189896d12d20f5c18180d301a22b6c0a784330e4a299c44c8c4707e60a4c2fe8b4d169e0a0425f812b005615342948230829f2b6c0628961062618f459386910d1e0344069893b12da25944b483d115da0b4c51d8a4f0a5a174c55d814f171204ec0bf8cb90a790b4e43a830314ce2c9c62383f3052607742fe8b4d169e0a0412a87ef0cb630e46164231969e0a0425f81ef02560954109826509fe08c416983649873111c61ac44516b530b6348868f08692b6e0628961062618f459380d101a624ec4b68969145e2b6c39189ea95b728bc0628961062618f459386930d221a54347893b12da25944b4875f150229ec4f48bd7137e2a4420c86c30d922b045c4853d027625524f5c6930d2a2a0453d89e917ae106442d49e9958e30b249dc31312c218f45a980c501a6034459387230a5a1a3c34a86910d26299c49d8a8114f61c34032493b964e1a44347875f188e1c2c2a5470d95aa2b6c5af470b8e161c3432d4909898e295a3c0c35d044e01b402c89fc8edf131c1b0460f85c20d921bacc6d0bbd0c4e18989fd0372178c5c44367835e00ac61a436586ca2de41b3431390da03145a680d101a60f6c31e831307ae25a44b680d301a22d3406285e300da00044b28961060618f41498b890d860dd4391871086eb299c2f4854b06ea1d7c3b78cc90fde1fb43f287810a5a311c2638a8106ce0dcc30747818f0215345a789e91376295a189c3130bc62e2400082930bd225b44b2896112d2))) (q (q (ReplayFast.packedGroup 6 0xa944148b751e1225ec4698b4b059a299c16f445b8fba299c03b8b7e85df033c0688b4d0496092431d87f70c060ec46988a2d0f12131c02c80270f0101567ab83d700a9013606280cf19da316c0a58dab00c215dc6e0804d04c22d2a0a7c0d101a61c9402382451d1a052c00d85ab1d9236ac0628cd905361b6405d8db708fe217c2968f890db61b740308f570c76091c0a780d101a61c941228061168e06ec02682611695053e5a78dc109fe2bac76f806903ea09d473c84e1054e16d451c8fb70dd23a642328eaf0de2328c7758f01054a20a45ba8f0913422c8c4bd88d312e6053c5a5423d9eae268402acf091dbe34a2026c63b019e180c3fb879301a203141258249036614f42878929021626ac3298d4f187e131c3c4868b00b2009a023c14b13a63b246d580c519b20a6c36c80bb1b6e033c676847f10be36cc03080d101a61c9426a852d1f123da436d86dd1eae18ec12380471cf21b94177821d047a0154021804d169e36fc57187f70c021b5c6e4845b18b6377c3e587550aee09d44548fb70b6e28e478485ce85df04b40dd80cf02960184124863b048e0bbc096801b049217bc01d8a4117a61b5430080cf0c061fdc123863b00c2052c0dd853301a2034c39286d5019e1fdc29680610c76079c02b854b13fa28644f689f70002143c67b81050dd914ce580850909be20fc0d9853d0a1e042c4948c3b0a660dfa177c1f503f2142426c81e700ae0bbc10989fd0fee180436a86d7000219540d9480197ba324232ac50f0b52068a1bfc9ad05ee0f9a023c1bb14ca262c412837f043a08f402a8043009a2d3c57187f70c021b5c023845a86ff01a42f788010ebe278462781e70a122c02034c1f503f2142469f404798a61f2c3e48a52806b052c1238507071600d4580805713fa01a41f88046806b034406987251afa092c1248035000a2d1c4ca81a4806b0bdc01a80c50c760dfc5dd86550fba2d2a1bfc37f07e20b0417089f2932b04b446746558a7a031431d8bd50ca619542cc81b30ee116e624f8dab0db60a6c36c80bb1b6e1b7423f885f1a0209d415380e70aee16dc53c87a90dde16e42a0899493e70cd45e98c6d08290dfe29e83f105c20b0419a8b4b18da1f74329403581a2034c3928d7d0a5a033c5a6824b049218ec0d2800313e627f4013806d006a04b41228049064e24bc3098a0e806b18ec124824b169a033c06880d30e4a14b46be89f313fa01b40138003120624bc30981c91422356c42181b3035e1ff401a852a864f131c193837f06c5184e067863b0c261d7a497c7c50f8e24ba4f9c0030372016448181c90ebe184c3e287c7125f2f4c52b46138ffa26b44d08d1c8393240c0018a11108206bc0e48b4b0fba299c37f89d514ae32e42c887cb0f8e184c0d14903898e00aa467c83b14322844263802a898b13140f7437583ce0fc45d98b4b066a299c1ba47cf968e04b40d747ad86d62f8a3d5ca1f0b7d039e74680e70dd51ea674680e71aa11e4e34a899b0d0d184e41d81b30a7a184c13c478980a6131c11346bd93ca2fa44f0414b82961d2c5a986bd087a10ec4fe46bd80c22d2c0a587c90f96322c31a80f9181e05dc5828ae08b4f21945328a5285bb1c0c35e414b81a603440a5852d16a62b3c5768c7a829703440698061029610bc39282dd0b4d184e497892d0d0d0aa64d487b10551169e06780610d0a03143ec863b0c7a1734329898f130a2f4c2d384410fe6306c3d4881b03fd169e570863d0a962794362881b0f5e07fc07c8a5285bb1a1434786910d261a543af8ae10b4e1eb45318a5d143e15e457381d10f261eac29e8d1705de2f745a387890c260b74467468595e61fe454085d4829701845898b1b17a6052c27187ac82972f4c3428a3d01a2034c58f8b530e4a2c6c58987c70f9e033c06287d900c218ec31e85cd0ca6261407c87a902ee23e448181a316a2052c4f989f709151eb6570883f1852152a3d4cae1107e17b44f288050882143c085875f0f5216f2342cb1b16261f1c17b806119ee131c53d8a8314e603440698b1f16a61c9458d8b130f8e033c03082490c7618145ef86030bfe1a143e780c50fb2092c124863b00a619a411384ef00b227f400081a301e6194a342c68509c6249456b8ae713c61b2c2878b47129e04b43d64a738d161a3c34884e3124a2b5c4f186cb036620fa3d6c1d10f5a0852345c0cf0496092431d86870d1626b4029878089df29cc5a8442f89de2d4a216c4c7174101860308ba916a610b421789fc8683086c1a04bb386d60dc405a4ba981a201840698b1f0e461c42565c10f17ed183e17b860e80e31bfc5d4402780e2009c0d049b594f62842030c2f700c1230653b86cd1369030653680c0917f1244022448d892212e4246437796960d3c37181e706ed1f3653a88be8df30afc4fe464d8bc21be22eec59d0bbd16f634789451a55160e0858652857b2bec578864e853b03b406e80f115f206b20b5cb4f0f3e1932030cb4b14ce091c31d824b018a17745a587dd199214140698583018a177431d8b4d01a2034c0308b4b0dfe1f7466489b1053a27f418688d700020af457682b305ae122c17983ff02d6164450583b30da61f340d14583969e1b8c3fb86030c22193c1cc830d15f6332c084812d118218fc0fb87a30f3e06b21f9c63b1646234c63143778e4e2d3a030c5ed048e) (ReplayFast.packedGroup 6 0xabe2ee8b4a85531fdc30183c884eb14f461d423d80aa033c6ab4239963e2aaa0e4c1c90dc62d2a10ac9a10461072600c87de81cf1e940ff8d908113018431d80550f821ee404480c5019e1d4407382ed02c2059441180190eaa236c5a989571936180c3e58bd31aaa27940c0ca271452060449289ab1675039e31d80550f82033c06287b9039218ec00c80550f821d4c3a880cf018a039c39f875516a6091c000881b13fa08544d6814b00da143c17981b300a620540dd85e90b7a1424189876b0f460f644e6814f03ed08563018bad125214f4179883312710726489829d02c106560f385de831f1944325851282cb194c079880282c314f428780f30ca5053e422810109a5052e41989411736142415e848a81cf180c5bc8499135216bc5e0894105da24e2044c75500321f7a043cb4f0fee180c0b240858daa01d650d8a0a80c712fc113405f91d62fb202dc7f70f15016658f87c90e061c14253405796a6148c22e405580c209845a54047856e0b3a021c6d30c1100ee1d38d40806b1d7c61f400995da26a442180090ffa1ec41548a0b14fe04b449287891005009e3fb8d30803300645a98b1f0e21007617084bf1532267a00ccb4b0fba00d4123824b00c2052c5a6801917a603440698725019e0314124863b004e0074309875f0ff21fcc3b88985010d00d6123824b00c2052c5a6801917a603440698725019e0314124863b004e00d45a5801d0ebe017c3b88239130a010c123863b049601840a58b4d018a03440698725003209240678027169606f400e8a1917ca164402f82390042015c02d89fd008e000401d404383ee136427e87f711da1e644d58086807718041d4401d97a6009400e81bd0a96079c01d854b0d8606f428484d9107e279427e8be510361804601403b83ee31e427f8063009a2d3c0d98af90f9d00d63ee8b4a804f06f406e80270f8a1ecc15a40278a1e042c5f28b4a8033031406880d30e4a14b47c4863b006a3b2400c8027169e370401d80430f8a1ecc15a40438c760314067800500da1a44063814b1b56336414d86d9017636dc4e18ced08fe217c5758275004616ac03084d51ed23d5c2878c91021604446b98c5b17ca194c6c38d5f0f7a301c7db85b900b22a6c784403b829603140138b4f00320014011803500c200ec09680470442017c02681b302c2152c5e9403b829636ac36d80c519b20a6c36c80bb1b6e1b74067847f10be009c5a78dc115d609d41538019000a008c01a85ab1d92034c068852d1f121c945a680610c7600ec0d9853d05e617a40218245192201544d487f90ff9015657387c50f661f1c3f987711a8e158a021c0e71696010c23287dd13d62f447db8a751cf2264417082f714723b7c19a87a90de201d465180550c1d01b634880c70f821ee42c1850e80b3008c0a58dab0db6031466c829b0db202ec6db86dd08fe217c15380e708ca00142d58b4d00c23d5c31d8e7914721ea465186f300aa183c03689fd1dbe06e47758f01054a20a45ba8f09164622a41d18b4a809b17a42de4047819e034412482150426025c26c809900d22aea021cb1f15da235c5668abf175628bc5d787c90f72209c53a8a86807701841308b4a804f00640028023018a033c06980d10e4a2d34030863b029e009c31d80c5019e00643fb8005018e143c0858be51695009e0d982611695006601a80cf01a2034c39280c5169a018412582490c7600ec0d28019029e2be40ca8003036609845a54019806a00ec0d2800301a2034c39280cf0a5a03145a6814b00c2092c124863b048e063c0268059048e18ec124824b00c2052c5a680c501a603440678035007606940c7804d00061c9429684d903ee2aec02b808513fa009c044806d0032025c10a812d008624bc50780470ebd0166109812d00b227f4013806d008624bc50780470ebd053e30187f70f262be447685e90b7a24543d085f7135a26ac3cc8053143e021c30782e105ee21140a74195932a2d1a0a7c361098e2842043cd4f08821dc40ca8d54809b2d3c00187250a5a088402f814f010e080446789030392356c0264087810e1e320a7c00317a620fc0a7404d809a06ca0c7cb4f006a00ec0d2800301a2034c39280cf0a5a03140a580610492091c57d818f0442021c3c6823d0f1a0f145a5423d97a6053a0c7cafb034a000c06780d1169a092c124863b042604b402c89fd004e01b40218c3f0ebe24bc023414f969609840268064810f0c3426f80571866025c0f8809900d3021c042405f9432286c3af804d8a7a17e440f40479432286c64887fd05c214aa021ca8300920c9a01dc5ab1d92052c6d580c519b20a6c36c80bb1b6e033c676847f10be018406880d30e4a13542968f891ed21b6c36e8f570492091c00d81bb13a6010c57d8af315da2be47db8b4f1b82017c27f8aeb1dbe00ec03481f904ea39e40f382a71472011c5918f09055e16dc62d8576808f18ec22d8b4a808709240a7803b0086011c7db8b1f031e1cf2023c5ab1d92052c6d586db018a336414d86d9017636dc36e80cf19da11fc42f806101a2034c39281bb008e316c6808275054e274c1228b47009a16dc53c8e8d1d321b9c232899919461bcc2968f89047a03440698725008e0914062863b00c206ec0a78043007617bc2d58ec90a5a3e247ab824919461bcc02a82ef04223b7c2728eeb1e02)) (q (ReplayFast.packedGroup 6 0x136e2d7853880d32d3c6e0849f00d113660a8878289a72d3c6df85b300d113163c8804c894f21046164499963e1c72249c52117cd0cae1958e7888ff03440698d0b13f9119e541897c88bb15c466d441388261172230c795003910461488411098911766cc878488b703a405e8bfa8887185c0d1443f94c216fa168c2d1088507be29381ee884718c46ac440195c232ea1f9c8d50925046648b898d13220f9a080c101023210f4306403d807a177a1e4cae103d90ece176880685cf23cc5a942438026003417382428757141c21884f4875333ec6528b090d3902e61fc80b886ff10441bbc4bb03dd0dd6637801f182232320b8cb4d00a212fc0b843678eb210021aeca15039d0c9e17c815709190c5e53b83ea81572d2c05780ab14ee165454443138816033c1c583e884171f543d5820a86171e7c1108b4e85df0c2429d42eb9696299c0fe42df8732235c14f42db8ce2157c1f142c188c20b02167ce8d0b6a1baa160c46706b90af638a870714a50aee42f88f4856f218c40c4275969e0884109424b94623092124c44f08aa334a123c9450eed09064c8880e847b006c01180b484171f543f08b5e83f3262c41287711b4220140d941d78dfe2d2a0e4c6e70dd22c2474c4195853615b20c0c7d90bda2b8449d4171969a04ac54241659042286435e416191a62c1a0a7c97b0c4e0b6a0a5cb53071613c2094c4211175025e57688d7158101c629e843e80db0be445f40699b9a378a031c773169501860ff8c53190501666088bcc80ab36ac24f8540804f02f4013403f8bda1992015cc8b167201c2013c0c71959009653383aa80332b346274009804e2d3c00c824b04922d34004802516a60c5c291866d0c9e075c094839513f9009602c8b1f05ee00245a684bf004e2d3c0958019049609240158055007e26b425f80250046267a01fc03f15da153420640558492092c0138b4f169a00240958063097e00ac58f80cf00aa18ec03087c115da2afa030c053145a143c3028005148100fe5a7812b005619b4106803f06cd01660678009004e015412582490c7626a402c87c1192200141754059963e01640138b4f00120064206405995da2b34560404983fe2c8c53386cd1916311c57f89e3171227b46078b50801301a400c87df11ae01a400c809700121f7c5768abe801300640a580690012141c0138b4f029e1f7c576809700da033c0628b4d00aa0184125863b048e1f043e487b9154a200402489fd05ee2bb434280011772058415d865305ae14f43498695091628644a78183030100260a780690032052c3ef8aed019e025c342806d018a01845a68027169e092c124863b048e170402c85470a122b0c56387c10f72002417b804913fa00041d981610576194c16b868f048226d449241618b222d2a024c2f70e4e079c0808b4b06ee299c1ba81951766209c1608c6d156e278405a84230ebe01243388360829f01a400c814b0fbe2bb404b80cf01a62d340138b4f0496092431d824707160b9c1c783d907a60f3433f85c100b21c9c54b87c10a122b0c563810116960ddc0048a67032a2ecc6368335156e0b042118a990169052e04b89db00321f7c034409995ee2d4a04bc06900322c7c3ef406d819e18ec00c8069018a037403689ef1a860e2c3f5406980d218ec06280970fba2d2a04bccc9169501a6067805505e601845a68027169e006412582490c76091c06980d1018a0fcc03480ed012e142464d8acd11b600cc0d64097904628645488b4a80d306cc2fc804d044201a40b887c10f661fe44f787710abe26144c78441012e0c3439381e70a96299c5a540979936053c47c837f065901a62f485f90376324428780530ce20bdc0348c9b11b6052a034c16511b6246c40d8069163e301c6a287b902c101a65a78b53061a06e40928a971692084c0b0809709b61ebc04c806903e905961f3899117a22d2a0a7ca911695052e17b850915c22b3401981f716a624d40a7830c81132ca45a740278392022402a801900c2092c31d824701a6034406280cf0c021fdc301802702962be414e853d175a26ac0fc89ef15f2180c3fb860119360c340dc8b4b152e33240b282f3151a068a0fcc20b047a0a7429e8c5f04ea27bc3fb81b91aca1b5c6b0830b061a08841f389910b9a32ac08586610bde07e4620423d8f26068c420881b126a0bcc4a1810b0ca61f546a7818083f3079c0fc420b8c0614f45d689ab0fee1e4c07f85a902c204140d987bd0faa1f8440f87a116be29ec52e8a5a8303287c4f2414b8fee180c3c98601042e200c2878ba313562e6c4a0814b0a12326c5668ad5031e0af45a9864f04160c3430681ff143e2a5c0ca40278112033c00c88db11ae13b45a989570416018464d87f7018a015412582490c76009c46d801911ae2d4c4ab80cf0fee022402a824b049218ec2068aa1025a0b3c31d82490496033c606801911b6235c5a98957047a02242068aa105be24b44d5812d05de0adc51487f70c061e4c4018ba30302287c16642ef80c2208c64d80d10496277c30c860d06e627f418582d50a562d3216fc12d056e085a167c50f00a6018a013c2cf00a62acc46a87f70c021e2401388cb125a19bc3dd81650dd90b3e28783c51695082e096820b1541018e0318b4c859b2c4c3f08d54856f340c610423d91b6006446b8b5312ae180c11e89a9106d) (ReplayFast.packedGroup 6 0x359c40d80f30885042e17b87d902f217b433186fd0b0e1ff457082f70bda1f6463a8009034e32d454a865f01e6042c2cf8bfe8b0f26b433783e70b0e316232fc2f70bda1f6463a8009034e203c2bd8cb50abe26b432f8a950cd203cc59d883b1082110c0d946fd85ee198c64b44ed902613b2376c61f02f21f643768b530e962c7c3e980ff0a751bb6331867b85ee19ae004846e8a8f21042a346638cc6099e37f8b4a8217042c13346638fb2198c0798a688cc72c8c0bc862d0fb21f4c3a38749181e2e245a2461982c606ca06dc0db13c517763a387031b2115866e483a282f31f040bc453b8e06294227fc38b0a0622ea276c5610365116667d861288ab25fc432853a82f305e422c418b9082062c5d3417982f22d4c58f842e85fb0bf439d4297830217b43ec8b4b0dfe2e5c22a41798f8e05e2134cae10bda1b34178866c82f313b40bc8581169505e63e385dd15c217b427f84ed0fb22d2c37f8a670d9a2e5c5aa81fd04d205a414b82f310fa294c3a1817919fd177627f82f7001211ba2c2c51f081e19aa27fcb2309fd0fbe6c083ee83e33a040f844ff8c5a234c4bd803f0cf6193423684ff1151046e541811a8aeb185c447454985ee0c3a29fc111021614fa27fc61705e513b60038b4a89a733d469144a596961bf44a644a1828a34e20d3c10d034d124e35887ae88b32d2c366834e821f043c5a9445595c21b3453387650f221bba228c72f0ae107c630481f088071dec3bc8a08807f0434085803e84cf09a42018266834f042c33140af801237aa056c0ad015e069a225c38b07e235b220ecb4f1b82127c3a043ef8b6a35a21d1c49f186d0da628f851916b9024e0498b4e86bf0f6c78443458e06294a198c4d31b56217a197c50915b50c2674085dc807f1f6401f43078a060a7a16fc42707450b0e0ab88d0853726a4118418b831624d213ec99107e22462124ce830ae908ce14387f70499087e58c8a8115e9086e25f805108160da20fdcb4f199a29020f8cd690c322c2474a41d786c62ef41af41c391ca2c820a1c61f17a104fe18484b9166d04c60ed8512823714bc018410f963e1522070c29b194235cc0ca40df819e0a2412640db8a122b3c278407b98721572020cafb0a46284201bc0df07f201ec17b8041065e111c22c8249006e133c07082df07f20bdc19782c504921164267882701b503865a98b1f13b5037e37f8b4a81b72b845a58a670d9a1f5c4f3882f14361d7c17985eb0d09035e28d8521134d0106020850516a62c7c388404198da2d2c37f863514be0fe403d82f7006e035c1b8836b01b6079c08785df0fde010206dcc6d16961bfc31a83f900f60bdc01b84ce81af1614198845508b231b45a584cf0dfe18d201bc21b043a0b842c28331058600da03dc3f9088a113c22984510942127408d84cf043e0864098813f09e61484249823305ee2744671840501ae13fc0f880db01c201ea06bc4a10466086410f849d07f20bdc4e88ce3080a035c27f80df00f7107403d814316460fba0a1c1d7094a307209fc4910dd904c65a98b1f0e21046e09f8ae1023612440eb8b4b14ce0fe436687d7007a0bdc3be84a1093a1114227874b09e61484228851b19c618d42428afb053e00241cc8a6705ee04c436683f902861d243a380f91712303c1f1881b135a279c50d888e828729545a28c4d098e303c1f18b4d036a0d1413e81c5061a04940d4413f96a613b446b411b83ae18d45a58a67090a04c43eb849d09421144229844b089e111408d8b1f159e235c09f411b96961b3401e83f909e631dc14f82d90a420e541cc8ae1023605a42f78ce3043207ea08dc2f30dde06ec2f582f10eca0c1c0a1832d135a257417b877d199e0b843cd81c3023604f2377c1b30ebe3342376c26300121bb400488d7163e0bdc5a58c8b15da2d340a88155180e142c3ad875d17120c3a376c6ed163e1d5443546ed969e1e0c5a646e9904231aa373cd23186e173c24f86328db32d34028828900b91b4e6ae80f68d7b35742bb469d898e12e452b43838bf20e0a34bca7710a91a2e56688d7151d1a16570891a834f28cc3ee81a68cff1f1c3e585888ccb268451646078d9205b43034485890a2d2a32ac0ed1a2d19462df8a228c9f148c1d5464b93522cea319cdbf0d69182e50d872b0f2d130649f857909821cac30540f781ee32846b98d6a85771b6c15d44e5801616fc36e8a2309c918667588ca28c273ac4686460f9d621bba0e4ca790391182653c8e9a8bef28e40e445dd94723a6a2e7cde119cd02ee05d8db68b7f02ec6dc400b8176002a2b9c9b30ae515de4d985768adf26cc6da429b853615ba295c29b0db103de07b856e80770e9401d448d94ee14aa073c73f01cd0e8e17c848c864721a441e42a38c660e8a138c2a304e1054e60083228203054c08040b985ee02e22deca83188d08f6010823c86830d045a743438816317a17dcc0b068500ce576803280230bec00845b9884223da2dbc75717b513b62768b52893312645a9436791ca0d9a02fc9a100bd165658d86848b07218c40b456d91aa35e2081c1510205151e55e8214839736140e58d868a77268455e89728a671a5c072452b8d9a1d7c4128ae113cd149e43088e7103113b658f8b8085771b7415d44e591ea08b215dc2bb0459136e43884da80970c0402544e181ee1b6226fcb1f0b01))))) (q (q (q (ReplayFast.packedGroup 6 0xe6e1cd857d091504a666c8ced0d79005e28280170251046e05b811a8ddf27f412546ed8c3e1f7466446e78502057a36ecd090a790cfe19f85788c1b042430645b78df616da36dc1dd05260d9c2f18b4f1a0e0e722e9c75d11e2174a292cdab169e370424f852486332f9c18c8b6c8a4b149463746d19aba33644e18011169630dc6a68deb0aee1b8c6e042b381a627f418682b28c6b27f41e982b288f315141b1c25b0c690bd623c849d10990b5616a82f506c5145e1b08363135a211445b8cc70499077e6d58d5d01c236cc5a5801103be145a360c8bd1829078e13281e28cbf187c32f81428d0735cc68a46418d06231a28bcc3713a636ac3738c370c82097a00bc4eb1362005c1cb89fd1719140e31088e283232684432819111ce30aa0c8c9a110ca30ac4758986816b1c140c840218046008400d85170a0602d40f38b028d7f33240d946b798a6294a34cc6bf16d91a5e21383268d0b037c341cc67192d19f605d800a8cf7033c20584688ceb19d419c85528cdf10141f146699a2a336a331c7ef18a1197e3388cb08c6f0b2c29e463584ca269a305cb6d15150ef61de8b5287032c741c088a88897033c225426d99b233b4136460799b206546ae4089969e0a0c010802301122e7c0fd417d8eba05f22faccb30365057e0af80d3049917ce64f8f7e85430bcc15045eb875e249a281c21d1485124e281849284db270c136442f9ebe10ba1d5c3690755179626a841e8bbb03440698cde8b5f0bfc23741ef881207ba2d3cb0510362f5a2d0c2930ac500de01b80c5138d161e629898681332d4c4748b1d013115f657d88b88ae721bc242cf89090913be58884ee8adf26845df45698d9a299c37742cb9342234c1654567860601ea10fc7fb134a087a2b0cd5d01c108a67c486b6844708a4111438591ce0e122a3c15702b2294a29dc7f50ff62d7a249c55b092514964e186bc8a072b7c2d58c72892709a424941c7838e069227fc92b106a17ca27bc6371b5d13be4bc87e9168512b6569874f012d04de2568b36826704cc09b44a597121b7a251c503110d0a6e421829a8927086c10340f781ee3572242c2ab1f0212141034491935222341e1448d8af215f2242c6b70435118e16c820688033d7420044559dfa118a226c5690e3110be2b48f72883f2ad438c4401956a3dca1e4ceed1e050eb677586f48017002c36e437f8db61b721aecfb50e3d0bf67da86d085b33ed427b42ab9f6e1c7a134cfb70da1086e7db84f683cb1d1c27741b18c4211520c8cbef0a7505d63038b4a82e70bdc10d406d883e01b2071c0ab0555030e1c482fc817f1b242174011815615ca006c00d002102ae070856e810f107c25982d880df2d3c57c81e480931194379403796e22d2c3eb86cd14ce1bfc242806f164631341ae8aff188e10fc4b4896f10ea25945408c0f0fa605cc5708269075a15e45a78037065a11342fa804880df2dc45a586ff0c6a299c366818101c602fc5708b4b14ce1bfc24287d70d9a20bc5898b1b18ca01bc58d80ab1696299c3eb86cd0dfe20bc01b808680df0fac226854b05e617e40c88a170d3206c4341817500dd02fe529802501f22a0405580bf1696299c37f87d70d9a20bc01b8086817f152c1e489ed0d821eba055cb4b14ce060437f87d70d9a20bc2eb8ae1090a06242c180ab104a123434b8c0f128a17ac0c88a170eca05d42b38809080229f406180be810f2b8436687d7169e1cfc57c837f010e1bba1d6cae11696299c3eb86cd0dfe20bc5a0837f0bca24ec377437f81da0eb2148c51f05220dfa1ddc3bb065904de09b85f288231484208430796a60e2c18342d989222f22085c2d902161582227c823122d10be36a860a8447088c170425f8e5e304412f43f59aba06521aecb230b4d0b6e227844509e506065a9874b03010b666ae80e0852f3574070425f97fa1d820f2c25f0cfa0792134cb230fb6298c251426794f629741ae424585e60912093c8a7115e296205fccdf017e0fd2086c51b09e9039e5a586ff14ce1b340c2812681c7039c3a4874701c600fc073873f0bae2d3c2918421070d039e0bc826704d22d3c0738601021909a63ec803f052e0a041348b4a84cf05e42ee8b2304ce1d24454426782f2364413340e7969e05e433d873f0bba364407380ff0a8d030621084fe811f2d4c576882a807f187c01f8007169500fe047898b007e2d2c3da80c1011e2d2c5dd85d716a6262c2f6893d13d61ffc46d8d9484d70ea4769425f969e2be44274181963e10ba047c08f0bae2d4a047c63d011e1bb43318179021b060457085ed05ee097c40d88d50d0a09f4179810d068600241f1425f95f2060416e87d9034628cc004865f07320a7416d8b2a811f187c0474245865a14942aa416790862a0c50881670489042e2b78d5c811f023c0bc86ed0cc6227c456810b0ffa009c2d784930c2e345a085c00905ee102c6308586811f2d3c0858397072a097c1cc86ed169e2b845cd8395072e175c3ec81790bda198c0298009050228c416d808f1696069c37f8a67036632e426385a084bf1f640bc85ed0cc600241408a3104b20b6c12f8263034d097e5708bff1695038e5a58a670d9a0f24252408f8502096417b83f904d60044071825f011e1c8c3be82d9134d0b6e17b82da8b0f2b843ec85ed18ca069c20582f700123484658827d152a) (q (ReplayFast.packedGroup 6 0x4b4302833b0ab2068a3e5c42f089a118a3e2cf570d5d05060a08b988c4f1b34175414992f6189c0a4814e87f725ec1fd8d208f830b643d4c6a50f511ef67b487888c570ba463f452f8a5e18aa3ddc41f0802118e1ae878b08c51ed65a98b1515d217022b9cf5709aa15ca3d9c78b19de1ae23d5c3fb18591ea6355842f0f151afe26286be812f2b4c1e78b1d012e1d3445447a78d5e3dfa2f9c6ab0d3e1a92114c6a511ba220411485f30f3108365a7828104190c5662b889708b20eb459e87170b560c523d1c7e719911e6e4408f7f0f351e862918ad108de1dec5b9479b8e3608a43cd458b8912162c33a4485859212120d3c1a70a1d1ae67848d4b1a1d170e22c8489019a2dd4437878b0c1e3b9c59e87170d72081c2e18f7f0d8a220221ccf7f0f3110de2918ad1087210dc5a589fd1b06299c237830312a5176e56e85da836329940d847058b56238c2e38e7910da07c4746884b112e0a94677870486331f9c36683188f3f1ae47bf85c305291e6e2e186b905291e263c482290d72081c2e184d51efd1d1e4d3874682f725040bd88148d7f1f9c12b86be8f331ae42e182068f2f2c3403b478f963a18843c7405980b2172c1b581528f2314ac07b85bf1b56217c6f588f507de212c5ba8d73169a34546798cef1dce2cd4687878b0d72081c2e18f7f11021e247ab86ab002e1a946df869e8f1f25ec5d885c68ab73dfc2ad478d9dbe183a1bbc28b0a3e10241bb467181d203b43388cb10be915ce38b85728ccb315c6b4884b054a1c5c155820704361e2c4378b751b123c247738b2319de37ac67c43d585ee180c1cb839507b60f545188545049a08cc145866506c60d6a382cee70e2e36242b9456b809e0c6c1ad44858e36121225dc6091ad2212c5ba82c919e633bc7738b351a1e1c6c15584bb040d0d1635885a080571fdc01541b18e0a21941a281b089db343c38d82ab052a12ee10d84d50f1509c642582ab16ea09c414a4319830a13b218ac84b05562dd4103827190de08be3c5821a833f09c42098e83045d06760ce819f06290b2e18c8b4e802f005c333428581ba03c416541ef89760a140f741ab83563d7c2b544759f0611d2114cf830451156e7c1855a85fb3e0417e42699f0209a23c5cf8104511e267af8f6c8d5f3d7435746099d0618222e1cf890b850aae7c482aa86bb3e241ae46b99f121ae21d6cd9d0759183e30783ac88cb11941d646f19b3a1bc2379cd9d0de5184e30786f2815702ac63e43a98752184a33ac3a91da9122667d8ed4800b00145a6439b89120e6a31bc6910c6d19ce339867480af015c5a944cf899e2fd22f5c5eb16a5176e58885da80b72be402d45d3963e231a2c2c5d316a513be53584ee897b12f42c240119aba00423c2c40b1a39176e4c08a630bb5196e44a88910cb515fe4698c6089272b8465442919f02124a065c2f708160a44028828914620d6c2bf831b06c6032c392837c8e8b0bdc20580cf052201442a286f506b62b6c27d83628e6f0ebc435413190ee25ec5c485e30261185646b8acd163e2aaa0c7c2f315c22e6c0c786148193234c064466f85da28cc5da440d815a0bb2064c40d01923182268cb5315862b942e0446182461182030c4d10e960182292ccd90a4919265a585970e6d05fe608872f16d500165a78281025600145208aed0c0a05fa18ac31512ea25ca12bc7450f1e095a044cb53159a235c26d86b10bd5006e00d808887db1b0c58142f585ee0fb433742839696299c46b8acd1736188c2f687e70d9a30e458785f1105e19246178aad10361d3c0b441c1969e0a0c0678b4d097e05cc028812b03de094c18c836f03820bd40fd422b91ae2b345cd8a6713162094618859d10b216ec15081f90386314c6cb89430fca08aa0f6cb4b0fce07b4488877117ad1e0615f86f904951dee06882428a6b336467681de85ab1ac429a4171965e252c26e4093969e0a0c5a68171118612fc028812b02a20b5404981a08eef2d2c3f387768b43299c2d047798b221e9a3a0cd730e8101c62cb80708eef1c045aa476b8aa633223b4c12918dd026e3f3859d12fe026a3a9c6d515f2286c54188cc85a33d5c26a82d08ea30adc2f0457799b233b44e185768253270c094474b96961b0c1a747498b56212a235cb5315da2b3446b846a8543235c56682a08e8f10141b2431984ca0c62169c99305a51be621286f88b772b342dd474390ce14e2381c703034512060558dc887972d2c536859d076a23141e58480856f23bc15b42f18fce1b3417844338866211a3a0cdeb11fa3572362cb350b55016e39f878f0daa016a27cc57909f1060e311880e82f7060c0bd848a8b33314c2a9858e8b271d045a64467851228c412643b390ba119a0b2c82515c2262c2f68a650b0605944ee88510d8a344c2cc859307661da23a0c1dd01bd13e656c891c821b13e4086473d8c46187c42345e196960a4c39e409b8bc2026a39ec8c11695015e3928056885b0494216473b8cce3d5a382c70510ce294a066cd490791032606480cd0e4908161028dbe86170c2c43f472b9076010238fc9a10ff91c7636a8b4d13762d3a38ccd5d1b562d342bb88c919d91c563c984408e070ebc1d0827886eb36ac6ae8dbf0aee2d3c5a583751a291bf6029850e8b6f1b0c2db46f5872a0e5c51880de8dbb1bfc5358b130ac515f629e8a250db9) (ReplayFast.packedGroup 6 0x59c12483a919b6212c33a8b751dce1c240e740db95da235c3d1888e818300bc5a78b4d00ae0bdc3bd878080af00d45a58b4f169a0a0413a4035969e00bc1c5803516960fc44078b8f135a0bdc6138057058a03042cf822f0ef606143908723079e0bdc3bb80db10820b5c6c981a281b72abc5868b150fce051406d84e30ebe165c32940db955e05143668a67153e1f9c23d804113ce28fc4a38627105e186202bcdeb19b214ac017844b138633b407b84e51cf2194447a85f705ee1dec1c583f1006a309c5c789ad1dbe16d45a587e7030a2d3c7848dc11eae135453386cd0216015c7b48d5d09020e8c18a8e8d1506210c06d8a1b1432049c0d985e71221049e2d68133105e292445840db8082036a085cb4b0d9a299c017838b07e200d417b8c27153e0f3c0f640b78ae61d245ba4035805e2d2c1f8803507162e3c17b822f0b3e203c31189ad0eee1b3453383cf11ae12b43d18885016e1d7c4de4035969637ac66c852b005e112c4e18ced01ee139473c865111ea17dc1f8838b101e188c17b877b171e26b476f85b5030a2d3c7848b4d050237047ab84d514ce042c01a802f16961b3453383f10716203c31183cf159e07b201ac0571ed20c547468a8306b20d5c2b18127023605642ff82270d1204b434786910069046e08d85a085f72cf42d342839eae135420f886f05561e2c10d820684e33d5c26a879a842310bc7ab84d50bca0842135c2f716b5095e3f383cf0aa62e2c0d1422f96a60e2c2ee83e0842b11641d68b3d0e2e16ac13842118f161abc3cf41cf966a0bc20c2c30116f50496124826a808717b4289833f0c4d00be5a5804312f618843bc8211169a010c5a585ed12f6188459386950d2606143d187e70bce074c09288d3073a31b401784ef042a2c6427c8a7b14c21b1c3968a2103fa073c61c83dd07a20dcc3be421580862d2c2f6897b0c422c9c34a869311a613bc5a685c7027611cc5f08899087e2a0427c4211969e120c1c28b40824b268446985ed12f6188459387a30c6e04940a041d395c22ffa0c2c4ef16a62b4c46f8b1d05f600c420c85c082f7100411740e391a6019c10a40ab8892115c14f408f8b56184a021cb4b011e1dfc0218b53098a038c055839911aa0bb42a981b50ef20904068872312ed038e130831915c215a430e87a28157023c66c852b0ac216fc0058deb169600bc73c83b9098a270c2da85ab1e123b2476f86cf053a3a3426e86eb03d605ec76485ab19b214ac6b985610b7e002c6f58e79077216d437581eb011e16cc0218b5305ee3c245a686851aba33b407188fd01562fac0f88897109633bc5ba82c91dce2cd426a844d077a0aac7b482070d7208ba0bdcdbf066223d462b8d6910962dd41648e8d1cf2023c0218b5305ee16d42d58f091ae62d347648deb19b21a146768741112e33bc7738b3509aa1134155820704361e2c21786ab0d4a336c6ae85a2811f2b840bd88d516962364149804316a60e642d58ec91bd633646b985610a56139432888f5169a370417b8b4f0d0a33b44e1810b039200bc73c81f1009216d4784808f178e167c76f852310963da45ba82c909aa061438b884305563a341088206830b35740178e7913861f9c2d58cd909aa299c3668717105e0aac103821b0f161ae46778249112e15c4746872f0c9617e42b4408f981a2d4c17b87e70b563c242f68f5704c206145828a670d9a2cf429e88f913c60e744ac8edf0b2e31844258bff135a2dd42fc8573011e074c4994211912e1ecc10d41d393f23da20bdcae10b563b246f58cd91ae6158429584e50ca223d45a68dc116960bdc0218b53169e1a1467689c3021607240178e7903e201242da8f0903a63b7c0bd884b16ea0b246ae821110863a3444b8cef1dce2cd426a844d0556081c10d878b1a1e10bc7b486ab041a12fc352860500b21172108c5ab1bd633642b0852b09ca194447a81c91cf207c40248edf10962dd416489c31b822d3c5a9848b0b9615c41248cef1dce2cd426a844d0556081c10d878b1a1e10bc7b486ab041a1a94302864b19b5074e2d58ec91bd633642b0852b09ca194447a8b4d1b822d2c17b804316a62d3c3428ced1386042c0e4802f1cf207c40248f091dbe212c5ba82c9024a023e2b98a670d9a1edc4f1404385ee2d2c021877f03a5010e57688d715a62d2c3f385ed079e010c04787b515921d340bd82111082302414985530b221de432987e3130a15f429e86c707fe18bc530816d091908465a58043011e1d345a788d715da122c4a2834683a7095c57688d70fce17b414e84c50d7e06b431185530b2e21043d5839c80872d2c5a78b4d03a60f3c14088d715a62bb417b85ed0422235c5768b4f169625143bb8283068e1e8c37d874d008606b2108c4970916247442287770422068c27481b908fe32d21a3c3cf14ce1b343bb8283137a1e8c3af41d3879e235c5698aed0d36299c14989f50ab21ddc4a281a3091627dc1a34125969e0a0457d859f072a0e5c51886ef04aa04940e945a790962dd42b9455995c21f9c2d38bff0c361e8a231c40119b61e2c35287990d561e9a18cc77f04c22b8434d855319ae1e8c18c433b9eae13543dd42f19a1e1c6c26a846284eb2d4c56987e704c2061434d853d04ea1874370427596a6235c56982110e9e2bec2ec42118d9a2b843f385ed0e9e1d9417882750422))) (q (q (ReplayFast.packedGroup 6 0x111c199833718da26442ef84cd0d862fca091ccd90ac1032620582f7169e2d3414685570cce04ac291812302e60324302826103f635fc49c407b9dbe00bc3588843150616ac5a78f091d922d3424f8dc11b5601ec66c856080f7203461b80cf169601ec37f87dd004a299c36e830310e22c6c3e88c55056a06fc53386ff169e2d342ab86670c0a19bc361847d13f6152a0dfcf691972016c1798505009601044e289c90562205446d8cb48097012c5e38c6d0732177c4ec89d7102906be7848b75031f0b2409941399b562fac4068296804f06040758e791d923364295802f1b5602ec034867d0dca2d3c24f8dc119da03dc4068beb0bee16ac0d381f1009216d478484d50272063c5f789a910862a0c30f8b4f169a0a043e38b4b0ffa009c2ae875f114e1a04302820d1aa504e676f8e8d1096225c5ba8cef0271069e6d58ced01ee203424f8d4d1aba15da09ccee7059204e20c7c581169506060758acd11ae2e6c6a1875d0eb62c7c5a586ff14ce1bb413b85911a8a125c4a282f30ebe1b244de417b9e12315c6b4884b16ea0b24678816882f30b240b4c4ed089a3da41558667052a3d5c0bd416789aa1134108842f0b721ef2075cb4f005e33642958dab017601a433e8e790dca3b245a6849f1b8213546f5828111ea35742fb80e1101a30dc0f88d730c0e16ac02480eb169a059c37a80cf081615ea0b3caed11ae3b2473c8cd90a5600bc6d580bb00d219f43728deb11ea17dc5a7849f1b822d346ae80e1101a30dc0f885ab009235cc5a58f0909aa33b429281251a362dd41648edf1dce2cd4226814d0d561a9466d826d108626a41238ab881d705940928c6f083a04a459686f5019e094c2bd840f080e03ac34c4165969e3c2468d8b7505923b7c7738b35089a0aac103821b0f16343c2008f69002e3d5a0a6c42f0f161e243cc8f691efe005c3e24139966a04ce22682ab040e086c3c58d0f08021cec7b4412f9316209400c8acd1b19049e34f87a881f3235c56688071a2d02661038edf0f8101be0668ee716ea1b1419d404396a627bc566838d029a20fc42c81391a2500fe05e8b9c805f00bc01f8b23169600945408c8b0dfe10fc03787d90bb60264225896912c2010a037c02f0fb200fc591862d13422d345a587770dfe322c53386cd10ea20bc607864d19262e240bc861716d603b4037403f805e00fc0c040f394ca1ada073c3f1058a30d418340ad8b22098465e406f969617b45708627056a05a42b4405b9eae012417d403f805e002401f83f10716203a01fc02f00121f642f680ad0e7e00fc02d82f708160fec630806f01ce18a454a812f031d039e1fd802f0c0217b4073405b8e7e17b400487d90c3e131402d87f71aca03e417688db0af6090413980f3152900fe01780ad007e002409388db081615ea093c02f015a00fc1fd8777005e18042f680e785ba124c0d1403f969a175c2f680090fb2187c262805b01f2236c2bd89ad042e00fc2918ae1178e039a07cc7f70c3e2be414e81a7035902b6017800901f2236c2f68127048202b45a54127805e03e417686170012236c60682410c3e17b42e681270a7903e617b8777005e05945a684c70c7a03e45a7828102660e5c1ca8a310ada07fc3d781b903ca013c1864165805e002407c8b4f00f62d2a099c02f0c7a002465a813282a32a0c2638281044a102c6908c9706c20e5c1ca831b146210b445540f9860600bc2f680090c3e054446d8c0d196a173454a80f905da185c093853c82a31ddc017863d00120c0c5708133173632c44d6815102ca210460285750345059657083830ebe06cc30b86cb0f5e05dc4f38a671695054601786ed169504ce30f85ed0fb22b8424984430c55049e570844e80972f1c2798397072a1c8c518804a806b1c8c1a582e30e5100be01780350f4a2d2c1c28b410eed047e63686528217164c2ae402f805e00d45b440db8d2216a4537402f805e0fc401a838b030a036c17b877b0e461fac3018af907162e3c4d68ba7079e0fc40c282f70ef61c8c40782c50a860b5c4fe81b903461dda06dc03516961ddc18c409b8806362a01ac03501b62d2c04d85270bc1036e017803501b60fc417b822f079e1d4206dc03502c903065a782e1012e047c06b81bf035e06a42638898812f2d3c170811f0446084a01acb4f005e025c01a8b4d01822d2c239815502a2308c5f082c50fce29a422283f104d5030601780970bba00d65a780351696299c3668b4d018211cc44c87e70bb62a04310897b0562152a060c623018200d45a589a10c4604ec0b040c1806a258c5a587e70bce1e8c0e94097806a025a02bc86f04e100d601782f7169e2d343bd80c1071228c4612802f006a2d4c5a583f11a4203041c78b4f0712015c6b98f691bd6336429589c319da03dc32888f51cf237046ae848107460c2427285f71dbe16d4784862313fa06e40858623006a2d4c5a5805715da059c4d480da82173a3444b8459075a049c2448cdb08a2042a093c0cd1dce2dd438482f1166a16aa085caed0f4606b434785ed0f460bcc24b825680af0bdc017877b169a2d3c3c08056818337ac0178cd907e234844e18ced01ee14ac32888f509ca39e42fb8b4f006a2d2c6ae8dc11e1216d44078623171e26b424083a3061203046b98f6913863b7c5a98aed1cf233642d588d7110a2ae406d86f10ae2) (ReplayFast.packedGroup 6 0x20945668b4b08160bdc3cb8b4f169a0a3453288c7192e033c0ac88f3179624843da8cc504b901e600d898b00462d4c4128acd03862d2c0488ec900462d4c0178dab19da2d3c24f86d119b214ac05d80691b82270c07b880d17d6006c4c58825159a070c5a580791d1a0fbc2da867d054e07246ae85771e1213546f58c6f0c1233cc0478cef0b56235c68d85bb16ea172c1648edf1dce2cd4226835d040e0b643c5842f0d561a946b9869e81232c7c37f806080f32a0c2a887310525015612f869e8047006c0118b4f004f00bc30f898b16961d2c5dd834f0dfe1f742ce81430dda105c0d981e70eea1d7c349869501e6153c6298b1b162629ec54989250e1a061c3ce8ae70a0a07441108c1e8047006c5a68023004e219402a805116962a4c1b9840b05ee1dbc0854055969a008c07580278dea033c205857a80473364295802f1b5602ec0348deb11ea19f41168b4f0036262c764849f1b82135467689c301ee203461b81c900462d2c6ae857718de18240138621163a2c4458c809917a235cc74685b507de33cc0478cef1dbe16ac1478ee710963624164813308aa1a9434f84dd039a2cba013ccd90a5600bc6d580bb00d237ac47a8b4f093e370467689c301ee203461b8b4d1aba15dc6378609169619f411681c90036262c76484d51e12009c00d8b4f169a0a045a5859d13162994541855110ba136c0ee8be10df62a4c12a862301a6034445a88b30fde2f440d9875f0cb60c5c36483b50bc61414391887b137a13ca013ce8d0b6a0fbc6798edf011e33bc2d58ee702ca212c6c48b3511ae16ec164844d0b96053435586a51ae61a7a011c01b0a063b2400d802f076616d47468b4f093e37ac6d58dc119b233b44e180f7101a30dc35e8c6f19e633bc29580bb00d223d41f7867d045a07246c0808f13162d3426a8f09169635746b98edf0b563b9c0b2884b1b122cd446b85bb059211342e585f30299006e013801b16a62c74388401b804e25ec5a6801b0c5a2c8c4d1802300a2234c2058b4b0dfe1f745338025191601dc15a869d15020c0c42b807906c20ac402a8373012206f432a85f481230dc45a7828d05c207ec3ca812d15f6282a02acb4f0a461182011c0270036268c2da8ec9005e2d3c24f8cd90a5636ac05d80691b822c8c091880d17d639e47468c571ad219f437285f70c5a25ec5a684d519da270c35e8d4d112e023c6778edf11a616ac4d085c71dce335468d8d8910ee21d41648d4502d211543528cdb05022d2c6ae8d7300aa007c2e5825f157211b40118afb0985006e5a7802f004e33642958dab017601a433e8e790dca3b245a6849f1b8213546f5828111ea17dc5a58d5d01c2203461b81f10612032c0758e8d0b6a014444b808f00363da40488c0b163a104476f85ab0cca3d5c37a82f70816033c0858bc704a6131c28d836306c102465a680271696032c075809080372d3c14085230036066c049409180a2299c5a782810dea0bdc20580cf082235b4064825307ee0d8403c825b06e2030406b809081d72d3c5a68a8310da033c29440cb9d9239e40178b4f093e37ac6d58dc119b23574070880d186e009c5a58ced0a4a049429580bb00d223d40f8809919b61a9c1e4867d0dca17dc1848249011e13540658b1d1dbe16ac3528d8908aa063a065cec91cf200bc5a7849f1bd636ac6e08cd91aba03844068c37169a009c5a58d7319da1494092852b017601a447a81f10132336c35383c90b6a3a3433e86e50bee0c24124808f0c4225ec5e889c309aa3b7c4d088d30b561a946c48455059211340b4814d15da2ae415640c9898e1a74018813b187102663108a67169e25ec5a68a8310da26dc21589c10b7a14a45888b19052606dc0a785e309c61c2c1ed80d312aa152a025c5e30c362c9a013c0271cf2012c2358b4f005e2d4c5668f0919b214ac6d580bb00d219f43728ec9093e37046f580cf11ea2d2c6ae85f701c2203476f8c370b56235c0f8804910962e6c5ba82c905ee102c17a8cb11ae6189430384dd083a04947738b3506760bc40e08f688097009c235804a80f71a9c3528b350d561f2a025ce7919b214ac0178dab017601a433e86e5169e127c6e08ced01ee20345f585f7004e2d4c5668f091d9213546f58c371aba07c4184857718de0924092808f0b56235c5768d1b17362dd416480410d4e2cd4226835d013101060178b4f093e37046d58d5d0aee31bc5a58e7919b6210c12384dd1ae609b2013ce7919b214ac0178dab017601a433e86e51b822d3c24f8027027217dc0c080eb1d9216d417b840b0082012c6b48c571d1a2a0c4218b4b1aba1bfc3ee8a670b0203842ae880d114a227461b80c9015e32e43e887c718c20ad43388d16809700bc5a68edf08160bdc2d58b4f1e123b2424f8dc11b56336403d8b4b1aba1bfc3ee8a6701c2203461b80af07f6325c690815118c20e5c1ca802501962c6c58987d11ed232e415a82b100b60bcc2fa85050e56012a020c02f0302009c73c80eb1dbe102c17b85b519b214ac6d580bb00d219f43728dc1169e127c09c85f70b563c2476484d503e2012442581af166a3b9c67788971d1a2a0c4218b4b0dfe1f74533855d114a03247b48cb900b605cc57d8041107227144e589c9105e2c5c179850d0bd2236c08c41739696299c3ee86ff05ee2d3c5a6828d0f2a13f41c382db05c2)) (q (ReplayFast.packedGroup 6 0x3dc4068beb1bd630dc6c085b51aba15dc6378cf308b23b7c33e82a7059e183c0018f09019a3b9c5ba82c9006a0bc2020cb4d00062d4c01382b7169616745338acd11ae09844c5882518620f14097853d0db6012c2cc8042806b2cd42d54027800611ac0178b4f093e33642958dab017601a46e08ced01ee20345f580231d1a39e462b801b1dbe0bdc2da867d054e0b3c0018f09169a37ac3bd8c371aba225c2bb84590c1e31bc66d8489019a3b9c5ba86c505920cec17887811ed1008e0018b531696136c0118a83004d008e017800316a62d2c26f801b05ee1dec6f58b4f093e37046d58b4d1aba15dc6378ced01ee203461b8aed1cf20924011878117ba00d42c588d7008100d6017800316a62d2c26f8b4d169e006c17b877b00461e047b4849f19b214ac6d580bb00d2370467680f7101a2fac6f58c371aba15dc63786090b6a39e412484591dbe19f415381c90c1e3c240668ee716ea0b241788b350b55008e0178b4f093e33642958dab017601a46e08ced01ee20345f5800316a62d2c26f8deb186e35742bb8c6f0c1216d473c824908b23b7c33e82a70392183c5768f091eae2cf40118acd11ae0f140204027856e154437d84908047162c037400380361e140018b4f005e006c76f88a11ed2009c7468cd90a5636ac05d80690cfa127c6e08ced01ee20345f582a7059e16d417b81a7013200bc5a7849f19b214ac6d580bb00d2370467680f7101a2fac6c0801b07e23c241178d5d1eae15dc6378cf308b2183c0114027803634741ab8359005e2d3c24f8cd90a5636ac05d80691b8233b407b880d17d619f41538b4d034e072404c85b50716000c1e0887b025a2a0c4508f691dbe2d2c1f88f090502009c6ae857718de00d473c855103ba089a01ac6091eae092422c860f0b560bea013c22f0bba159a001ccd90a5600bc6d580bb00d219f45a7849f1b8233b407b880d17d60a9c013801b07160fc45a684d5163e2aa45578deb0502061461b8d5d039215dc637860900f23a3417b8d1d06f62d64679877b0f4226b4049807f00aa0b145b2872303c6146c4d886ef006a011c16b835106a624c40a2860506820694001875f141604b42cd85d1035101565a6802f169e009c58f801b00f234744d683f10716135424f8cd90a5636ac05d80691b8233b44e180f7101a2fac33e82a71bd630dc0e48d5d0aee31bc3048e8d19e6024c03f82b705ee1e847b48edf184e16d454f8b0d155e2ac458a850716963c247ab85c300aa270c676802f169e127c6e08dab19b229ec6b9869f132e02c412f405581660a4c6b9827900a902ce01786e90b3a299c2ae8cb91112222c29e8a710cba2c9c0f38662816317e41dd409385ee1e847b483f107163b7c3bd8b5906f634742da81850a0e3c2466d85c31eae0b145b2872303c6146c4d88035067a0cdc24e84530c1501e65a78b4d004e0a045868aaf162a2aa400d838b07e22a0c42189a905ee3474613877b0f4224c40a2835906ae2e1c12884a10c0a1ec409685550006145452084e7008e28c2013c01b08963364295802f1b5602ec034867d169e127c6e08123101a2fac153801b169a13540948d4d039201e476f80b107663a342da82f7013236046378cf3004e0fc47848437045e3da404940b19dbe01e40178b4f093e33642958dab017601a46e08123101a2fac33e82a7025235340e48f090036135473c8309016201e45a5801b0716141c08d89a90bfe13c435940b19d1a16d404c889718de11643078cdb091203347738b750d8a05e2049cf57042901e600d82f708de002400d809901260fc45a582f707160f9c4d6807f169e1024237862306f6141c5a682810ef6061403c8b650e46146c4d886ef006a011c1a883530162077412a805d0952071c5b640b1805e20444448883111602cc0018da101620692059ca6711ae2b346c684af01f101e65a7802f169a006c21b8f69050201e404c809307e22d2c17b838b07ce26b403f846f0c463b7c169859d1d1a36ac6e08123101a127c0948d4d18de33cc66c852b017601a45f58d810b6a357433e82a70392270c6768d7314ce3c2426a8f570b861a7c6c28d870b1a097c17080ed0d1e05fc32980530fde1c1c15e871304aa1714484888913ba064c0cb8a81117a2a8c0b8839a81631fbc565407f805e0adc00d838b0a0e2d3c5a58a6707e201fc10e823d03e61fbc0f3834d0e021bec14983a10bfe0cb41e384a30719026617b80af08dd024e0178dab1b82048c4068b4f093e2d2c0948d4d19b214ac05d806917d639e418480790b6a3a3444b84590cfa0a9c0e48b4d01260a0476f860f0c3e1f7417b8d5d138633b46b9801b07163c246378cdb091203347738b750d8a0b2404c8b4b0dfe006c0178507169e299c1f88b4d00fe08740f9866d03ce3da46878271058a114c599409981221ab40b34093805e36ac6e08123101a2d3c24f81291a9a336429580bb00d22fac73c830900f216d4746889708b20bdc6ae867d054e07244e18ced1ae6006c1c583f11e122d3426a8deb086e1dec5ac8c6f1ed20dec76f8cdb0b86183c2448f57019a3b9c5b281e316ea1b1428d82c902ce072c356409185ee0fc412f87610d1e047c3d640799696046c26d80b101661242011cb3d016d006e0118b5300362c74388401b8036262c0118b53104a2b340e18b4b012201e400d802316a6) (ReplayFast.packedGroup 6 0x3a3429e85b5062a39e42ce898b0cc2243c480832c808f3c2466c852b005e36ac05d8ced138603dc42f8deb11ea19f4116800315f23b242d580911dbe1b3c74682cf0b6a07ac04186230162020c30d861d0c463b2476f85ab19b214ac0178dab017633b44e180f710be37ac47a867d045a000c36782cf03d616d47468f0909aa264402d8399072e0e5414e8d5d03be0fbc25d884b16ea0b2438b82ab040e086c3c58d0f166a3b9c67788971cf20cac41285c9123e06e426e88ab008d016e30d86231dbe16ac66c852b005e36ac05d8ced138603dc42f8deb11ea19f411680030d9e0b3c0f585b51d1a3c24533860315f2135444989ad167621042a980d90d86077c1f784bb00b6212c5e38b7505921c5c155820704361e2c6878b351dce33bc44b8e79055e2c0c5e58545041235c41ba40b1984e0f8c1cc89ad08b62ae46ae81df097635cc68a40839d923b7c2d58cd90a5600bc6d580bb19da270c07b885f1bd623d433e822d00061b3c16781eb0b6a3a347848af909aa077c1f784bb00b6212c2828b7505921c5c155820704361e2c6878b351dce33bc44b8e790b3a262c6b9808281270cbc03240918b563b247848cd90a5600bc6d580bb19da270c07b885f1bd623d433e822d14ce13545a68d730a6a072404886230c3615141a28e8d0b6a0fbc76f846509760dd40bd8c391cf20fb4079409199b214ac0178dab017633b44e180f710be37ac47a867d045a14d40e48d730b563b24784800315f23b7c36781eb1d1a16d41f784bb00b6212c2828b75059213b459a8ee719de225c73c859d1316020e5e889c319da33646ae83751a2a1cbc608825f035a087446d80ab099d01fe00185b714ce0d9c1968ba7121e242c48381a3164e036c0a084e3095d01e666d822880df2d2c03783f107160f9c4d6806080df00bc6b98cd90a5636ac05d8ced138603dc42f8deb11ea19f411681df0392357400185b71e12180c26a8ec90b56012c56688d706ce21ac7468b9b0b6a36041f786f31dbe212c5ba82c90e2e017c73c889719de3b9c59a8d0f0f121aac3528cdb1a2a0dd439784dd0eda14f440f406180062be43018ba70f2e0d9c5b387370dbe0a4c49f8943020a10fc29d83b080bf0adc2c3405796a6000c30187f70c3e165424c8d9f163e1d543c988f111de2b0c05a820b106101564d689651a39012e00185b706ce136c0d18a010a5d011e6b88d1480572c8c0154043800600bc3b98cd90a5636ac05d8ced01ee217c47a84d507de12ec4258b7505921c5c155820704361e2c6878b351dce33bc44b8e79082e153c34a8a7b0b4a1da2020c00306ce046c26d8003155e16dc1b3852f0345006e5ba8d0f0909000e001801b16a62c7438840218d860baa00dc0210896006a011c36317650086001802116a62c743884021803600bc5a7849f19b214ac6d580bb00d2370467689c301ee20345f5800300422c8c0d88e790d7a353418485b51696020c746889708b2299c62683031ae61f7402085070c422d341f8838b02763b7c6ae80430046336c2a08d851b0e2cb4048814b038a08f428d852107d2099420d40438b6a00bc6d58dc119b233b44e180f7101a2d3c24f800300422c8c35e8d4d036239e45a580831d1a225c29580bb00d22fac18484591dbe009c33e82a70bee1e3416480410036010c001802100822d2c00d85070716188453387dd189a25a418189a109e22bec07384150ca61a440a04043850622847b440418042000c4d0862111d2350c4bd875b02f900d61498656804300bc5a7849f19b214ac6d580bb00d2370467680f7101a2fac6f58c37004235742bb8c6f0c12000c5a58d7300363b7c58e867d054e07244d085b505ee25ac6be88a11ed200d4533884309b616f402f86fb05260c8c40d40359d1a33cc22c860f006a000c4b5896300362d3c5a682811696299c58e86210bba039c61c8bcb13aa0ffc3298147026a06b201acf57006a15dc6378cd919da270c07b880d186e33cc76f80230d3e1cbc608888e806b15cc1528027909616aa011c489019a3b9c1634021805e2d3c24f8cd90a5636ac05d80691b8233b44e180f7101a2fac6f58c370d7a31bc304867d054e07242da8003003613545a58d5d1afa35cc4db81911d1a39e466d8cf309123b7c22c80cd1dce183c1638027000600bc5a68b4f169626dc6f5849f1b5633646e08ced13861af4637819119b6299c76f801b0a5602ec03480f7101a2fac61b86090b6a3a3467984590912033477382c70cfa0a9c0e4860f1cf235cc6be8d5d0716268428388e900422d3c140820d118622ec3028725174e24c40db8a03187900867b48021000623a400d81e3058a2d345a7828100062d2c5338d7d05ee0e2c1f889a10c42058466a813b07d230e42a28bcb0812101412d82b510f22e644248c3507fd00867ab80210045009e16481690042239c47589690dbd008e152805680433b7c4d089c319da33642d58cd508aa2ae415c40038036000c17b867a8007000c5a98aed1696009c01086ff163e16140304021805e000c5a98027056e2d2c2ce80230b6a3a346d58dc119b233b44e180f7101a299c00d8b4d169e127c6f58c371aba15dc6378cf3008200d42448acd11ae262c41286db1246008412f8d730d3d00d65a68b4f003600bc01182f70ef601043c08f691d1a127c66c852b1b5602ec0348dc119da)))) (q (q (q (ReplayFast.packedGroup 6 0x1841cc8397072a0f4c02c8a310a8a010465f823304ca08fc4d380b70761018625f837714ce000c4058adb07d6152c28484fb0a7a079c3618a910bfa154c4138a6f060a014c4fe847903ad017e01789c319da37ac66c80351ed2000c00b8b4b169a228436781df1aba16ac7648edf0a5636ac05d80f710be23d433e822d059e07ac2da8e8d14ce2be426a801d0376274c6b980410e5e30440d688db1016024a020c52b1b5602ec07b885f11ea3c2405f8d1519e5005e0018b4b0c062be43cb88d7159a005c1c583f11a3a060c4d680e6802f2d2c02080351ed22d3425f85b519b214ac0178dab017633b44e180f710be37ac47a867d045a0b3c7468003159a235c2d58f090c062be426a8ec9173602b40248edf00b2212c5ba82c91aba02c46778ee7166a11346b98d1500be2c545588017135a007403089d3072e0e5451880c9084a0acc45581a107c60c6c02785168193270c66c802f1bd6345476480410b6a3a3400183670b5616dc26a8dab1eae032420086230c3a1e2c23985c90f3236fc73c80ca80c32d340208f0911260f7c06484250565005e2d58deb00060d9c02085b5005e16dc7468ec9015a3b7c4258cd90a5636ac05d8ced01ee217c47a867d045a0b3c0248f0916ea0b2426a8acd11ae2e6c0588cef1dce2cd42268a670c062be42a183391406281c14981a30aa615742c8810501b603245b5801702ea191a02fc0351ed22d2c001802f0b6e2b341b38041169a235c5cd8d5d138633646768af9097e180c02c8deb1ae634542d585b51d1a3b240568edf109614ac6d580bb01ee217c47a867d045a0b3c0248f0916ea0b2426a80b119de3b9c59a844d00c2017c4d68e7919b6007435289d30d5605342178dbf0f1606ac21c40e780fe2c5403040cb83563dfa064cec90f2e16ac26a8f570456118a060cacd0f1d02fe1f7884b16ea0b246778ee7166a11341558133040e36fc093821a816f014c0eb40b58b6e2c741c284a4806b00d40018b4b16a616dc5e780b507e202ca05ac03516a62d2c02585b5005e000c5e78f0900ae33642958dab017633b407b885f1bd623d433e822d059e3a342d58ec91dbe07ac056884b16ea0b241788b351dce33bc05840b38166188c25385528167000c0178b530f2e2b345e7805700962d3446b829d1dbe2be43bd85b51e121ed466c852b1b5602ec67689c301ee217c6f588f50cfa08b41678e8d06ce16ac30184d500fe26b45c7846907120e941d380d3034202cc6ae81df1b021bc422c884b16ea0b241788717166a0d74773820709120b643c5886f1eae1be460c81090fde07cc664830b009a13740d683cb1ae619a2059c04b1d1a37ac01789c319da33646ae81df112e33cc73c859d131626e46b984dd1a2902c60258e8d11ae00bc4e18ced19b235740ef889719e639e44c585bb0b961a0a056ccd90a5600bc6d580bb19da270c07b885f11ea14d41f740919bd6077a01ac035169601d2021c0030dc602ac66c852b005e36ac05d8ced138603dc42f88f50cfa08b400187730c020b5416785ab03d63a3437f85b500563c2437185950c3e1f7426a8bc70a6a0fbc4258b7505921c5c155820704361e2c6878b351dce33bc44b8e791316307c1028042810706d4243407580061dcc37f8a670c021bb43fb802b15f2002432f8b4d00f2020c2a189ad07be31841cb8395053a06b413b86d500ea31b421288aa810720ec4208c0304ed01e637683eb00ca06b447d88ff081900d65a58035008e01be5a686210006087c57c88d300421b543a98a1b04c21b243b1806f098229ec61f880b08420df41ea406f962201da010c62112f62f440018285169a26840d98637054615bc6648a6f050e1fbc0888bcb04aa04ec0ac856d004213da023c0030b6e0e0201accd90a5600bc6d580bb19da270c07b885f1bd623d433e822d16963c240238b4b0006180c57c806f162a2c345578a9f006a0fc41c58c2707ce26b403f403580de2a7c5578b0d162a000c5a585b714ce180c57c80350c46154c420856d02ee062c24b8c2d149209f44a18991121a191432184cb07fe32aa01accd90a5600bc6d580bb19da270c07b885f1bd623d40ef8b4b00963a346c085b50cfa08b40e485ab1d920fbc379800306ce01bc54f8aaf17362c345588b150b6e3c2426a8edf10962dd41648717006a00bc26a85ab19b214ac6d580bb19da270c07b885f1bd623d40ef804b1d1a0fbc76f884b1b0216d433e822d03921bcc5ba82c90e2e000c1b38d5d0b6e180c57c89ad065a116c5d38ab90346036c44785110ebe1b5405f8791187e29ec2bc403581060e5c1ca84eb169a35cc5188035072a0e5c518800313220f341cf8233049633244298caa806b0f8c4fe803500060d9c2db8a67050226c4393825503ce1fbc056895a806b0dd46798cef1dce2cd403c8d0f0f121834355812d0d4a0a6466d87f5056e262c2dd8c53006a15e203cc04b1d923d5c115886f00f1020e01784d50b5633642958dab017633b44e180f710be37ac47a81df00963a341f7884b1b0216d433e822d03921bcc7848b7505921c5c00183671aba16dc1f3899117a213746b98d1519e633bc7738b351a1e1e2435586a519b60adc2e4831d18a60a4c29c85b1098e1572023c04707e20e2c23783e70c46177429a89ad0392016e76f8f5714ce000c3018af909aa0fac59d86cf1076) (ReplayFast.packedGroup 6 0xae66c852b005e36ac05d89c319da03dc42f801b00ae37ac47a82bb16a6000c00b8b4d169616dc3018021006a0b3c7468edf0b6a0fc478483670b5602443bd8d810de235cc0288cf308b2009c5ba82c9005600b415f84250df206840418c2c805b3da4059402b96a6235c2d5800306ce16dc19d8b351dce122466d858300e9008600d8b5300060084067871113de2d2c58a8759081632c45a68289170a2f2c0164021805e006c001810f002e270c6768deb0b1a33646ae80211ae63452010c02f0036000c0878b4b0042000c00d8b530b6e0d9c00b81bd00dd00865a9804b1d1a37ac76485b5015a16ac0238cef1a3633642958dab017633b407b82bb059e01247848b750592135466d8edf00f5006e00d8021000600ac5a540218082112c010404398962e240214021802e2d2c00d81bd0041010600d8017037a01045a5862d164625ec0018a670dfe1f743b98c4d004a10fc57f81db171204c443a8a81029e178c0a48b25031a0ba43f8870c8083010400d8017037a000c5a68b4b15f2234c02f82890006037c067897112ce05645e5805a80bf2d2c00188d315f206f453382890006037c06781590a8e2f2c4b7896500b70ad45fd40438a8e131c36c40418036000c020802b1695010600d8017037a00845a5401b80360e2c1f88099005e141c784801719b214ac6d580bb06261dec1f3818508de33b44d68623138603dc42f82bb11ea2d345a580431ed2016c00d838b07e22d2c189846f0c460f9c4d6804080b72d8429a81c900b501464e18ced0b1a336468a8d5c80870e4439281a114620472020c0030c062be456688d70f2e039a00dc04108162d340288043000618045a586ff005e1dcc0338e7914ce2fcc74687dd0b562be401d8ec90b6a3c2400b81bd09aa33642958dab017619f476f80611ed235cc2b0885f00f21b9437581eb003614ac6d580bb0ac2217c5b1858d17d6134c1fa401b98ae35a4425801b166a3b9c677889700be02bc3e887c718c20ad433881ac80bf33642b0858d1b56017c0ca8d5c80f301040218b4d1696299c37f80171212325c63386d880cf299c5f9854f18a6131c18f8a9280c32d2c53380430006180437f877317e61f7457c8041169a014401d840b002e06f425f83b7097a04841ad82c100ce117c238836f06e6080c1cc89cd1a2e0ad4324882f035218ec0f3827f07c604f411b8b92808701043208b4c80833b2400b81bd0006010401d861f15f2180476f80611696299c3ee87730dda0b3417983f303461644329853d0d1e0a7403c88db0afe141440580af1ed2010a030c9ad068634bc2a1404180c23a3466c89c319da03dc76485b5005e005c5b1858d09aa14ac6d580bb1bd60aec3758edf0b5607ac0208ec90b5616d40308e8d19b2270c67680f70a5600bc6d580bb1bd60aec3758edf03d6005c5a58f090b1a06f400184d506ce16dc056884b16ea0b240428edf0b5637ac00180611d1a16d4764802f002e2d345a585b7015a212c66c89c319da03dc2958dab01760aec37581eb1e122dd416488d70c062be42c681bd09aa35cc6ae80b11a2a33bc7738b35089a022408182b30a8a1fbc03f89ad17f62e9c3b54089800616dc46b83670b563b2426a8f5708021e2c3cc8f7f0d5e1aac3528cdb056e01d2042cf690e2e35cc6ae80b11a2a33bc7738b351a1e1e2435586a500de336a020cd5d03be35cc020406f856e01bc150407f87c615ec1cb8395061a15ac4554075825e01be2e48c530526154c0f440618d9e000a01dcb1f0d15005e01d80031696299c00b8773189a18045c4401780760184605801716962d34001810b098e038a030c01700762d2c03088d300062be45a68289179e299c06780df179605642a38aff121225bc43a89650e6e019c15a85fb17321d14042406194ce000c215899d108616f460b829280bf134c02f403b9696005c01d8b53169a190403a405f874618cc2e7403b80062d2c00b88d7159a08e4067803b0d0a2d3201dc9ef0f6a1d64205867b19622d341448b85179600b646b8acd0c4a2e6c3cb80030b6e299c5778603005a19e45d38552805b33243c385f50d920ffc2c889bc802f000c5a5801716a600b43878759016900d64d484db078500b600b800316962d4c2db860315f21c443cb88d7159a2c540168035135a2e9c2a9807e806b00b45a68b4b002e00bc001808916a61c4458a8acd11ae1e5c533860315f200d47b48b8f003a11a40dd86230df201fc21a899b19921fbc3f28441007500b65a58017005e000c0448b5311ae2b345a6829d1ae62be401a8f69097e180c02c8edf0b6a33642958dab017633b407b885f00ae37ac47a867d045a0b3c746871106ce16ac78485b714ce135476480ad03d6212c5ba82c9008e33bc7738b35089a0cec1ae8425040e0b643c5842f0d561a9402f8635135a273c5d3845b0fde17ac2a9829319921644016405f9696005c0178003011200d47b48b4d097e2d4c1b380571bd616dc53389c319da33646ae8d1519b616744c588250b92314c44d874306e616c2023cdeb0161005e5a58017008e000c015806e808f2d2c0238017969601d45a580030c062be401a8f6919b214ac0178dab017633b44e180f710be135433e8deb11ea08b400b88a11d9216ac5a68edf0d9e3a3416785b506ee12fc0f58d5d03be017c4d68543108a20ec42089f91ae6)) (q (ReplayFast.packedGroup 6 0x1d47b4803b1dbe0e641ca80350b563b2426a8303009201d401d83990006210c4d486cf07062d3c39e88a319920a0454180031476293c65c82451409012674685b50d2e001c25c8f57149e291452582611bd6357403b82bb11ea077c37583ef03d6212c152871700662d3c57c8603053a1a8c02c807900fe35cc1cf8d1506be011c024407989720bcc0d6888f0bea054c0dd89ad05c232c408089fc8067000c34b8261000e0e5c1cc83950e7a228c47084b508e626ec3778cc906c60f4c07e82f306ca07844228033091501be01d8395072e033c233806e80eb00ec02f8003060628ec5a68a4f148a292c00180871696098403b843105861254259801707320e541bb800701be32fc03a8083000610c400b84b3058612541bb8b4b000e32fc03a8087072e0e641ca84730e7a228c37783d3199204045ff807900f9020e5a78af90c061a8c041807f0fde0e7c3f282550c4627f414385fd0f26079c5984083800610c4161849509660bcc5ff848b02a606ec42289a708ee0b8203fcb4b0b2e332441789d50d861cd42a9833f07e501f60dd801c80eb142456689f10d1a13cc5a789a716ba11c4367832080772d3403a803b0146028404e809500be000c181823b096e01f400480d30c46034412a84290a5a2d2c3f78c9b072633245ff855f172901f603a803b012a027400180a10476017c1268007169501d6001848f00ea017c01a830309561efc03f8431087629144fe8cb5169a01f40018303091e12ac5258a451476293c3df843106de1fbc6aa8b4b1972001c239824d169e0a1c57c86a300f6282450686d7143a2864158810709ae19242fa407d8f06093c5e18b4f0c3e35dc68f8d3080f7210c4af8aa7117900ee01d8b4c80a3096c5b6803f97260d2201dc03b00be000c028803b00ea017c0018303086210ec21e89fd196a00fc1818003087610f44fe803b04b62db45c9840507d100fe3c1824f04b22d3c30f827b15f22e4c1f083e5097225a401f405186062dc409f8cbf0a6e2e4c20283e707260fa201dc0211b56336429580bb00ea33b44e180f710be017c01a8ec90016000c11f807b169e36fc4068beb054e2d3401d80211b56336429580bb00ea33b407b885f001608fc4068beb054e13ec02f80350b563b2400184d5169635742bb8d4d039201440108dab19b214ac05d807519da03dc42f800b054e07240018b4b00be00d4764830311ae2b3403e8427087610f44fe8cb50c4a020a028c0710d1a0a7c7ab8edf0d9e3da421d843d03d63a344fe800707de08cc6f5884b18de0a9402387171dce36244378a4500a2220459a8f0912de35da01dc08500761b3c1678b710e321b4403e8b4a810b01d4301802109f6017c001830300e20a7c278843b087a02344fe81f703ea32d4119824f03ce17bc30f85950f26159451d82cd166100ee001843b087a27f401d824e810708cc5a587ef0c062be45338bff00c233242bd89ad076213fc361867280fb0d9c46b823f09f602a405380a50b56135427a8edf05360da40f58e8d1ed21a5c00383ef1eae37ac06085b710960a946378f0918a61c5c0238b7519b63b9c43786a5166a1aac4408f7f0ab60b4423a820680f713ec01a80030606146c03d8acd09ea235c213843b087a27f465a8625169a000c624873d0fde2d2c6648bfe80f713ec28d84f080eb017c5a680df1696001c001405f8006055c5a64055817a01d201ac003006a055c5a64035969a000c01a843b087a27f422585af12d225944b78961086235f425c803f80060c0c5278a3b148a21b401f8055000631243f78b4b00c2021202acb4f046634c201fc00303761c7c01f8145050e014c02f403580aa000c2258a3b15a21f7c1c581d51afa0c0c03d844b0fbe25bc1c98083188a1c7c01a80c701ba143c5a6810510ea310a03dc5af00f60dec3118b4d197e005c09f83ab1696293c522807d169e16dc3018d31174e0a1c12a87ef011200d401f81050e050226348853f14dd00d60018a3b15a21f7c6be8303169a2d2c5278a45010a148c5a785b70dc6180c65f80031696005c56887df03aa0e2c28c851f08e20eac01a8746810b1d7c5088cb910e5020e4b68c0680c3031c030407f82ba003c00987c280f70024172407990861b3c4d48b4f070627c45ff407591a625ec07480ed0be901c600184270c2101be0018007169500be773802e8043000c0378b4d02ae008434b8b4b00e2188c2398b4f098a1562038c003169a008403781570d2e2d2c53386cd0fce32fc17c85ed15c206244ee8827104609843bb8559063214f40dd855f169e29d43e68335050212d424a80d7012d01267738b75166a21bc024406f9696000c0038b4c80cf0a1c2b78b4e80c30374038405f80ba1aea010cb4d004100fe074803e80b733cc02bc5b508b1012613488810091014613480498ab60122025c2d9040d012610d820680872be4021404799e616d46774037806e2d32021c639055100c658e8030808328ac2144031934218840b0402f95be0a42015c8d717b1008600184b905f22d4c0ab8b690bae2d3c140884701a6034421482751695006e11d824c802f000c17f848f026d000e17b8003002e006c5a98aef00422c7438788e9105a1d643ab885b09a22b1c5a68b4b14ce00c453d8a810086188430189e91342067429d8686804300ac33d8020805b068c1498c530b1d) (ReplayFast.packedGroup 6 0x2c58f8005158a2d32002c02511ae00940058b0d169600a426e883b004a2bb4245894f129236146c387330e723044005801f00262d7c1188199000a1282018cacd173500a60128aed00060be45a58b4d097203b42fc88d700b100960038b5280472c745a940139b0e004c6c2401b91d22d4a009c99b13561322006c1bb0d760512005c00b000e2d4c46b400b800e2d4c576854c800f0124005860300461fdc00980c500360fe45a6800704c62be42a18841006600340dc84d90c6200c401a82170daa041433f8024801b012400980c500160fe40198b4d001a0bdc0118615006e098c187830d008600ec1308b4a804b322c5a5400b80523b240248013018a006c01b8dab19da138405d8d730da6217c5a685ab1dbe008c003800b04c62d3c6e0849f0f0613644068b4b1aba05540ac854917d6299c6b5830d0c722c8c54d88d3054e39e42fb81eb0b6a135468c8cd514a6009457f89611a8a00f45a6820d13fe280c661403d9ed200ec7ab87051a9a1ad46c2825f1572172c0cb821d15f6083c196403b8a0a25540558d6280530bdc00980371312079c04082631a7a0fe401180c5009211bc4698d7d007a012400980c508de234c66a80071a3200dc6be802316460e2c4a8898903ce098c49b80811a7a141c00d8b4d05021e0c26c823d04322d2c0ac889914ce131c01d8aff011635141df80ab040204541308029022e2e6407a86a101dd00f65a787f71876010c0b5803f0f921ee452f803c807f098c29940358c06108c489865880670e64469880e8063180c5fd8339084500be49f899b0659006e1fc801a8047004c4c18b4c80370bdc5d2401594ce0faa003c013169a260c0038b4a80272d34011801b072e01c406880150026000c0ab8049005e18844d080310dee09345a78b4b050e180c34382610c6d00c601789a10c4200d45918160805f000c5b8801b01a2000c17f82430b563b7c1cb857b081226b41f083f71d923c2425c802300e23d5c00a801302ae00846d5804919da13844e18cd901ee16fc42f84d51bd632fc37b824d057623d45a78dbf03be0a1c36785430e320724746807b03d60fbc1b589a7046a2cf4425868d18de2dd47b48047083e21bc017401b8046000c0ab82ff00aa00c40388b4b000e32fc00d800309722d2c003803100aa055c17f80d3030a013c5b786e70af60c6c3608b4e803714b45be80171936140427d801b0c4600cc00182ff051600fc11d403384aa1fbc0288cc916b2157c5ff401b85ea006a018c3950046000c0ab82ff05be2d2c130803101a6188c4fe852d037200cc00182ff02ae0b7c25c8261000e0e641ca838b00922be4301829d00f233243f787ed0fca0954143850f06f2014c089811113561474133890480672d3c01988a313520b546648ce08063000c17f815705be2d2c5338261000e0e641ca838b00620e7c2398b4f15f2180c14e80791992186c02f855280ab000c0ab862100aa0e2c1ed82df1696001c130806e80ab2d2c02a802300e2234c4bd89a10006055c2838d7d16fa034c5a5839f00c2299c031405580aa008c038800302ae1884024800714ce0fac03780d30a5a326c0328cc90fde228c033825480df234c4bd839f08e633245a782850be9018e1f5888e80bf03641374031806a15b2011c0350ada008c068800300622d3c4238b4b000d00c601180d1036e2bb400181570c0608cc02f80311695017e1d781a30dae162442380628063012401180d1072e000c0ab82330c3a00c407f800302ae008c068839f05be18741cb82ff006a07a45668cb50ee22ffa018c3b104e626842bd402395da000c0ab82ff006a01bc011856d159a235c1b382df097200c402f86230c3a154c1198d3a80bf017c5a582930a7207a40298bff0a3a116a02fc06f06ce00d42b681a30b6e2d2a018c0350ada008c037803100be19dc30e8d3b0aa5017e46b806f0062027c4d089ad0006055c16f8367159a00d42b6805f0006055c16f806f06ce2b3401a856d01a614b409f849b169601942db82931b5d017e2bd84eb027e126c06c8b4b00ca0e7c15a403180de180c194402380de000c0ab80490e7a00c41c5864f0046210c541809a804701dc5a589a111d208c44228023087610f43718d82806300c446b80030e7a055c17f839505be017a011c3f10a0e0e2c00184b505fe008400b810d018601d44fe83d70202008c1b24077800607541f8838b096a055c17f81850cd60dec2968cbf002e04345ae40758006055c17f878307d210145b6406f80de2d3c018c0031696228c0ab82df0e7a2bb417f8035159a235c6648bff0062157c69a888480df000c5a7873d02ae0bfc1c5839507320b7c02fcb4b04c2228c664807c80930124001805f11922d3202fcb4d0092000c4d7404981720e541cb804914622d32024c0cf146a0a245a6403b87f2098c298803d01c900d65a6803b07320e5402f803500060c0c0248427176e034c5a5839f000e299c0af86e707d60a1c5a78af90c060a7403c8a4f148a292c2ea807700fd01265a5803500922b34576806f0006017c51d807500760e641ca83030d2e001c1f58a4f148a292c3cb80830fde0e7c3f288a304aa188c4fe8b4f050e0c4430186a30e29020e03e807f056a1a8c39e8b4e80fb2b345cd8aed035a17e403c4049804236ac66c852b0176270c0378ced01ee217c001805f1476))) (q (q (ReplayFast.packedGroup 5 0x1c000861d00061c444f7803b149615b2000c0070002009402f8003003a180c192802b07e226440188b77004e093c3f78cc9178a17d436a86c9002a299c036801f148e283a015c0070036017c001801d05fe00045d28603064a00fc177868106f21b54364802b0006055c5a6402b94ce007c07f803b13dd009e001815716990096001801d050e2074126401f800e0c940fe8b4d02da309431f401d800e11aa00dc00716ee001c00d832510b50046003801119da00846d5800319b23574070800509a606546b888c908d500460108dab19b2270c00840199376004e5628002801f000c00781571699003e003846b00262d2c007859701ba031c003846b0b5a1a4400c86230a1e2fc43294019801e16b4003846b15fa2d32009c8c71699003e4d4800f05e6001c421802a801f000c0038b4b0d92286c3888325001e1fbc54188cd02c6299c52685f0801f000c0038a1b08d60c94421871d1506284a004c061000e0bf2000c009072a012c1c4806b00e6000406a83d300be033c0628003053600c44f7850b16ee00ec5a5800f0ece2d34026832717fe29340ec400f969a317419382610df900265a689fd001e0314001803902b600846d580130716015426a8cd901aa0d7c1ec83d300be158442f80cf001233b46f589c30536077c15d88f51d1a0b3c6c084b9008236ac6b98deb13860a6c7468f570b6a180c002800f1dbe012c5a58d5d14ce104c02d83ad004e2cf45ba841f003a0a6c7468dab138600146b98d5d082633cc5a581b90096010c2858b77004a292c244856d19b600b400c898b003d007620082fd040e01442ad88811ed22e0c1fe8045023a079c00e81bb169600bc2858c13007a293401a8a1702dd004e003835f07b200e41e9805f13fa004c0628002802703540078059019e28ac5a684b900823b7c76485ab00aa00846d5846b1bd633b44e180f705760a6c74685b50dd607ac7ab8b3d10be23d45bb804b0a1613545268a37149615b42f5853507de004c0078b8307fa04745a581e7003a07a40dd89be80273da4024884b0e2e00945ba8012809300844e1846b1bd614d42da8ec919de225c5a58e79002a07a402440638ada00ea02cc49900b10186028820680bf0e64173405994562e4202ac0211b56336429580ba80a3001c16c404f91ae2d4a018c03116a5002e0058b5280972bc45a9402b80562d4a024c2a116a5011e2e98b5280870d9c5a9401980322d4a01fcba716a500f621a8b5280770ebc5a94037953a2d4a01acb1516a500ce5fc8b52805317e44a28152804b3b7c2d58cea803f20946c6401390de220417e855b0095002e4d6860305e62d9a002c00716a6) (ReplayFast.packedGroup 4 0x35740ca841d0c120dfc15381c90fde1cf400d8dc1138613547b485b50972015c214808f1eae2cf438b800f0b5620fc0fc8e8d1cf2336c24480cd0d520022017c01f18aa00846d58001001a001466c8d7300062d345a78d5d02ae127c6e089c3033e037c6764007800e11aa011c007004500b6003804e8057001c0254029800e011a013c007093100960038710803f001c4f7401d800e176200dc007006d005e0038354802b001c5bb400d800e00ca005c00716ee0f140008b4f03de000c25882f916ae11ac19280190502228c39e84330256332400b8b3f05960db401440019696001c5a68027135a000407880dd00150006003801d0036000c0008b0b169a12e40ab801f01aa00941438255002a14f4537805300ba2d5c003801b003e0354001800f00022c2c29e8a6f00a61fbc17f8325001a06cc664400996ea2cd443788810ab60022013c0070006006c0ab8a6705fe007c06980d1097210a406a800107ce264438889ef17a200f45268a4b03d2018a00ac00302ae0bfc06980d1097210a400a4025800e000c00d8b4d02ae299c17f801f01a6034425c842901aa00045858603125223b401e401f800e006c001801d00022c2c17f8603064a0f7c01289ad007e0ec45ab89ef007603ec07f8379169a1b540ab8b4b14ce1b2400f40019696)) (q (ReplayFast.packedGroup 2 0x98c00c4003969e00ac0168003002a0072001cb4f002e000c0098b4c80072d340008b4f005a009c0ab8b90800300940018b4b146e00040018b4d010e002a000c01f001a000c5a68001169e211c01180d100421b9c17f8f0902ae00a46768a37005e01540348011093e2fac62a8c371b56001466c8d731376) (ReplayFast.packedGroup 0 0x2d340018001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a400a0000000004000a0000000040000000840a0000824100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a400a0000000004000a0000000040000000840a0000824100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a400a0000000004000a0000000040000000840a0000824100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 59, 77, 79, 86, 91, 122, 157, 159, 174, 213, 215, 226, 229, 231, 235] 0x8a400a0000000004000a0000000040000000840a0000824100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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

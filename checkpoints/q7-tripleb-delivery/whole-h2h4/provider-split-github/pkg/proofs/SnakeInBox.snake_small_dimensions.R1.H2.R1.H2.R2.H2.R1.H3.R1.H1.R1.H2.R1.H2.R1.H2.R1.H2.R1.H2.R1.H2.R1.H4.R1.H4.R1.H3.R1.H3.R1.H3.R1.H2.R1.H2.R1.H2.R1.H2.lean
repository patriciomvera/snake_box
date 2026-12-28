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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x89c6eb439391ee1d6431385da871f0d945da8360871b1d545a9438585f60bd40e44175926205d449b4383969e2bc43bf437f83aa1b0437d86b886f3210449843779272301449b436983562d321adcaed16a50d5629184ec86a7265c4cf8b5e86a3149457f8b4e867b250419e434f87f20f841a5c395072e07221a2c321123a0cf64a281ce864f208c50c89de864b235446c81ca86472d3c10a8b9f04210c8648c817912390c7e1c6838903910c761c9839103910c661b5837103990c5e7f9900284ff09fc71d430f84fe38e2186c27f1c6d0c1e13f8e3485e709fc71941ed83da3532178c1ed1a950bbe0f68d4885db07b46a342eb83da3512104c2091a7d0ba61048d3c85cf082469d42e5841234e2171c2091a6d088e1118d2085c3088c68f42df8446347216cc2231a350b261118d18858f002c68842b784a232fa158c25119790abe1288cba855b094465c42ab840e3272114c22919190aa61148c8a8483090463f4257848231f20ffcc6f04ae07fc63042a784ae3172152cb490b650a865a285a2853f2d1c16c429d96860b2204bcb47012d02165a1808485372b4c2f687648533210c504429187e20f82147c69d0d3e2d7a141ce4f108a394213fce2f000238c213ec8c5118e2d7a137c1a7169909ae0288b4c80630cbc01883368487325464b85ee844734540ea8d16841334cc69a812d969a04b436c8b4e8407348c5cb8d2483fb353c6a881ef82b22d320f6cd4103ba350a075cd031a022e3c66c40e781ce33b2005c00b19fa33b40f5800b048a094467e80eb195e32fc668800b04a2081c67e80eb19fe33946738cd9199a32f41358cac83d7330c5c68cc481d733b46528b83194d002e13780eb04a233041228cb30486328c1148c9303de07b40fe8203041207ac00590011ffe308a005c00b186107ae0f58c3e8413082462442038406315a0fec1fd18cd07b60f68c7683df088c64240eb84a2091410382290482335466b8cc5197e32bc6588ca7193e323463f827d03fe07bc62f8c6118b6313c0758c4c84fb31bc3398c6a84df0944122820719d233ac66c825f19a232fc658826b993a32545be8c9684bf33646618b871989095e12b8c4b03a2313212bc1ef189d094665a81db196d091610382431941081e1228251040e07fc0f78c7118e631ac62f8c6118b6313c0748c4c84a3090464042458452323a121c2430482088c641424384523242120cc79000631ea114cc8703a63222111c1ed040e31d20f6c1fd03da31920fec20303fa3152101c2090406311a104c20904463ffc7fe8c208447002c617420983d630f2103c1ed03fe318a0f6c1fd03da314a0fec20303fa3112101c203040e3ff47fd8c1e840f002c616420383d630ea0ffc1ed03de31420f6c1fd03da310a0fec1fd03fe3fec7fc8c1c83ff002c61541fd83d630e20f7c1ed188207bc0fe8ff71fea30620fec00b184d07be0f58c3483db07b40f78ff91fee306a0f7c00b185107b661b81eb968e30ca005cb43184900260048bd10015079e0048bcf001507960048bcd0015078e0048bcb0015077e0048bc50015001e0048baf001500160028b6f000d07760028b6d000d076e0028b6b000d000e0028b69000d00060008b67000507560008b650005074e0008b63000507460008b610005073e5a48b4516b507365a38b4316b1072e5a28b4916ad07265a18b4716a9071e0058b41001107160058b3b0011070e599800a83832ca400541bf960a002a0d9ca8d0015065e4d9800a830f215c003418190aa001a0bdc853000d05e6428800682ef213400341759096001a0b9c849000d05c6423800682db2044001416b901e000a0b4c80d0005059e401800a82cb1bd400341638dde001a0b0c6ed000d052e3758006827b1ba4003413b8dce001a09cc6e5000d04de3718006826b1adc00141338d5e000a098c615000d04be30980068247183c003411b8c16001a08bc607000d04562ea8002821f1714003410d8b86001a081c5c1000d03ee2df800681f316f400340f78b76001a07ac5b9000d03ce2c1800281e3160400140ef8afa000a076c57b000503ae2bc800281d315dc00140e3800e15d400240e1800e15cc00240df800e15c400240dd800e15bc00240db800e15b400240d9800e15ac00240d7800615a400040cb8006159c00040c78006159400040bd8006158c00040b78006158400040b38006157c00040b18012154c00540af8012154400540ad8012153c00540ab8a960022054c5390011029e2688008814b133c00440a3899a0022050c41b0011027e1768004813b0ba4002409585ce0012049c2e300090236170800481170ac40004083855e0002040c2ad000101e6154800080eb0a9c0004073854a0002038c29f001101b614e800880d704e40024069826a0012033c13300090196098800480c704bc002406181f6000202fc0f900010176059800480b702bc0024059815a001202bc0ab000901560548004809b0294002404781460012021c0a1000901060368000807b01ac000403780ca0012018c05f000900ae02e800480530164002402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xc3c16c85551c390b6629c8e2a855b0c3415685551c350ab629c8e2885530c1c15485551c310aa629c8e26854f0a9c17780bb1a560b9a153c1fd1aad095e12b82ed05ca0b64694425783fa3552121c2ad0a3a090c1548257054e14ea284c2ab08fa072c2d7850880cf019c5a740fd83aa054c09280fc8b83098408881f6893b0754212810701f9125e10d810b093a125a252c1d10a1110660ea841888ff12945a94477969e047c23f4469942a285c23b84688567000415e8423056516fe0ea8151024e03f222cc62508b116f60e983bc8727074c1c9429384be0a4a2ddc65d17b6198a2dcc24f174a094a2a2c3f703ce12542a2418f831a2e4c0c744f389e62d4a05ac1db016916d62798b5289db13b45a945b38f0e2d3a2d8c783169d16963c28b4e8b471e045a7459b800e202a2cac0011025078e0f18a9483cb0794585458f800a21622c4c1e70a89161e0ed86188b0b04b45a486da812f181404b458380020aca2c0c0030b99077e0ef89b68aff075407e457d83ba1bda037c1d300dd00b60e8802c835b06b45a644d783c6135a0d4c1a9169915ee0ea86b8841f083c5a7421184222d3a151c0070545084e1098b4e8af3079c598457795722d4a2b3cabd16a500260048b388a9b2ad45a944ef957e2d4a16fcab716a50abe2778b528483074c2ed41eb8012153205dc2df0176342c68086971a0502ee2b382af19da07ac1578ced0ace02ec1208cdf198e0ab428e82430552095c29d82a718b22dcc62d41eb99b233740f582408177330c05d8cc48aeb2d4c577875509a5032606680c9039115ce3ec85ed0cbd15c6092826e878316741e0456f969a047c0da81b0810b17bc042442b885607222b6c0090a9915ae52b8c0714a114ee29d8c6c855f0abc67a452d8a5a3f1a2b4c52d1f89159e1578cf68487090c64c451d8a3a32a22b2ca7b14ad158e01c8037066115867d08a851f45157e75083731d4515766ea87951bad156e77989471de915666ea879b1bad155e197809d0661155670a825f1c25154e6f18de51baa375c6e48bab1b8115463bf8b4e8a9f0f7c5c283e68a970cdc5b883328a93033c12c41af835e2d322a3c3e517720f7a29fc943127e2d7a29ec8d711b60d561aa8b52881b0fac1c1c40507cd0dee0a7826104a90b1e5a7860307050ac625c814509190aae37d870103950a1e59285a484bf0a1c3fe8b4e84a3102c20682458c061a02111c4ed16a508260a7824e840f1c0c38281ca840707442c441ed969e1b543c7878281cf3a841bd8ea28017080c29e81ed041208a4698822305620aac0058207048a09446888d011a26330c12f80e7198a340c3208c9681cf327465880e7198a340c3338ca681cf32fc6568cbd19a633940738cf885570aac66682c701d63382158c2c701d60ac46728cfb0016344a29ec1fd1ab5080e6b78d6d0a7a080c6af453d845234b417482f105c307f46ac422985c214f41578cfb04520ac4673453d9a1e0abc67a8ced1a1a340c5c88d00855f08a46718ce104be09060ff8cc8845307fc1558cce83ff0abc29e853f0452090429d81fe8a7f090c64d453d8a3a32aa29dcb4d18d6014c63445399c42001c71145379cba001472f45359cd60c0c73645339e5a26b479745319f2e12a47cc452d9f8612f47e045279fc6079c7f242b79fd600247f642b18556334c15b851d048a32ba155c2b10a4e090c15545278a3a32b2106c20d169d14966ea823f1bad14766528605194d06ae6808d030d5a1a9c0e741a78b22196a032cb4d034e01940d5451780020bf415e82b28a23295c6048a528a1f179c3b2450b87f617a432f45098c3a16442c444f18cd6197a274c61b0c3a072a26dc85d09ab299452a438793c22ffc4f14381870e0e040e644d396a62ad46088abc842b08545a744d1808601340f944cf80ba01640f944cd89e22d4a261cb5315da2ad2260c14f0932063225ecad10a122d4a240c685090212de34881ce8967033c20583e2894b2b3455f44a187f20fec330449d96fe07da24dc10b036a064224bc21b021607e223ec86b10e2072a23dc47b08fa0732249c43d08760722245c9ad06cd122648e8bff123d120634281170d0111fe10d821280cf0834108806708f308740e644778d521aac5af44699436285c50a8a19039e1a8c3528b5e88cf3de450e8f7a88cb0c641b2446394ca218c529445f83e62dec0fb422f9baa08bc6eb44598bc6196a22ac0650399114e3ce879716bd114636489e6889f2e6c0d6444d87422ad2225cd8b1b3d110e6ea82211bad11065eb868a887f210420fc93b17be24d220ec8410395106e5058c03141d106636186b8882f3eac0f18fac830f046c0c34415850209321dac84315da0ed21cfc7dd073d104e4d0837688232ae45fc8abe881f0f8c5e083de880f3b1476d44019e76077c79e43cf9f9a0f3a1ffcbc309e50fd63c48b4e87df12e41b043b187623f5a1e7c3b11fa90f2650b8a1516bd0f1e310865c878b2ba45718b5e87831f7430f865c877f1bfc58f8a56877b186c2ed43bb8d92073a1dcc4b906c50ed61d089308767141c27843b19fa207947e943af8eba1d6c0e543a191e20e821d6c68117c61a0a1d5c7590eae072a04dc7dd0c3e196a00cc01901350e8647781ca836306c45a6439f8fde093a1cec65b17c6196214fc845053d0e6e09881ce830f061c0e742279baa) (ReplayFast.packedGroup 6 0x1bae3758b4e8fd32c7456047df82f205c449d47db8d0e03dc34047d796a62bc42bb47b18d261a545af479b8d1e17dc3454795904e1e362f689188f132f6c4904787839e16b424047858d1e17dc34345bd8bfa16f23c1c84314251e060ab877f851209323bdc6930fc6198a15fc2bf0ee11dce5a6804f169a12fc095815504dd1dc616a85828edf16b43b3476d806a00b23b3c603075913de27b84f48ec72bb439847618c061e2a1bac37503991d7e29184f48dfb0a0437e473d95e21cee301893084af37543cf8dd683ff35cc15440eb83fe03ac12b47399d561b1e7408e9485371b1c3f3829a8e6f3de45158f7a8e6b36140de8d868e630cf420f837710761cc2399c33d083d1cc62fc81ce8e5f25142fc89368e5b3d747b6472985c20bc2393cdab1b651c9608881f08e47141427a47219baa1e8c6eb471f8b4a04ec2a8471d85ae24c2185c30b060a072208dc93b023624c235dc6bb0af50b1e5788603058e04ec2d247118f1a1c4238ac6cb1436276a2d9cb4f0f1e16ca389c1cf067a20dc49e47118f262d7a384ced70e0f3bac78047019c7a209c71f46fd82ae093216bc2d70b051be619e89368def0aac52946f59ec21bce7b88f808de3190c29983b10aaa0b841e782f08ddf1e440e746ed85162d721cdc3e5177a0f820bac603126e05d41cd86868dd71e442fd85a48dd30cf40e7883712751b9e2f082408dcb27740b189e484a709345d182528dc71a2c5ef86848dc3166434886608d07299434146df8d1e17e434346db96a61b6628382ae8d9f209457089188d8317fc12046b98956123235bc98b0b3a1a762f687e70cb5179e34785e70cbd1a0e33f869c8a171a0c5a740c387f21a3c28540bf817e030c0e446b5841e2e6c10845b38daa16ca359cacd097a1332358c59304051abe234867f0b2e16ea356cb5f079229c44f046ab85020962354c1050d4f049c2bf46a5820a04fc2bf46a38df21062350c5e90d1e197a34fc63912f617a434787dd0cbd1a764f289e310421a6636581ce82f7278c0bd89dc8d1b1bfc3e946838bee1e441fac3f517d61692335c0c50cd519fe50c8a1b039d19ee0dc8039031d113e5a6844f06d1195e37f8a6714b510ae17f80c30cad10a6214842a8cf32d4c28282ae8cef0af40e48107085e19d6092857e8ce710e421b81c88ce3128c088818983122e840c5466d836a06e40e6466b8502099c0a082588ccf09c4082818a8caf00cc0ad802c8ca718c4120464f907a1652326c10503e105ae0b58a088c933d647b743079e9a3c8c18346479df23c32322cecf1dd1174e7678ee28b9b3a9c75e428385063a422e5ce7d1d2114e673e8e968a6b14e429a45c99bb637ba2e3cddb1be914c62988dc48b8b36bc6e245c39b5e372a175c2eb1b3d07f60fe8d7c85e7358c6be42e583fa35da154cd631aed0a0e14182a905ca0bcc7224283850639fa154c5b70552173470345b78a86172c6f845438a8217246ee45418a62171c6e345318a6217146d8453185d6170c6d042eb85c60bac6c642e383fa0b8c6bc41fd859207f46b243bd91e217840e9874f0bfe0ef2297cb010dc114b659386de852f2c9c2db4295852e0a52293c5430a5d0b762a182dc8597150416540878a82021a0ffc1ff0ba5095e0ff8cf104ae14c468442c983fe0b242938cf2882f105c296453b8a7614b22e7c4170b9d190e29d85ce8c833ddc7c346379eea3e1a317cf771f0918ae7ba8f848c373d547b346199eaa3d9230bcf19061d18567788f068c273bbc78346119de23c12307ceef1e0918367628edc8c173b1c76d46099d3a3aca303ce9f1d6517d674f8eb48be70bbc744427f9bf609fa2f8cdfd04fd177e6e98de68bbb37446f345db9ba637a22eccda71b75175e6d48dbc8017002c6cc45d58016365a2e9ccf1059107fe2e981ff1995174e6638cde856f3f6c15b42f19fb20ada174cfdb1fbd0b867ec8fde817702ec6c042a7817635fa005c0bb0016360a114c2a71acd02ee2e982e105e20ba405d82291a5d174e1538d6a8ba30a9c6b442b79fba0ada1d8cfcf076114b67df852c8b9f3ef429645699f7615a22aacfb90ad1105e7ca84168a773e4c20b45379f2214ea299cf8f0a7514767c5851c861f3cac187430d9e520c32200cf27080214cc79a440188023d0a177ce4b05dd0bb672482ec85cf391c17345359c860b92141c2f30a6a14dc72082831ca514de29b8e608a6b14d4737427f9c1e09fa16cce0b05b10ab670482ac8a73381415442f38b9a0bcc29c8e030aaa385a29cc5391c4917366f685cb9bb217266e185c79b5a17166ce85c39b120bae6ba82e383fa3582164cd0704ad07f629881fd05d60b8c6938d05059107f60fe8d528a6333bc293ccc719b5090e62d8242862f316412142b7862e0adc2938fe8856f0adc7f84317862e14c42938fe68a630adc7f74417882e3ea42988f9e882f105c7d9453b8a763e9c2988f9c8a77105c7d8451d8a3a3e942988f9a8a3b105c7d7430f861e14cc79c430f88023d1a186c30d0a663cda186c4011e890c1e18385331e650c1e2008f4085df0bbc18382831cb50c1e29b8e6885df14d473b42ed85da0bbc1418e5885df14dc73342ed8a6a39d2173c2e705da0a0c72b42ed8a6e3992173c5351ce50b9617282e705063952173c5371cc50b9629a8e7084ff09fc17285551c3d0b9629c8e2c85b3))) (q (ReplayFast.packedGroup 6 0x22c4364882c886710cc21a88bc940326a43b349ff833e0d724fec1f716fe07e24fdc05f117923ae46f88ea8f03033c3c044a5855612924d9cdd50472375a4d1c55f1d55265643a8877075523b61278b8904a923ae566861a8def299c37b45df95ae07922edc5df0bb637546eb8dcd1b822eac6df488790ee294a380c4bd159a23b230dcb5305be2fdc2774619821216fa1e1c86507850c3e187861a85cf0c3c30c42ad855a0b9a153c2a71b2502ee05d8d948c37221c30d4401910e3d8a177c4011df23c4a176c2ed0e020bbc74548bf85da3a1a444c2ed1d0910062008888861b3c5c18648bd81a2268a263c4c7169914a657f8529169d20d606d8994905300544d94815906a20521c4c263018a055c35542bf860a0e2415f46f190522d4a163c2c7169d1aa630f87f30d261a122f2c7490bca194a06bc13f0d51031e06b80c6872310dc1c8463391d618ca1c0c8bd070222fc37846a7886a1a9a14ec82705390bce2a182f28727178c300839291bb1d0c46e4807900e2d3a4fcc87710ea072a4facaed09dd27c62198435039127be357838693b32d4c24982ae93af034c1f049d5959a2d4a42ccb5311ae2bb442c49d39e2a0c324e6c8d90bfe0dda4e3c04f0059270e2538588938321945ae849f078526de132825b16b926d607a8660936719cc3b849af935e2d4a4d8cacd09dd26be46b8ad30e8a1f5a4d3c8d715e224da4d1c0d30391267e5a9839b055e034c4c0499d8b3a167c197499988120f9a4cbc8d716a5039606280e4932b19fc36589de93271b142bd498d943220ec505498991aa21044a94987903a0cda4c1c0c703952606216842f039125f62c5820291bb179446e437f88160fa2063c0c7016e1d041bf45d18ba21862175c2e305d6112c39a8d7080a7014c5a64967808601340fa496390ee21d4489495f9dfa25764448f110801256e1e483868d6b1ad45a7405980b201740fa405580aa016c0fa49598cbe2f4c33048798fee1f4a1e1c879103a0cda050c3c30141244e3a98751039520be302860312251fc67ab8f5d1ee6190432183b10fe20f3c2aa882f0a65133e02a84ce92af2b6c2bc4815902a16524a9c81b0b29191e7508bbf1d450c1e3238306911b223473c495190ea081a267c05b03e5027e04f84cf0399230e5a68157118525363818a50929725ec4b9419383262dd40c846e78e861804373429995060a62313c6270bc21d0c46e414d829205340e449498d9a299c4ee494783e2015c0fb4927969e36fc2ae89259b92377a37ac8870de906560dc81948f1b2b4c3c64479843611e2489c0b5043a2d3a488c38b0a0e13d247bc6c913b923d6062884e91db2d4c29184f291c72d3c3ed871f02e9238647388eb039523764758601048123466ea8dd70ab21e945af43918722233615d82f50ee1232656788488aa737942a98dbf1b91231e33f8a0e8e432bb423f425784ae1c840e7456386662ec419845578aae158c0e648c5910e3d82461c4b904dd23062f781f2917717a40e746a782a61a9a45cc755116f2bc456048b58bc6206c0e548b38fee1542458cacd114d22be3ec85ed0cb522ae3a58ad31581229e4ef8be713c922963aa8aef1581083e4208594814f2d3c1098b81041d028605080a716b922865768ac08c6718cc360489795de153225bc68f096d22563428bdd0d11224616083368ffb040408e857e8f13044401a814d031506b65a68121036a06b2378c1dd039d185e5698794862f1e2448d4229862e35cc5a68d5f0e6a08a46bd8d8e8ac31584378453b8ac214ea2e8c7fd0c2d0c1e7a487fd060d14762b0851c88031ff42004543862e174229ac7010a690b9e38082e684870c5c12185431be90bb638082ec8be71c042f942a7862e0a9a447c317045107f6121831703f902ee18b80ba8507090c18b8701050514c618b82430a61150618b82430a810b96121831705c916de18b82430b6d222e12183170a8637ba175c31704860baa171c31704860b8a164c31704860b22075c317048603aa2ecc00b0bb1175e00585d68c87158432144178ac2105a2e7c5610b9d14de2b085368a671584299461b9e92186a30ccf490c310c363fe830c861f1ff478d830e91133d247a848879e923d4a442c6250c52072a441c1290afd00ae0c5802b032121fe0a88155039121f6095821290f705740af81c890e71d2c3a28b4f05020952437c4431bc521a652e8a6316bd21864c7857890bf246c5fd891c90b7238c47281ca90b32b342bb478d92f61e3242bcdd5047a375a42acb1f0b71214e17e8301039121462fd8934909f098c2dc484d9a061a5c680484b9986188c66248498cfe278a3ffc7ff0395211e0ab88318502095208bc945022e24da417c4671f0120b641181ce9057090c18b8d7305d520a658e84ee903b0db41b78b5c903326744b9481386320b4c1b3458d8b521634101481180fa08740fc480f969a0a0409581ae901b157c757480b8abe3aaa404c3b10aaa0f3c3f848078b462fc42a84805818a098c2dc480394ca2962400c84509151ffe56685d590362772005c3170baa002c6b8873480170a9c00543179a46044c6924243862e00fc12147fd9e3e264478e47f19fc20ada2fec6330bfa0902258c14f008b12c4246402f808a00bc01647ef82f205c449c47eb945a28420c0caef158105ce0c0817312650dfe0e586d706fd) (q (ReplayFast.packedGroup 6 0x28ac1a2475d903624623adc75b0eba11f41d7883f12a52f9607080df096e1a2c5eb878497c337545b58dd697bb2f7c3454091812208525ecc9f912fb26844b945ab8b56081c4be81ca883719fc508841b10721b540e74b5994422d625eac1050afd2f4e57c82988db32d4c1c586d8974716ec01f8b6d1746197a5b0c74515de15da27bcb6107cd09e628d84f684bb097413c8254976b2ed40e54bd184ba09ec12a4bcf8e8616f25bbc84313522dce3018af912652b7e2aa83ce8c172dcc5bb860a90972ddc56f437596ee2dcc1ba42eb9b36212c17547f196ee1fc2415cd9b109620aa2b0cb770ac117365b985cc8487212c6cd82428c1b2dcc306440796e6101a0fec84b03f90a0e4258d9b050514c64258d9b0a6115064258d9b0a810b9642582e48b6f212c6cd85b69117212c6cd888a81d7212c075444b9b36112a2eccd9b0bb1002e6cd800b1b4e36f21d8cb7707610f3e5bb83ce979b2dcc7604bcb9b3636925e2cd9b1b452f0e5b98ec28e3700fc38d818a978309b40db8190977f081c52d4b4b8b422d2c19b45a19316168432d46cf93161b3a40cc86d1031116e088850508b52eee54782a2974b1f642b98ba50b752ee63fb84b708821a1a5dac6d714112ec657c8baf908628425c5c3e117160f9a5a5c99116952eb620580cf07bd24ae4958a8a975728844c346ef8f1e1bba5d4c5ed0fb2187c25b86630ae62e9601f8ba393220cba5cfc1070afd2e7601a804a973703241ef481992f62c8c316881897332c8c31687d2972f187c4d486df0f0d20265bb85cf10112e566cd884b1b5615042e382431723110c6df4b8f8216064c03581f6971b044c4ef4b899bc236ac2e24b8782de06ba5c2ca670dfe294a5c1cd9b10960b942258734970306e45a64b7f8b8a2df62e382ac96f7299c592411d94ca294a07fc11d01fe15fa323c6471d192dde7e48afb1f952dce75b88db1d71175e6cd8da50bad2dc66e7855296df2d4c58f856696db197c5ea866296d708f411c81cc828f051c5a64b69820e19d2437cb4f1b823734437450396a6140c1c582ae96cf03141fc83e096cb3a841b98ea2965b2d4c59684ec96c710bc21688bc96c30d0c19b4b5789522d5a2b1c03906e2158a5adc8c51ee12d6601f832e96af128c5aaca1913c92d1e0158497168d2d462e48534969700fc32d4b49903a0d9a5a3c479039a01fc0fc4b459432229a5a1cb1316362d7a492cdab088636cc49248118a0a07da138c271102105560a88155069502e620580b907c52d060e588e10b292cfe1cc83de967b12e4184835c85c7212c676884d05c52cee23c82148593212c1644abd9b6a372455e4b399322197a59bc8891d312cd64c585ed122d2cce3e58dea9663218c43381ca965f29944f24b2d978e1332595c7470e92072a119c31904662072164c84d05912ca645e83de964f055c3554b2594ae302c52a48b5862e22d42444b178ce616fa2bdc7030af52c3e5068c05141d2c2e089811113b92c260a9815b06952c1e3648386960b09841044b038cc2197c4ac803f04ea062a510c3ed14412c061568ddf1be50e0675083811d452bfe03581cc95ef01841064af5869a0d241994a9f8a72268a156ca9f055914d654f853485b32a7c16c45f1953e17c213fca9f04fd0a0e54f828295d72b0c3d84ae38d9612da214c429092212324b8c97101aa0f8256fcf6908023dc4320856108ce3e02066c2810499012e066804b005913fe27c84ff151d162627f8588916f23a445b4ad980a609ba568c2610d552b2e4c5859d0cb51bd65a98ad311ae15da305ce811d362b242fa8ec30c163b5c3078eeb0ba23c0431589d30dea1582564ce9b101901ee088826100f607c2562cb53164223a42a64abf8c3e1f643e947279bc6154c2ae8726957b110c6ef4abb8a021622486c90d121227721baca9f1ed2170c6ef8df3055a3a0474a8eab1d823b4c7738efd12ba10047b886410b8a172429a85cb0b9a174c1838f5f1eda3e0c299841707621ca41e785690a3a119c7bf40e79d423a8c073837495732b3445046e98e5e1ba255bc59103952ad619e8a250bf60dda559c2751177097c12a434591760d12515c94114552abe130894687730c641dc4aad843e08645ae4aa98e9a1d3c0e54aa78dae15ea0c0c7450301120e263848314ad2a8e5a988f30a9920b64168bd30d412a865a98b1d11d52a7e70082751bfd02ee05d8d731af51ac631486b0953b286c33f85e906892a6e01f80ef066612a424c8a5280e307c403881f29533097c12c483d907a16bc0e54a978c061f6a168c2d10b052a5615e832e863b2d4c18e86d89527277c5fe89e28c6b18c431a81ca95230144205835c951f06ec0db8b5c951b0ebc5604a8b8bc60902499c931181a24ca02ac1cd08f201fc02a805912ce02d2544ca5917da2942543cd5f05e6363c6c887351ae20aa2542c0c504ce093a53fc3fb1239281617b8a0494fb2bd40044a7984c2093a539c7f70c3e1a1a346cb1f0fee187c3464a6d963e081c3fb8a6b8c3e1f4a534c8ef06f1297e4ae8a4f8ab63bf2524c9a1135a0f8a523c1f7128e01ac18c4a3f807e080a518c7f50d261a2a516c26b04dd28ae4118316944b0cf40e7883b1275129605e84a4944719fc36a8a0a94430fdc5ae4a0784c603141274a0587e20f9a4a9c85b12a520b62f4868f0cc110d6566867f1092) (ReplayFast.packedGroup 6 0xf7462840ab969a0504055828117b90dd62638a5119520c0c19740ab9cf237ac6af888f0176175c5e58cd905922a1c5e28db90bb609fc2f98b4d02821cd42ad84c71f122d3c6df8dcd0e4e37dc16c888901562d343a68cc1197d02ae6d5826118862f746608db305d6097c0558d73034209ec1278f57014a0a5463986231be614d41ca82fd055a3a0c29c89a315923a6c5e68bc30bea3b643068611198a26b44d489a107ce3a3478483f107da0fdc257855f197617447648b5d1e0214944e98edf06e933163018af90f0a1a1c3ed867f161e284436a8cc3907612da65fc1410e6a37ac2a48e7919b20b245438bc5169e357c44780bb179636e46df8dcd0e4e37dc16c88890bae176c13f85f30ab60bac0528d731be60a5415685351d0214e44d18ac91d362f345e185f51db218343088cbe8e9b2d346608b4f15f21d347db81410e6a37ac2a48e7919b20b245438bc5169e357c44780bb179636e46df8dcd0e4e37dc16c88890bae176c13f85f30ab60bac0528d731be60a5415685351d0214e44d18ac91d362f345e185f51db21834308855b1f12330c5bb8c3099873d5c76a8eed1e020b9c622830d1dfa3b7c77344f787160fc427b4cc182822f7408881a1099532fe7848f570ba2119c7b4862b1eae3c242ad8f8919763c044e988c51ee23e04299841707621ca41e785690a3a3dfc7b68f5d12ba3bf465e8b77186132f676a8edf1dcd32ee76f8eea9973097c5ee4cb7892e141c02a4bdd84c209524bbc9a112ed1d3e2fc8586890312dc5ee84808e9b2b4c58e8ac10e9e1d345ec47258a0a1c9265ac60f19673bac2e88f0113a631167b48f5708ce3112379c62b0de532c659888170395247e4a2891e995f112c2e144b385ee12ca617c0df185d31667b48467137e18ac7ab8c58995b26b42a34cab8716281237acaa90de92f664bd862117b124864dc8920995312a42414ca795e632965738868994720ec411858e8e132f0c38489d299432a1c5e24c9f90a61db263fc4b709d219825b4c13f16d1142e28585b3039d31be0a6824e85d733646af8ced109a0baa41cca191072284234cc13f16d108be6148c7e84571a641c3422785ee089c117822b18dd315e3658386845b25742008f710c82119c62b422b9baa375c116822b063131fe52b8c7f14a132762008f70988326042814be597ca2c923a0c741188130c673c8e8d0abe30c254fce79153d326e2d688949823304432d406d834201b264ccb4d1ae61cd42a047e38bda1a4c3f18ba298fb357c5a68d730e6a31f264bce951901325625f8b4c992702942218dde992322243054c8f887210dc6424abb9bee0b62220cbfd096e110223dc3f71575116e210847b08b520460888810991b098406986aa9917363c5e2433b86760cba448c36b1121322614a8534990f041444147f193a63bf4462895d0fe1321645e824e9907128c22d4c819d562f3219dc33b06590a3e147867e98ff0c0c2548c2c86fb0df45564c7d8552112a63dc599184131e652a8bef14b1200e532880317de295226dc85d09b531de0eb84cc98eb07cc5c981f498e722f408284ca98e3112c6da4c6f94423132614c7031852081a5f2c9d1139e2462195c44b0b890ca61958329031917de2fb8be498db1474635c569079d31a65a9814104c209540d08a65104a2b3458584ca98cf3a0c74a4bed9d562f347694b8990162f32597cacd17d91e264128b2e80db02ac263806c899709840a0819289932f840028256852b36fc5a78cd919da3174426888b0b9215746d542938f122602052cdb5171101b6052806d09920a4c14a84ca8f1309843c44b899b7e249c6e48b8898cb3b9c4af4c63959a2b02630cdf30559317e01c83710665317666c8ced109a14c262dc9d30c5631664628f7118af3e0462ac5331011134e5a98b1d15de26542694c5385ee288440e833497570bdc5d5498785ee261a55dc2731575261e5108abb130d31461e8832e989f0ab439c8bcc989b0cdc5ba8334989726043914c498b6e14d2623c2e7061a311631588c50de71bcc2b04921937624825cec42f1302214c5ce454984c215223bfc0cf0efd136e26d8a8317de200a26dca8309b5310e13088ec98831b5c4c94403963e100a35ec6bd0da615ea61fcae10d0530f614b85a683032b4c0c04403959a229213bc27708062aea4bbc97710ca25ca61dc59b16bd30e619e89cc986f072c2f2c5ff0bc90a0e141855f0b9922ae58f8aed115530d628d8c3389f616d2618c5cb0b99205e40b820e8e871d043a181ca985f036419e85f9082530b61fc832e9857208c4f34c2988fa1652613c3ab0b793096084857e9847165c610c6910b75142628481ca983f0a045a7468d8eaa1a32284c1d10a111ba64d486e8983b33b442685b6983720ec20f4c1984f6096c12a4c17896e16ea428c94510a118063a98600982712e45a6414b839e19fc0a583869823040c32f4c0f8eaa098412747399d1a39e42af8738981726444bd83e0951725ec32d46018c022a2a2a4c2890a91302619e85e9091130164c8897b07c5193e40d864e8d9f17b436746538bc617fc3294c0383ae00aa55cc8d71571202e7468e831d2a202a004c9ab00112066469881897fb1e143c34bfb81ba1e1a5fbc0db01be106a5f8c5e30b792fb6412891897cf036c06f86cb109120fe4118b548b2b206c41f859492a7)))) (q (q (ReplayFast.packedGroup 6 0x119c7b4855b1d1a157c73c8d5f111e02ec2eb8bcb04522f146dc85db19b20b2463e8db516e217c42f986091b56170c6498df905b2222474c8eaf1786183425784c5169e089c6e085c50b8e0ab439c8bcd1db2184465d8f011e12274c187862b0e6a15244268f091b82119c66c8d731ed2156c6af8ced0b363bf44ae84011ee231547c088410a6620247db8aed15722b34508816b0f6a1efc4308a1b142a285c50c80090b0a12043d886dd0b760a1c01f80f505410a36746855f1cf2357c44780bb0bae2f2c1148bc51b72176c66c82c918fa36d45b885f10be618240508dab0b86324c6fc82d911123a647578bc30c1a2d3425784c51ae601b42638f890c02100c146856f1f6e2be4233855f1d1a39e46fc82d911123a647578bc305ee33645bc87351ed2156c6af87f7109a32dc3888ced19563b240fd8f570ef6320c50e8b0f142204b436a86d7108a20ec4208365096e072c0e880ef0b7609d4338831b17160d2c09f8c248ef710bc21680c907be0e5c1a5814317391c467848fb7172a0ab439c8bcd1db232ec3088f0113a60c3c62284a306ea3b24556459b8b6e14d46188cbc8adf26f4592428d8c022be44a8820702d205ac57c8601040e210450886d5028e2fbc2018fb71b561cd46af8f890a922be43fb8009143212dc30181ab08ce0bdc66c8f690ab633b4662868b0a82266c146847b046a316c7ab89c50aaa16ec5d180f517b62e4a2aac7e10faa0f2211acdd51bae149411a8baa851b128c2538b751eae316c6ea8dd70a4a08d462940a180da187c05041fb9e12157c7468e791bf20b644448e991d5e2f0c76b86110ba218ac2b08f811ee223144e98cbb1e01067609986cb0b0902865a681fb169e2b84050819d00da1f642f682f7098e0a345898b1b146a15543ec85ed05ee074407788af0ef6198c1fd898507921a443478c4d06e60d0c62183e70d96328c1c345558aaa05a42b78ae108d22c3c4f289e7094604dc194456f8ae62e942dd83fb130a128c5ab8c4d13ba27941a186cb079230141f387f30716246c19e80f5019e12022aac5e515c20bdc0e58b2b13261b1435e855508d2107419445558ae62e9425189dd070e240c4f989f7083d0a3603685e5033a0bdc5a684c71952295c5d28c5f06521f8c34a8a1b161e04b4369847b0aaa2d3c17b84af098a03bc45783fb189a0db41a1837d0502331c14682128aab072c4208ca7142110762518386851b146c54741fb8142067403684c70fb21cfc3a086e715f20bdc3fb86030fa62c4c58d81fb01de10740e58a1508d221042b983fb130a12cc1e4871110a21a2c2cd80f90cfd07ee3ec85ed115e198c1fd84690d221a3c6268b0f06e61b5462140a180da1f3451c806d0e0a1c0c0a38bef033a3c244558fb71d1a157c73c8d5f111e02ec2eb8bcb04522f146dc85db19b20b2463e8db516e217c42f98609169a12bc2628b79098e02843ec8ae110c22be437381cb108205a40b58a1116161b5450a8a1714321f142a48cc500120a343ec87f7001212dc2658573037a261461d40a1969e370455e8df905b2222474c8eaf17861834665816915c22c2c5a782f71ed2156c5e08ae116162d3c23382f71f12128c2538b571eae279450d84b7050215cc2b783fb189a0dc41be83191dbe183c2e8862b0c860ec439483cf0aaa14cc7c08f71118a274c7808eeb1dae3b241c5850700fe07ec1db826d01412f065d2847b17821a443478bab0cfe087c28d8b0f025a0a041094ccb8bca081a62dcf090b8e0ab439c8bcd1db2184465d8ba98ba23c0462d441d95f21b9c20e8a1086530bdc5d486910d1e0ca462183f106e63132146c99b0e21067603687d90bda2d342638b2312de258443a865b007e06742f28206833b2c9465483f7028226f45a782610d5502465a7828d18be0ccc0c7836b0632067423c8090937b21dc43a862d0c02244c4fc8aa70dae26f45874cc98c022ed262ac467150a3e047db8c54998f0f8c1f3839518e51d6e58f875b1571328e1cb8ca299831cfc3e94cbf841a01341094cb7935a102c6624ca38696260434c4c59950a3edc62c4b4b96960cca634c34916962bd2628c9d1139e0c5a425ceed10952e4e19e867f0bd2248a1bec37d08f12ab67db8f0919763b4c425cf0113a60c3c425895d1dfa230676f8ee689ef2614434437585ee13da051cca908f60bdc62f83f10a0e0dd4626803f01460db41b58aad196e09d45c988c10cb5310e19e867f1946073a542c3af1571268e58f8ab88e9b0e1c08981f089a70e2c148432995c228aa121c24305590686532882513b901b65a6814100da0a04055406d80da2d346348b4f00da2d340a084c704c2310c5ee825f0342093c194862313423312194c62304c205046398329198a0e5417e89ad07cd0a562828981055d01b65a68141150a2d340a0806d050202ae130825480db2d340a08261049e02ac5a78b4d028226bc3bf84d31cf237ac6af888f0176175c5e58cd905922a1c5e28db90bb609fc2f98dbf1b9a1c9c6fb82d911120bac6d58db31b92324c6f982ad1d023a6c2fa8ac9178618341308735098e3e2431182950222132c0368254852b3c245a78fb51bd6156c7ab825504be35cc6628295135214d439c8c31179a3b5465e8ed91dda3bf43088f01061a174462244d396a6268458e897b0c42134c4b940ab969a050450380aa87ef) (q (ReplayFast.packedGroup 6 0x1ef40814297850e0a5c4c586a118f62c7c5a9833d039e20ec20f8afb165a328c0a18c8c852f301c433886303960a1c5a78aa70dae272c587428d8b96173476a4287826611a40a385990b75058e3698b0f02c615ea136caf90dae1d82099cb0f02660e1a0efc46903be0f22117c7b1096e20ec50f858e84532d4c651829483f71414157414788d219fc2f48b6c820701c40368f69098e2d344018d5f111e02ec2eb8bcb19b20b245438bc51b72176c0a38dab1b662dc42f888651e12219c4318e8d1316156c7c4856b1ae631f410385c30c02324c5a78dc11bf2110c2e282d90b8e040c17682ad0a6a22fc741880b1d322b245e685f517863b64306861103f63b7c77541fb9e02274c18786530f6a11642af888d0b96173476a81fb1dfa25742008f710c8231520fdcedf1dcd051e431856b0bca081a04fc2cf0b0501c6036807116a62bb458f847e80e301c430f806c80e3027c0368071169a131c0a3866b169d051e0fd884310e221ac0a341fb807631e42548c2d0452214c0e981fb163608ba11ac7f70fb508a609f8666844f1fdc5cb41fb94c629744c4884315f22f4c5d88601028e2fdc36b8a17137226ec23485ab08362e4c19e85e90bf6161c4c2879916bd05ae4c78956828f2be4664413b9f6e212a05cc14115a1028e4458534813f01b4038834d069231341f88ec91cf2357c44780bb0bae2f2c1148bc51b72176c66c82c918fa36d45b885f10be6157c04f8dab0b86324c6fc82d91112181c20383fb169a12bc26288191e12210c6b9855b098e3e2405c8b4f1b82089c2e285c7055a3a045648bc31dae18440818535153e2f347698eed1e02274c18780a30ab601b4038834d069231341f88ec91cf2357c44780bb0bae2f2c1148bc51b72176c66c82c918fa36d45b885f10be6157c04f8dab0b86324c6fc82d91112181c2038b4d095e131426383fb01722d3c1138dc10b8a171c1568e8115922f0c76b86111ae6040c29a8a9f179a20647c488710eb62ab2051cc7909522bd401f80a3163e2ab2051c98918f23e240518a510166178c22c8c5909121ed44958a10820736ac39a8d5f0282152460e40b990862be45e98bb10c022fdc36b8c2908fa29544c48921176a16ac19e409f869a0d2462683f107f622bc2f687d90ae631a408184a909462b844a98a9d18ad01c603684c700e200ec1fc82f706763134254834318f2027c31d896f07c5027e038803b07f20cec03684a905ee31341a18b4d0172131c63c809f0cd62d3a05cc2f707f203141f140b59e023b9c3f840a785ee0fe405c40a394a202864c48206813f18044a8856e81233a64757407180da187c263806d00e231e45318a5d131212a4746855f1cf2357c44780bb0bae2f2c1148bc51b72176c66c82c918fa36d45b885f10be618245a684af098a156c7c480911b5611ec2e182351bbe37e416c88891d323abc5e1860d01462c7c5918b1b06ea3b2476b8611014218047648fb708ce3da42ad81fb1eae273c4df8c5114562c3c4a289430a7e1b5436b87b10faa073c04f81ca814337042e280a11559028e263806d00e2262452882070f92194a050c5c7189d027e2c585ba8123131c036807118f2298c52e898909520bdc5d28091163611a4587846915c20ca43d8813b12862b9c0f2409194a21794103407180da187c746855f1cf2357c44780bb0bae2f2c1148bc51b72176c66c82c918fa36d45b885f10be618240508dab0b86324c6fc82d911123a647578bc30c1a2d3425784c500da156c7c4828d169e370411385c50b8e0ab439c8bcd1db218440388f0919763c044e9830f01222c7c7db8aad188a3b2425183748123119c7b4855b1d1a157c73c8d5f111e02ec2eb8bcb04522f146dc85db19b20b2463e8db516e217c42f98609014236ac2e18c931bf20b644448e991d5e2f0c3068b4d095e13141468b4f044e37042e285c7055a1ce45e68ed90c2201c465d8f011e12274c187862b01220bdc6b9873500da131c6548a5718be11ec053884d1e12089c2338dab05ee33647b4855b1f1233b42db859b0a6a3bf4618895d08023dc47c08533082e20241d88fb70e522bb455c83cf0ad214747bf8f6d1eba3d7c7ab8307022214144df8a111076210454280ef01e6028c0ee814707e2027c62684cf0631027e17b83f1189a0c641be809f09a202d20a3cec91dbe174a053c47b05ee317c7848b4f095e13142338b791ed2131c7c4840b1dbe029c76983751d91029e7738efd12ba10047b88f810a66105c40483b11f6e1ca457683cf0ad214747bf8f6d1eba3d5c4df8b0f142204b4422836506fa2044053826d0a362eaa05ac07f0169028e24084b70f5e16ea038c0910ab63a342af8e791abe223c05d85d7179608a45e28db90bb633641648c7d1b6a2dc42f885f30c1202846d585c3192637e416c88891d323abc5e1860d169a12bc262828d169e089c6e085c50b8e0ab439c8bcd1db21844233806d1ed2131c7c48b2312c221d443b8ca901463b247698eed1e02051c23d8be5022214142f781f300e2087c5d541479eae0b9c3158c551ee223141868efd1dbe3b9a048c0a1169a0a3403684c71f122fbc0a387030e0a28e40b58a390e0a1c0c0a382f7098e25844b289f90bc62de431985ff0f6a1efc32f839d0d421a4401f867f05422c3c2d382970a5a0a942c283ad03ba04dc20e809082d7) (ReplayFast.packedGroup 6 0x18641f48605135a234c2098c2f1286023c3fb813b15f2091434387db06f205d433f81cb0d921b54453838701e62c3c56d890514e225cc0e187b0811f0c241fc83e900ee01bc30288d3082624fc4a08943185e18644d681d30c7212e45a7808f111a1fcc3fc86ad0d861b240e7887d113625cc10787c3116122363b187db0cfe0cf445381dd0d660c641a8888c916316340e5489b8d8627e243ec979120a21f2356c6ad14ea1ab456d89dc911b1b4c499484b8c72268444686030fee1d8c4698309104e12e46178b7715f224cc533884506ba2a441ea87db0d32212a446c389169d21f61e488a6851f285450b828e8ec7014c02886808da721144218362877321141dc420d969e148c095820c8d772d3c291887c892b023404e848a856312641584277892a09da0ffc2f303fe100a329c6c313b909163fb824489bb1b4c35d427184e2194c26e8827084e22c434fc62d0fba1a7c611867e89bb09c4329862d0fba1a7c6118763061212e426e476394ce10d2329c2710fba0c244138653084e13ac30f88b11436308c33f882d13220f9c4d688d70ec5222e2058b9a8ca70c2425c865307160e64584888b0919194e13883090c3e1f744138c230ca60c2425c84dc8ca72b3453388f70ca5222e25482710fba209c30f8c2317662b34440c31711ee0cf2430c1530391194e41388d7067a0c5c1d483e715da26b439844dd9766055c246427184e213743aa865289bb0e245a7427187f209c403c84eb087a1372138cb1f0612235c25c885d159a22e45a78a67104e277408988f7129210ac07e834b04e1137605f839a8857013c2154271969e029c1fc88d70a9e0e6c4d6863b017e0ad45768731000611e422f84dd0d6a18143ed825f08ee09c40e6485d884e2ecc246815b02a60af4429c0bf069d212e512867f08a120d642e8a65177d20c62548c7890531e44287481194222fac5064229969e2be41144161943605841c347cd95f21fdc662892d176a282450880f30f99202e3de87bb14a1202606d86cb0d45200e2cc86910cb917ae31485ea87eb0fd45a747f196fe3a020c7ca8f031d1fa65a9875515de2dba3f1cc0d16691f4675784588f9b1b5450c84808f7f188c2fb404b9826012a0c8c26103211ede412889a832304440c840b59eae107477586130ba202d23dac261191d1ebe3018936868b1ebc1a244d59d1a157c64b44cf8bd2133a268cb3109a90c1618284d08f5f207c18b42e984ae000c5f042b785d20ada3bdc937180224d23adc7d917311ce6591863912ed1ca621e843b117a2c1238dcefd06191c4645e84148e1329bc50a89e481570a0405546f58faa197a2efcae70bbd0ece45f8e9886ff2bb41a883b2819303241bf46dd8bd2247a0a3c555028d1b462f4894512451afe21184591969171e60985c68d7b206c10746a38e7e1bbc3b24699897a2b3415742f195da2eba170c2e105e11a3645e80b88ce31c24622465396422b3445b464f93423312318c92718c117ae4c58593115d161e2f585fb0b0d11b636c8bc907651186236846109d918965e482ae8c330bdc1bf460d9d5e1072300c395072e22f463745f386960d521d9c38b076517c657089528baf050441845cd8a3230ca2b0cfb7084618442e8862b0ac23e047b888c513a63c0476f8eea845f3bb4322822e8b971d4435f86d10af5172639f8abe8b8f012c25f8b4c8b6f05045ee4549828215222d5c64514bd169e6d58db30b86324a2cdceed1e01028e6d5854116a22e4405142338a3213ec2794231846608c440e45858c4a18022b7c149190d15a657887e8816b3b4c05a4535963a265445b452d80a61a0226dc26117aa3212268c3950ee1133e0e7833d0b0d032e06580b3184d12be0098b16894b1f7434644838e8e1af2212c4250c310bb62f882ec84ff09fc176447b8be217ca1d8c27f0be50ba61d882e885c30ec4170445997861832211cbc31db110765e18ed6854f0a9c5e540bb81762f2a16ccdf905b1100e6c88bc481db03b454d43cf963e2a321d6cc4116a50df637a8b5286eb2d845a9434d91aa193a1a4cc3516a50d0e254871a867702cc252432981be20d2167c01110510afe4758b52855b10bc34c42a5894e11ea14bc5e1179d0a362548482850f108c15f413b8ea21b5c351407180a60a92036cabd0149012e036804b0fa2131c0368071009618c409d856a845f3c0477e8c4684531b5c081416380ee07c20a1c1130341012e263806d00e2012c0a1866b1699050e5a7860102861d44598880282872d3c57c81430dae040a0a1cb4f0c022cc4401413b8e061c14658404b80e201b4263804b0c4a18a465887030fa215aa025c0710096136c036404b80e2131c036804b1005040e5a786031165012e036810316463c2458f807116362c4c7468d5f111e02ec2eb8bcb19b20b245438bc51b72176c2ad84c71f12218c4338b4d02c62cac4898b330f6e36ac5a78dc110de09fc6fb892505b237cc17682ad117e3a642fa880d178618341178edf0c1e0a1c22183031316074c2f18459045216842af888d02863a040258e9505d63aac2e28bcd0b923b6429a828d02750a1e0e58135161e262c3508c7b0cfd08be603898b050e209459885e308b22db42cc888108d22c3c1c389e5026e2b5419e822e82c7131c036807102062d344338863180e2c6c5f78b130ca6072c0b1829700da))) (q (q (ReplayFast.packedGroup 6 0x1b42430c9a90bf224f242eced5045d214e2e78adf05c108be20e8611045d1ebe4d087ae9097139c10847c396a61d5444b473396a62c7447484c28e5f2d4c5768ac48df306e4024844e8a8322f4066444b87162a8a121c2c90a8635ec64582a90896169c6d5854104862e445be46ed893212c2374c9ad08161b7a35ac71f0df1001e18480068cb318e42a2402d9316167432c4007805a001c5a98aed11ae2b3427744959dbe156c24a4657864a32c2329c8d312f900b601684270972055c248848c8adb1024290856c8b3f2114454835c8a8b1fdc6604485934205d2016c02d000e104a14ec823168908de28a854483a7299c118409b880e183a03bc755157100be53a816a805b01dc0e9861f005a1f7461189a9013610f453386b5005d026e03b81d313521f7430f8c230136299c35a41d383a6234c03b861f005a1f7461189a1013610f4533802e8137299c04d41d394ce01dc016861f056210ec21e81d30fba308c118802f135a22f41f1854701860d2c621804f06e60fba017c231067a1cc41bb83510bf2073c3908823161200bc1a541d394ce1ad204dc231067a1cc41bb835115da17e411b402d96ee0ac403b8431087610f401689a103a500b609d861f0fba308c04d802d108a074c4d68b3d009e0d2c594402d95f200b4511842a83a704ec25c809b14ce074a11bc5b5097a0eea05fc36b06e202fa03bc0770972299c4d088d303a60e245a74077890a0a7411b80a714ce0fe403b89ad018a0f8a242c389169d0a7611b84b914ce0fe431d83e3135a074c1c48b4e846f0e645b341758fb605d2118c6c914360e1a107c27b0dd902fe11b823080ef1fdc03b4075908a122a003c007163e2d4a003cb23000d00b657c8850800f195c21380bf087a01d41cc8b0909ca0d2c3ee861f1846299c0e8820f009e0c24003848516262c6c14e85bb0b3e26741e6802c80eb195c2138431017e0c2400386530fba187c61184270862292c2428b13148228dc58d898900ea1a3c23486e880eb16ec5d185910caa178c03a813303950a76027830909721a3c23483bb070e2ffc364802f188626b44d4837306c1083e57c820f1036210414e87328e4319fc374c3bb070e1acc36483510855194e04d87dd0c3e308c5898a41146e2c6c099865311f601d235ac09b0d861f7430f8c230ca60e1c47d882d0cfd10ae19e8c1b039d026e3ee861f18460c942c885bb0d1e19fc21588a711fa23e404d442b91fe23ec04d40bf8cae10f421d80bf061210ac1a746ad969e244c08146a79036252234dc603169d0eee33f89e3107e0eea32bc3090561194e41f86530d92286c4f146538c3e18fc0e78591105a0c9447c86528c7f1f7460b4615840207da22fc7dd14d507ce22f81f30bde2b2a279c1570919001e2798007082513ce0038b1f16a513c60248360892b3a045648e9b083a17d477584590c2a2ea2209cb5311ae1c821d4c9b116a50e8e4d6840b11c50b763a58ab885b714fc20f42cd8c7e2372165c12d020508ee1928c3682b7056c4304237847608dc0e6429f8926123213bc735191509c623c86ba844704ec0e5420f827616140e540758d5e11a42f4895880df168c2d88bf5169d001e138800700de109c25c830916122ecc246406f8a0a109c157400780de0e8c1cc8075000e187c3ee8c2304e2209c25c8309072e2c24533820f097201bc5848a67072e0c241d1839900ea088c18484310561088e5bb82230926074c02789ad04ed088e5bb84b914ce0c2424681d30626122c24a8222841f083c21884e50926013c01789ad135209da107c4b914ce0c24413848d110212f42798351053a1cc419e86e917be24d41898800805f0a7419e804f03a22d3c1848377139a18142fc86b50cfe073c621821b043a0e1c0028373039a1b0c01781cb07a6083c44e83ee853b1b2450d89e084ef125459e8223853e0a7416582da82e7180c19e883b15f224f2047cb2313f225ca037c00700de187c3ee8c23104e234c4d0869f114e1acc1a887310d92299c4f0406f800e01bc2188309087a01e444584b914ce187c3ee8c23104e05cc6118827135a26a4047417384461fcc3fc8173105a25142fc898f130a0ddc1e488fb114d05ce33f88a713c21acc3648351039e310c398817311fe23ec27842238c3e1f7461186df0cfe229c4f086b30d861b241a88731064a23fc47d85910135070e36484b6811f12541f383a913220a7435082cd0cfe0b744f0829f0d92122c1b98c4280df0c24003861f0fba308c138882714ce088c34c835100de0f9c4d681c3143628644ee8731096e1b0c04783248387209c453408f8b2216ea037cc23104e2644350867f114d001e25c806f061221740e1806f061209c441384b916ee09dc215808f14ce001c1c5839507322c241a5848d0626074c2458495053a0b3416e829f08e21a9c2da81130d59001e53380a707f22be409d86030fee209c2a7839b135a1024202863b12661f6c12286870ec6104c369832506de03cc157869909f6229c5ae8a15142e27ac33f80070cae1a6c5a146ad897a2772209c6030fb62be439781750cfe1b2434c89da83a72be45bb813b0c061fdc4998379108a18d454880778c061f6c57c872f00ed070e1c48b4e811f01e421e885280ef19fc583817480df212c2138431087a01e405f83090c72209c1fc842b09260d2c0e9807700de) (ReplayFast.packedGroup 6 0x160c19f83410482148428d8b4d0282113c1528a8e84832d341ed84ed10ca0f441818c4d06e20dac4b2896902820a0412082d70e7a2bb4498860500cd090645e81050ce9041e27684f5097a2282065c5ff12ca0f6c4b483d1060618f4120813d06a20af4251896904820b4443a887712c205240838b9f04f2032c33c4279969e09e420c8aa9111a2cb428182af04ba14843ca84fd07850af645e82bd0e390d461ed89690c7a090409e886d019e03444b2896107ae0c0c1a888bd029a0f142228241027a032c3a984ed12622f545ee884508d6097c296835c888b321c5a743c5819e18f44b0896512d20904068811506060f6c09e8351029a0f143478691117a0b441eb867f088a131c51789e3169a044c2bf812d1416228c0cd8c72888b033c31e896112ca25a412080d106060f6c09e8351029a0f14348868f0cfe22f4507812d17a91066282872304c218521e2c65f0d0e09d43dc88ba86a308dc38e42d1897a2a941574237904e0aec34c891883bf099411b41c395da2d4a0c3c7dd182104f61a88aab09d9045608a896903be07bc4b283db027a0efc45e81d50cf20b444fc413d818a25840ef81ef0c7a2564348868f07b6299c34c83ba822b07bc1ed81c30832070c5a7896912c225b40ef81ef022a25941ed83030c7a0f1457684ef0a0a03143af89590d222d3408488bd057a0b5c4dc8a091262284409e818688332d4c28282ae878b07bc1ed8698838725a44b0896503be07bc0e18a670c7a0f6c06289590d1e1a4434c88490cfe2bb436488a70fbe073a0e1ca6707b618f45a982af097a03144ac84ed0d1e1a441a8867f114e278c3ef81c2822b28bc0f781df07b6258431e8115078a04540f783db16a6141415743c5855e12f406289590d1e1a441dd43bf8a2e2114169caf90e75045652181df12d20454168899513f21b5c20c4115945e077c4b6896112d218f40628959139a25840ef863d05a603144ac8b4f145e07bc4b6896507b625a41818aa50af204543498a8114f62d3408488bd057a26e429f411585a62a94062896103be18f44ac86910d1e28bc4b2896910920efc361811513f10efe348868f0cfe212445386c90fde12da169c1df018a258431e89590d221a3c521896512d21b0457689f909ba28920f7c70b10da21d40ef896d12d20f5c18180d301a20f140f784330ce6299c44b8b25077e0aac1688b4d169e0a0425f812b00520ea429482d283df0f1406280cf12c2077c31e89590d221a3c06880d30e1621d443b896d12ca25a41eb83d106062bb40f784870926153433f88c7075e284409a88a313f2014c08a868104be0dea0f7c8750606299c4ac8b25077e0aac0f782d1169a2d3c140825504ea196c22289ce85a72d3c14084bf03d604ac12a821304ca11e405f82d3057d111e527830c888b111c222899c939f1a443478434878b03144b081df0c7a256406880d30e1625b44b48a2f078a26044e643c5945e03144b081df0c7a256434986910d2a1a3c385896d12ca25a433f8a8114f6272c2bc8849114e0f1436186c9158227e425b81150fdd27363498695150229ec4e58579078a1bc24e5cac715d51c2e0ef89610c7a2d4c06280d301a225644c084930d1e1a54348869314ce1c2c5408a7b0e1a0eea385c9590d221a3c33f8b250e160e1a386cad50e1925f6769897c8e1b2b6c5af470b8e161c3432d496f86ba09bc040806111792436263836092130c6415f46af8fb6073a0efc1df117a07542f189f88d3f06bc0148afe857f0d945bc836683bf21b40628b4d01a2034c1ed863d0d5e0f5c4b4896d01a603445a680c50bc60204000896512c20c0c31e82ab13f21b0c0ef89810825077e53385e9070e243433f869f184609d43f687e5057e124c59284c715020d9c1b981de857f0afc1d48b4f13d2211c52b46af92de178c4fc8001055617a44b6896512c225a41818a670d321b0c2b28b250af22a044e582bd08260a544dc89090a7e1abc4f349cb92ca25a41c3890d13d227ac49d46af8fca1aba4e2c8bd03aa27e24dfcb4f1b82110c2918c491ed230c42ad822e937b299c1dd49b985ae26c6576893a8af31fb42bc497d986208ba4bcc303056125be18182b0925f32945084689896e1a221f9c275108d0fae1f983eb151d1a26496892f0d110116219804492af16a40e7494980920da249bc309175924ae02987668d63219c10386b08e73234c39c432d86d60cd419683030952294a014c1af005209ba493cba103512486096826e923f1b34567817a91fb2cec5a748f78d9a2b3c4f148a3908a228c1ae4323969a2d3c25f812b04de01243b184790c0a0c8a159c2d5056501fe18c80bf00fe31d2475c4bd0a0e159a245c9ad09162de41b248dd897a2b3c157410982a2042433a4075926e01d449a45fd86a22bc427642d18eb217f215ac2b505a1152e4d0837888ab152c5a54037806e11523c6c8df0f1922de5a6814509721be22d8c12d0b6122ce08280bf03ed0ede263826b06ba2edc1af426784ea099c32d405980fe01641db48b182822d32116c41d1dd63c0430789d3061e3b4c7738efd04590e160e48385115321fc4e3489d8a862d346b98d7b04ed1c9e6d9886f1b9e1c9a44dc5ed12f6197a44bc1ef16f50f964d689a107c91afe7ab86be911b1d24120488b94ce294a440cb530a0a1084157487d969e1fdc16346d19316)) (q (ReplayFast.packedGroup 6 0xd0a248cb1b16261f1c17b807318f2131c53d8a830de603440698b1f16a619cc58d8b130f8e033c03982490c7618145ef86030bfe1a143e780c50fb2092c124863b00a619a4137849100c222f400081cb01d216ea342c68508d21ec456b8ae713c61b2c240898d129e04b435b46f38d161a3c34884690f622b5c4f186cb039e20fa35bc1e50f5a0852345c0cf0496092431d86870d1626b4029896e892324844c9424184822d4a216c4c7145900f6339803d041901ce039849116a610b421788bc86d70dac1b880548923034403980d3092118ce39a82428bc3169c03683051b81124658f89810825117e5f08b7c845b36ac1218443189220345c4822c85270bdc484407b89462f1c03d829281071bfc22f40278106009c0e4441994f62842039c2f700e50b2e24884b9091901a60348063035d0a1e14388bc85732d340dc8948813f1784319407385960af4088807301a61adc1258249088a08745a68ca316d2106445e81af0cda0ae404f46c18d1e25143a742cb80e61adc06982cb069607ea165c2ad169901ce03986b7169e141437c8b4f0e7e1f64069824b0366040c0968b9f117a0d2c0008309055d01ce06986b7049614140398b1f0f9607ec2da834b15f60b2a039c2470d6e141408881f10bde11145a787f7019e034c062824b0c761b04062863b00e51b0630186f30df21b045a786f30de91b0638e812d173e0d2c157875510fa238c25b89ad07ce0fec360471d969e180c3fb81030b461ee43d1879f039e120425b870a85970b2c5cf470b81ea16ea37ccafb15e216d237ac0e101ba038c57c842a8de7235c46d81fa8d83128c58146419f12182a0ffccd90592150c05d81ff1b7233b44158db516e201b416c88890016176c176855f0c0e101c3078e8d1d323abc20e8eeb1e02274c18788c51ee219043798f811f12214c15885371ae23dfc62e8f6d1eba257477e8ee71da61354740844316f9168631d8b2300e7234c03941958b422b2c0c540398072065235bcb53159a2d4c46b8b1f027901ce4bd89a100e625ca1b2c6d502e902763fb84b700a602745eb8bfc813b023404e86b105ee0d92358c9ad0c0629ca101c87704051ab62ff8b4f0fee2be43a9871e8bf735cc5a68cd9109a2e0a2c3c67f13bd15b64d48244896b2bec5768b2c805b1adc3f385ed17c600b2142c285096a15b20d8c6ef067a161c0e740c195f616d2019c5fb128a24f2008c0c1006600420d7cb4d035e2de40d8454b8c062be42a5469b8d361a7e43a8a588d370aac59246798c0626843fb86390d0d199e3aa88788cb70f8c312c9ad16e5185654188388bcb20dc49941218d3e04840e645cd95f62bc413c4241959e09022e4c2ff16cd170613082588b3f10f41a540938126135a2c2c82508d5160e76f855b045905ee3668a6702f515e65a783ab15e2238a2b4c8130399154e54182f08a9b097c140869b0d0114b612680cd04be28045a7452b95da04f45f9854c8a532d3409686d5183e09ba28bcaf109f90d36435834c8a072d4c31284cc89fb235c63144dd848e07d2267c98b0b3a29dc3db44af84c20962243c03f0cc50e865a983a1098507ee0fd8b5288db29fc413832e88d7036406f833d11ae246a227c61f0bd2262c347859d0fba1992222c5050b8110de07080d901be133a0b6c16d0f990a9e1538d850176223c6af8ba71b0d10461b988ca87ff2d3c57e852a854300fc150434593160d121f9c8d317b10c263aa8a6c808b0c240224011802222a21e2c1fb16a50a5614a8b528787038c40443bf91a625da1dbc8e90ad10dbe3ee83f2816702cc35843518df22d321a0ca83076d0ac617c82b0867f1264418431588da2d4a189c5cd16a50c163fb85c8846708cc5a942df91aa205a15ec8d711550ace21c888284f32d4c1ff84ec84832d4c2b38c1505bd08de2088b5283cf0bd415941c3935a167a017c7ed005d06fe21b8304836f23642c241b391b217920c7c00f095d04f64fa8b52826b224c73c41158076199a083c6930de9032e541883480e701cc5a9896d12d221dc43a8b4d04c2041c2eb80cb132a2d3a083cb53075e1cba065c1c30a9901ce08a8d5f111e02ec0058cd9059232846dc85db12ca0f6c4b480cf05d636d46e7855310ca21b473c8e8d0abe11ec30480cb04822d3c05282d911123a6475784590bc627e4083824110da04541ed83d7060627143b88073054a04d45a786990a6904d627682330a3e063c5a6410783aa22f436b83bf020e0c0c15d82d705a5041e764841d0d323d5c5a788651cf221d443b886d1dbe156c29a8af90d5a3bac3078f011f6e37ac1738c611d0213547698ee71dfa0c346228f8912f22d32065c86512ca0f6c4b0896907a20c0c31e80cb13f2075445e82370ee2160c04f82d7189a0dbc19f837106da0d041698b4f020e04d409e8a0b141224c449d81b3037e2a045a6860511620a0422781b700ce148428d8b5d03ce129c3d88b590cc1041e4b48965019627e40ea88bd12c20f6c432823706060b5c1698b4f0b060f44626834106da0cfc4b68969020e148428d8b4d02822d3422782a5151d090615e824110da04541ed83d70606075445e8073054a09e4290851b031e2d3213cc4f509f62d341408279031d0af64fc85e284f313140f5418f82820afc1b68313062a063a120c86507b60f441818c4d06da178c4fc81d5117a) (ReplayFast.packedGroup 6 0x5bc5338d5f0bde156c7648467109a3da46768cd909c213640f48fb7042e0d0c6df8c4908c6185426a897c88c73b2430184b7177219e433184d51e121ef42c1416f928e017c45e8027000201e40e581af02de0ccc1b98c4301ba118a250c6d5036e033c30187f7048e18ec039803d03b6128406880d30ce61b5406787f7092601cc31d811300be0e1c45e8a1913da27dc000848118f203cc5da44a1928e12f426f883f039e12dc24080f50fb619e42508368864f07d40fc84bd09b2044c02f8327042622f43fb81b70daa1b5c00081cf090216a40e544638b5212021b4c9ad05ee0f9a0d0c1db14ca262c4128369043a08f402e805700b62d3c41787f7036e1b5c0d083f486d3050c2f786e10cfe27843c48113097a251a0a1c1f503f212f40a141a196621f2c3e48a5280b300f41238507071606844a3805f117a01e41f8805883430344069867306fe092c12481a1000a263420881cc83430bdc1b486b703422a0c263855b08c6299406880d306fe124c3428b4d0e6a0344069867300e6286c53280c5019e33b40d085fb1ae62a0c2ad838b007a141c233884d09263e247b48cd91eae091c39c8789070e074c7848acd0d66044c6af81f7058208146e04463896e19543d9868b0c062d3c6e0807314ca03140678ced01a2034c33985fb1ae62a0c233884d09263e247b48cd9169a00f47ab87bb0fba1ef42978d5f08c6294c784873510ce0b045424411825a104232ac4b7018a18ec5b685bb0caa16640e786a08d0b2d3c35687f70c061c7c3e587c90ea22cc452942c1888636ac2ec82c90a8602ec6db85db113a1c9c2d382d905da03bc2e28b7d117e024422c856118922e220d0c36901a2034c339803d0a0e124c03982470342286c58781370daa2d3c17b82c114ca0e1a0d0c0d1018a092c31d8247096e1afc062803d00e618ec123868516da17bc0f88113122a068235fc6b70606009c63c880b00be16ec1a142c187e20b041b58c4c8d6f0fc418c82c118991a163dd87bd0ad50da606880d30ce60dfc2498b4d049609240e680030d0a22f4013808106d204b414c8049006e1a043448a0e86d309241258b4d0a6100de2638369006e0d8a344c0cf0c7617fc33f46818f8a1f1c340468580c214c2340c1d914ad17fe36f89ad134232aa298c1af0371104641d8a191422131c01443dd898e2942101c98d025a06ba0ecc4a914ce19ea0b4c8690ac903be74680e70c11024674680e7012102ce34a899b0d0d00f65a680ef01662cac000874b16a600f421c88bc807b03bc3e58531019e33b407585430176002c01e805300e61f240598b2b08c639e400087351f121cfc6e08b4f0e96092c1248169007a014c29880ef0e921d1c3e487cb13f20f745284169818a22f466c8061109a07f46458db90bb621bc23d816910d63a342af8609031a295c5338d5f05d6156c03682d911123a640de8e811ae606720dec55f1d5e3c247db84d50d09063602984c704dd05a652884c704dd00f6039853101de1f243e580b316561cfc3a58b530f82092431d80d3019e00f4371868f0d221a4c34a8009108219fc0c68169145e26220b4ca5302d2066e4f28be913c106364978a5681671cd42988f8901de1cfc6e08b4f0e962d4c3a487470f921f043e582490c76074401e86b701de14c43e087cb00e618ec5408a7b01661b345338b8501e6033c371868f0d2219fc34489e2816714c412480ef0e7e1d2c5a981d1007a2d3c1258a830ab635cc15387351f1237043e487c10f9618ec1238d5f111e35ec6458db910de02cc12480ef0a622a0c12584c714f62a043dc87c90f821f2c31d805301e609bc1b48a53025a01840de8a6314ca034418588bd12de01e41e586e90b52313433f83730822310c2ff87b0816702cc4438203095200fc1a1818d07ba01440cd89a10d0218140ec82148d6f294452b887113f203cc5338a631abe0314067888f19b233b437180bb109a1a3c34886930d2a0b8c00481fd051e21a42018ad715ce36e4508886f1076073c3d58d7303ca02cc4aa8ef28d132b7456b87b081670a9c0058d5f111e35ec6458db90bb63a3405e8fb700e63c2406280cf19b20bac67685e10166213416c8e79033a0bb4444855f1d02182426a8ac90d0b3b7c35f45ff8d961eac2be43dd9506131c125824907ba0f5c4b7453181de1d2c5a9843d087622f2297c86514ca294a248c83b0d110676298844316f904ce381874081df034c06880ef09262d4c5678aed16dd03be06880d300e604cc1208673033a033c0398009018a0bdc3ec863b0bda06cc2b985bb16da263c4c2841101de0f243f98abf0d6e206c10340ef95c206cc1c389e50d8a206c11d820701de294a208c4a90bfd0676004868f0d221a4c34a867f15c230fc3798a6314ba21a429f8ae703ca1e4c3d584b718860c9c30a898d0822067429788ce80132bcc3fc8a81001104ce0398b1316361a1409984690de504ce3428491147a03440698b1f16a619cc58d8b130f8e1f3c06780c50fb201cc31d81b30ae616ec4c280ef0d6e05a447c89030396264c09989f313ee107a379cae1107e2b8c1c346b795c220fc2f689e50dca0f2424080f50cfe1ea4360468581a2034c58f8b530ce62c6c58982f70fb212a453285ff14ba11a43d88ad715ce1fac41d84b70f561b2c3b285ec8bff0314125863b048e2e942dd807913f6))))) (q (q (q (ReplayFast.packedGroup 6 0x136404c805709b900ae1e88c4c804f2c7c57688d7159a13f42c2846b14fe1f243dc8827090e0cb200ec03d1b5617640628cd90592150c05d8db70bb6033c4268ced113a1c9c49282d905da110c2ad8ec900e6119c7b48b4d1eae286c0e98b0f1abe0bac541873501de35cc1218407189222fc5c480911da60064618822f1f6e2bb456688d7163e2c3c54182f70632131c5a6863b1416211414983cb06c6313427e88270f820c5c49489ad0ec500662ad8f570e721e247848acd0581005e00180050042007402c855b1d9200f46d580c519b20b242a180bb1b6e033c44e872701a603442498f890ce617642ed8b4d00e618ec57c81a11f6e017400b863b169a031406780d101a619cc001802100ba180c3fb80050496092406d8bb9090205bc029809d0b5203d409686d7064a18fc2e3826e802f073c0e986d505d60a640f485a709922df416c80e7117e0bb4048860708b2107430881ef043a085a001c059019e03440698673018a2d3412582490c76005c0e6801900ba2be403380030cfe073c36a8077161d006602c8017039a000c06880d30ce6033c24980c5169a00f4039824b049218ec123802b008e0184123863b0492092c039803d169a031406980d1019e016400b81cd0056011c0018673092613640fb84dd00be021445e80270112020400c8097042a04b401b8681141e010c33f4061842604b403088bd004e020401b8681141e010c33f405d8c061fdc0598af90f0a17a4360879b0f4217dc4d689ab0f32014c434805b05260c6417b884500b901de26382b880cf10444c6405d86c2131c508405b8aaa0f2435081c102d5011e5a78221008e016c100853080b7016c3594047800601240ec883f13c6044c023402b969e016400b81cd000603440698673019e124c0628b4d007a01cc1258249048e2bec576805d0442016c3598c7700ce1acc63b883f053a12a4015406783b2011a02ecafb039a000c06780d1169a092c124863b042604b403088bd004e020401b8b0f0cfe1a04021404780ba074c02383ba80bb132c0dc405b8696137c02f8af7012e07c404c8057810e0212024ca19143619fc023c4b70bf210da021ca1914362e5c36f8319091500de5418049006d005e2ad8ec9007a36ac0628cd90592150c05d8db7019e33b444e872700e60344069867308ce124c7c48f690bb2176c5a68f570492091c00b81db10ae015c57d8af315da2be47db8b4f1b82019c23c89251dbe259c0218047028607e416c84fb0a0239e4089805f05da222445e802700f2016c5918f090c162df42fd85c480b733641648543017636dc44e872705b239e444485d90bb60bb476484671eae18ec11e82eb0b8a2df424a8f0913420f441eb897b11a631344b985c706da07ac5dd89c080af092402e804300ae016c7db8b1f00ee212a02dc55b1d9200f46d585d9018a33641648543017636dc2ed80cf19da2274393807301a2034c33981db00b617ec2d382d905da215c14c898d03d22df445f8e8d1d3217d4203880d083a18442498f89043a0344069867300b60a64746803d1b56031466c82c90a8602ec6db80cf109a33b444e87270c7601cc0ed85fb0b4e0b6442b898d03d22df445f8e991ae6017402b80430bde156c764846709263e247b48b4d1eae092420e861103de085c1088edf09ca3bac78082e7188a274c7848b2312f6234c116818714ce1c82116cdc1169e156c7648dab1abe1cd46248b89045a3b4c7848739137d08f63ee8a67005e27ba10bc0cf01a22d3412582490c761fdc3018767198a1d8c0c684c700c2009c4b741ef9eae0f5c10b41e9818a033c67685fb109a336401e8dab00e617146e0816f03a6357c64c405d81a2034c339805b05323a3401e8857002e156c7648dab018a33641648543017636dc067889d0e4e124c7c485d90bb601cc7ab863b048e07bc06880d30ce60a647468073131a00f442b81db0ab63b246d580c519b20b242a180bb1b6e033c4268ced113a1c9c2498f891ed217642ed8b4d0496092431d82470fee180c059816f1436074c5878a0b1abe0bac2638a8114f632642d38b7d05b222fc1768e990bea2034203841d0c2206847db805d0f962c4c0f4405d843a1d8c137805d108a3b242338f5706ba1b4c1eb84091e12125473c8143054a02fa0f7cb4f1b8211e44928edf028607d416c8e7909c20bb42af88891f6e181c74c84071d5e183c20e8eeb1e020b9c62289d3061a3c2477e89a1164625ec4698ee712e63b4c0f784d505d61fc210ecf571342085e7848edf196507a6229878a83432c7c03b416f8c76033c30187f701660344062824b0492073c25b84810fb603d44d585bb0aaa2c3c263818d0d160176030802680b700f442b8ec91b56031466c82c90a8602ec6db80cf19da22743938db300e60344069867308ce124c7c48f690bb2176c7ab863b048e068473c847b02de087411e805d00ae016c5a78dbf105e1fdc0db86d71b920fd42fd8ddf0f961d542e282d907e63edc5be88891e1212520b7c12d03b6033c01e8073049218ec1238327007a36ac2ec80c519b20b242a180bb1b6e176c067884d19da227439382470c7601cc06980d1092619cc0d08e7908f604b442b81db002e3e245a68f57049609242f7804311fa1fdc0db86d50dae35cc2fd85a705b2222425084a914ce357c39a82431d023a6c56485f508b2) (q (ReplayFast.packedGroup 6 0xaa018cb53006e0d2c34c8788804b009458f80310f922ae2018c025163e2d340188025008e37040d04047804e2d3453387351abe3a342af8d73054e002c0628cd9059222746dc85db1cf2033c67685fb1b6a2dc423d8609004a2c7c2f082d911123a647578459109a3e24001819d1d021354211855b0c22168439a80cf19da031466c8f69088601cc39b8f571e1232ec2e88f010c56274c4628f711f0214cc20b82e118d614747bf8f6d1eba257477e8cbd186231246d582dc8063000c01881250d4900c617b80d315da01cc50d8003117a2b3420983870dca0d2c09b882705ae282a012c2f700e6011c06780251f6e2d4c5a681dd0006092431d8247018a3b7c024827907e20e2c28d85211122162446e8329104e00c419b81cd06da2074547822505461a5c5d240498fb21b2c4268e79169a3da439b80e301b63d5c764855b03a6168457085ed1abe3c2435187351b8207fa023c073004e35cc153800b019e33b4075889d1b72176c2af8e791f123a340018dab0e4e11ec30480c50db217ec764855b0b42101c784803d9f6e3d5c2d382d911123a64757841d0c22174462289d31e023b7c7754037824a1a92012c0cf109a009c2548fb71cf201cc6b982a70016286c7b48f890e6e038c06f80db00063d5c67680eb113a36e42ed803709522d4c0398b4d1436000c125824704f22bec0128b53000612f41c582ae804b278c08986cb026e1b2433a8193161e282c18e8507098e21140128a4706c500de764855b03a6052c1c380c51abe0bac6c386cb19b2168476f8db50b4e090c7848b7105b222fc23d860a804f000c013402b80022a12013c2b11699007e1d3874c803b014c09688c280371fdc662400380062d4c58f841280330c6425f84f10ad1005e011801f021619b42654003807a092c12380030032141c5c787dd0032091c1258073007a2d34001801d01a2034c33980cf09260314124863b002e006c344867f0ff21fcc350898500b50066123824b00e600f45a68003003a03440698673019e124c06282490c76005c00c8027003619fc02486a10472261402382470c76092c039803d169a031406880d30ce6000c12480cf0926005c01381dd0036286431f8591009208e400f805f00c622f401b80010055011e0fb84d908ee1fdc3c287991356016a015c1b70445006e00e8023003607741c3811300560e1c36181dd097a136441f89e508ee18fc40d81b7156d00ae0fb8b6b08f201ac0218b4f039e2be410140278046007c085866d032500762548a6709350066011801f0fba042c33684ca802f077406e8691002e1fdc5a784770216086c26c81f6802f120402980f500ca18fc2dd84c709361eec3de84a914ad000e01e8dab018a33641648543017636dc067884d19da2274393807301a2034c339846709263e247b485d90bb62d347ab863b00b23b242ad8003000a005c5a78dc10886249416c82ed00321a4402b801d0f661f1c61185bb157235cc39a8d5f0b32043c7db8243189239e47518047117e3a0c29c88190c0e2b246408f09080e158200ec63b018a033c00280570d22036c01e8dab19b20b242a180bb1b6e2134676889d0e4e249416c80210ab601cc2338f691eae12045cb80f501f235cc2fd863f0b76361c6af87bd15723edc16080470e723c2200cc03d1b5617640628cd90592150c05d8db70bb6033c4268ced113a1c9c00b8b4f1b82249416c82ed0886000c002802100b2156c764807301a2034c339846709263e247b48b4d1eae092c1248247003204b401b82210432087c0248043039e074c09b81391abe0e1c6b98d8714ca06746248e79117e3a0429c801d0aa63a6c5648381103217d422c8c811e12158200ec137070e299425481d3025a110c2ad801d035e3edc0dd84e711ae2b344ef831905ee209c19b89870b8e0f2c0f5401d8bb20b242a180bb1b6e176c44e872705b20bb4077840708ce3d5c0e981370272357c1c38d731b0e29940ce8c49117e2e24618809110b9006601e8dab0bb2031466c82c90a8602ec6db85db019e22743938017169e370449282d905da000c002802100b2156c76480d301a2124c7c48673169a01cc31d801d039e12dc19e85e900320a645cb802713521fe436f402795ce1f143d987c70fe61a8427b8510803303bc00c8027080e1f74227882d1f6e121c73c899106320bdc4448edf066a0244307808d083a07bc1494019807a36ac0628cd90592150c05d8db7019e22743938017169e370449282d908860bac2e28b7d117e0164001800501a2034c33984931f12008400e81cf0bd217e419e84b70bb2176c176855b1d922d34039863b1d1a03bc0488e99080e10743088019004e3edc0f7802b16da1ecc3f087bd016600240a3402b804239e418c82f705263a04046802b0379006601e8dab0bb2031466c82c90a8602ec6db85db019e2134676889d0e4e249416c82ed01de101c22182eb0b8a2df445f8091169a1cd46af855b00e6119c7b48f57161e131c6b98c4900322e246188ed305ee08bc3458fb70f821f1c57684fc80af1a4406d87c10f721c2c2404047804200f46d585d9018a33641648543017636dc2ed889d0e4e0bb407784070ab62d340398f571cf20c6417b88890122107430881ef0526023476f8eeb1e020b9c62289d31e120f4462640438bd21b0201bc0cf01a2092410a8213012e) (ReplayFast.packedGroup 6 0x2bec30a81fe8063073c25b81db0bf217a40218031044200f40b387c10f661fe442c86a1090e030c4c2898f079201141ec834b0cea0494089838700d206bc2548556808b1a6402d88f906d20dda01ecced01d6150c05d800b113a36e42ed886f006239e423d85e90bf2076c25b8f090ab63b245cb84811d1a014c374855f05ee0ac43048f89080e00f434c88db008900f601e88db1236206c02e8b1f15722a143dc806680bb2d3c5a9834b0cea041201ec3e7132229fc416857311ae0bac01e405b971a229c4f284a90311011617b84bd15c22b3406081f716a624d4031834a806317a4412898b0dba245c46d8698803b12a424c8b24803700740228025000601cc125863b048e034c06880c5019e06dc3fb8603003600c457c86f5096e29cc4d5805d10b22be425e8699159a16d41a5805b17a9017602e806b0dea12dc358808710b21fdc0ea82290dae09b4185834b04420f9c4c8857312a603d433085ef00be15ea035c0b30396210440d8935067a250c07a85bb0faa1554024405f822607e202ec603096e29cc4d587f7016603c42d4806701e6073c3de87d50fc210dc3d08b5f14f6297452d404990d22792018c7f7090228ac25e8699159a1be45a985b500b60d2c2bf810480370114067800311b6235c2768b530bfa016c039869911aa1fdc06281b7004a092c124863b048e081c00d88db0006235c5a985fd019e1fdc02280250496092431d853d020604b402e863b0492092c0678c0d0006236c46b8b530bfa00c4022853d0206017c49689ab025a01ac0248a290fee180c05986e3146201e4434805480d701cc411869901a2092c5c6858f0afe0dcc45e830b05aa122c5a6405f825a0124122405d8902014c015401b80ba014c46188d50fee06dc0c6801b02da24b4337880b00d62ed202ec8d5090212444c68823107e286414e86d7095228445c681cb031628bc51f405b825a082c081402b80562d3202acb130fc205aa024cc9515b100c646d800311ae2d4c2fe8603010226a42f2401d808a015400185cd020604b41258bd5003a000c06980311179007600185cd008a015400e89a10fee040c096824b049218ec0678245031a193a00ec04900aa000c2e680450496092431d80cf020604b400e883b1022063412289ad0db22c7c2258a04803b011402a80cf169a000c2e68103025a1fdc30185a50452031402480250496092431d8247096e12045398053003a063435881af00be24b413782f71082131402d80f301d216a440581cf0246198a02dc5cd03961b9c2de85ef0db22c7c22588eb07420f9c27a81f501520faa024c0550006173402280250c76286406787f70c06040c2d289ed00b6031425b84810166331435889ab05ee155402e87f70b9a1b642ff8b1f0092199a02ec1cf01ea19744c883e70716112c58f8b5280b7180c3fb805a80ab033c02a8025096e1ac4043805d000617340228b1f08962812046c7f70c061212043c4b70cf1020601280cf044d01560028a191076020402e80030b9a01141258249048e0154291891080ab2c7c04384c7163e1fa41208b4d101e12f424b81b900a9021e3f48241142612f424b812d00aa2e040d740819076286402e80030b9a011412582490c762634508812d0efa1de45a684c704de1d8c4d689a1163e112c502406193420b4a02fc18d1421017600186d880b719e44d0812f0d5d011606280cf008a1dd43bb87510eaa1ee43e08025000618ec36c80610a7a0c944c68066808b01cc31d80250f821ee402d805d018a033c3a88061064a019c03586931046000c3a9805f16ca00143aa88db055e2d4c2fe8699181a1cfc6d5860301663c242ad8ec91f6e1f2c0408edf010e3a342ec80c519b20b242a180bb1b6e176c067889d0e4e36fc039824b048e12a45338a65008a0bac73c8f89014a171423d82d90c1222242038e991d5e02d426a8e8116fa117c6018dd4810f05ac03c89e48103002450c898d107e21a43b481e480f3289c51481770f6226ac49940618c7600943e080cf018a1ee403c863b000600943e087530ea2033c062805f0e7e1d545a982470002206c45e8081135a018402b8481067a073c029831703b617a436084bd05a21dac3d183d910a2018c0fb40818c0629cc3ed84b7067a20cc49c407992261bd403340778ca2192c244406b8b7603a43714067896e120407485ba80c72114080846480c320cc4a08a2b097a1be420f405f8c0615b422089a90b5e20f44a083251271017600180c50b41016e3aa80030db1012e36a8a1b141500960128b4f0c061fdc57c871f0f9601cc31d80090096033c059404b969e1b542d187970f3a21a40b0402b897e09ba012cb4d004a000c039824b049200ac50d884315060bc45068a1116a604b409b8afb018213b425e839913c6277c54981d30952209c06983cd06960f64025832f170e19d202cc7f70ec1012658f87c90e061c14226402b8496000c643800300e61c0429e824b04921dcc01388bd15da00ac11b40478a2a270a012c0250006092c069804701a600940398003049609242b788bd00562c7c209404796a6009c159810480630c7c466402b8ade2c7c17b8acd069606fc15a882711ae1b9445c84a914ce2d3433d8270804f17cc5a94025800601cc50d8b4d004a034c0188027004a2d340018b1f006e22f40238b1f0e0a00aa023c11d10ce))) (q (ReplayFast.packedGroup 6 0x2de05b80bd034d092e1c583f10c3109262af860c848f110c58041d79b56075a121c51f0a322d7211ec3db1e1108e63818a52809301246d5872680631f640184153884e054a11ac9a905a508be4c883f1123108b612f87f70499089e3fb8a96844b2c645408a7c8447262c597410b8932042a0f8c60d03e2191c74a422186c62ef41af421f8c3e20b20f2c53f03c9087658f8574837306e42018d7300d1086e06782890499039e0738b4c8433146c290881c83ff073c33f8c2a83af32bc58081d7088607fa028cb4d00a20a24032421799da2134172421586561cd2055c1410155084e56688d711490846570891a834f22143ee81a6841b1f1c3e58550841726843b1420380060962100c1c110dd07fe6df832a83fb24fc29f84530e5615f20a1cc71028507e64128ae10fc61b3a052c5d90149062e00581c10bb621bc0c540eb81d607f20f8ceb1083907be758842283d73ac422c406d917e01b20f4c8bf1d35078e444806c83b3378416c41d79bc2318205dc0bb1b6d070605d8db8801702ec00541bf9056170a0dec82b1b6906e616482f2836b0b242a1401f874a007a08ec141023900f601e8b4c82a70be416540758ef601d2080c1530201043646f810c8357102c35841a9885e2e7a060caed01810686144854c80230bec00841778eae2a9a09fc17716a5049e09f812682432394090408187fa0202004cb1b0011067643182de8337235435e406191c201820c6c9a111c225ca072c69701c902962ed80a483172aec13f40a5814a09fa0c4c871031103ae0758542831316bc19d418782a21aaa024cb4f1b7e157402440438f22010a0c0c8410cb505de58f87c282df09441f1416d84c2093a093c127093905ae13584c7169a06a45d0842c82d3120c0e5416794c215920b2c1410156000c05c414b8c6a08d20a3c8d5087d04060808119087a15fa0a1c735169904960968127024a2f4c5a74139864a1b4209bc8f316a504d631e862d049904be009800d063e0a42095c4bb03d5048e0e48035070904863ac8bf0823f28540f1411d85121702087cacd0e11043658e818082170bfc246410385f2055c16540ef8816033c1c583e8810f1f540b4808681db1ba406183e281cf249c13740cb9d1a157c30440b582821dfa052c727157502761308c6e813321fc0664097928a2182048c9910735006e00d8b4c810f1f543f08b5e810721045a0408184d2129c2c440798872035a036c5f50c0e191c74c406b836e195a034c2c90551019e3ec85ed15c20f0a031c8211432066a02fc8d3129501766bd8c8a80b712dc1e340578eaa0952026c6cb02ca1eac3d3886913c501266e68de2806f0c0c2b1402981b200a2018c5ed0cc900ae5c28963010500a606d8bfa804b35cc5a68d5f0c65008e33f881080431aa4434401b823e06d40d7400380362d3c001824b04922d34018802116a60d5429186bb0b6a075c44183951179008601b8b1f05ee00c45a684bf00362d3c0958003049609240148025005626b425f8023004215a2015c03d15da0ea429e40258492092c00d8b4f169a00c4095802b097e00a458f80cf004a18ec02487c115da13f2024c0530ec61204302800511f900f65a7812b00521aec106804d024100de06780310036009412582490c7626a401b87c1172e00141914037963e00dc00d8b4f0062000c29e403795da2b3456040318062000c36c88d70062000c01e80370db22bb427e40378006015c018805f0a0e006c5a7805b0db200f40628b4d004a01cc31d82470f722a9401b88bd05ee2bb40048001079e017415d85bb05ae12dc3498695083e28644a781790091017e02d80310006015c36c8aed007a00240628b4d00362d3c31d824709de130c25e8ac3158e1ee417b8037117a00041d7805d057616ec16b868f051e10643d8405d8b26164400b836b057603b202dc0310006034c5a6801b169e092c18f86750209015e01e82dd00061b6401840458a562d4a01ec03100062c7c36c4031969a3b24018803d004a03740d5855b00e6119c7b4801b1b822d3c0018f570c7625ec4c58f091cf203140678cd919da015c16486910a8602ec005889d1b72176c437847b008a0b242a180bb001603740d58ced113a36e42ed847b0ab6119c7b487bd0fba1f6455c8d5f124a35cc7db873505620b641218edf1f123242022c5bb184603d40868d5f05d61b8c6c3806d0f8e0b6455c8d7311123edc0ce8edf0c160ac47c4403d808a00c406e863b0bda2f6c2f180c5019e015c4d1803c808b00c406e80250c7603140678c110f661a444da8480807b006c6e08dab169e110c06280cf00621a4466c82c9004a03746768543113a249405d8db710de0b6401e85d90bba0bb400185a11e1201cc2ad8ec908ce3da45a68f571f6e3b7c0228b97069a1f1c06585fb1cf217141588b7d0c81011600d8b4f00e600c406280cf00063b7c7db8dc11b56110c3488cd90592150c44e8925017636dc43782d9007a17642ee82ed0b423c242ad8ec9169a3d5c7468e990bea101c30785d10abe0ac47578f890ce100f644488bf1cf22df41e082eb0b8900c60678025067a01cc5a6801b1b822d3c001824b049218ec12380d3018a1684784803101c2310c01e84bd0d322b3446d80c1085500f64118a19109a156c76484671ed23d5c5158b55114e236c46b81351abe3edc2768edf0e6a) (q (ReplayFast.packedGroup 6 0x4be068812e863f0e941d3864d063d075e6d58b4d19b206d46b9805d1b66085c0eb43bf869a14221dbc2f70932082421984b0875f11b448d43ad8b221a72075c0eb16990d8e1b1885487530be43764143969a06d46b9805d028637ac055863080b7165c02d43a186be2d421c9c6d515f20e1650d8a830f050e065a687351ae6357c6f580ab19110d7e6b98b4d06bd075e0eb873482d705ac40842f38c462a6211bcb5315da2b3446b8236858f235c56682f2850f1094143419d92be156a02cc73f0f1e1b5402c41798c460e6a0b8c17902e2107a0c7ccb9058d04e6089818e80c72094570898b0bda29940ce806313ba1c543628c7f0b32164c09c868286e7188c30f86fc860b081c182436d8e0a219c529429991820a621b4c26106d10dae05e80b8855309840a082a8840b08146df436980062c9a1a8c35108350d9636a8b4d108e2d3a1b1c425117905de361817686bf085c10a4099917a02621aec61f0fba308a0afc28102bd05de37d817686a305042db816d04be1efa1a2c6911935079e06988bd0696079a19ac8bd07a6079a132c25b04c901ae5a7819d066a01aa17ac2d505ea0d8a1a1c14105ee013c069876c86771b4c312433790061b8413a8336863b0b0c22a421f8c3e0c7410f43378bde1c9219ac91304510cbe31083be837f1c140df407380e602e211fc23f041d09f661181ce84af37546eb855904ae1e9413e432d903a0afa081c4270205055610d815517590cae40e84d6865302ec0054327819e102c2074323880a0f8a18ec6e918090c5e0b984b684cb099440e430d963a0e4c1f9424b819e092a10bccd9042d0c2e60481ce85f71f9429f415f82be034c12642f3867a0d12178c3ab0fad079622981e4812b188c04a42a79ebe0a9a104c26104110bbe06880d30759028605080c5109d01165a988e9163a0112165cb5b1f120b2a175c9a1152d07fe3668a6703fd05ce4d088d302e508963fd89a504490b967c4853285bf239c2a5415982ae056452942dd969e2be41b2880685b31fd43fd8b5e85a716bc0d042d1895a13ca166c9f90ded06b625f81ac846b210c11a405d8e6a0172075c73501d50b2e1378f8105c214cc12342c984e20b8214ecf5d05390b0677e82ee8573100431742a788023dca151c8c50c5d0a764628f7285333bb478142919dd6184a005c00b0bb50a367da864284ef3ed42e742719f6a2b7a137cfb70c85091e7db8ade807b12fc01e4037916e00da120c6210539020e04181ca837f2fbc151400d801a327a0dec745052106e60b781be835305240d44011801a00420b7c1b9037901c65a78af900e102860b782410c5a2c8c3ec80a10a8909063358b4e82df19ac5a780c505ee05ba075c0eb191505be1fc81330fee00c432d816f108218d211dca5d14f631e2117c25f04dd08ae203861081430b34050409585ee134a030c06116a5024e04a8092814f06d46bd827705ca029c123421195c220fc33f822a83db208c48b403786a2131c1468a510ad600da0b4c86914f62962033cb530e96019a038c0710cfa07b208fca7b14ba047a050c9510141042e0a2810a8213127c26b40ed96460fca018c61f006101866518b2c806317b4030898b00620a640768b4f0e7e01c419e8af90dd6073c40f816916a606dc0ce8c3f0e7204220b4cad311ae248a07bc003017103b633587d900c2262c01885eb0ae609c4350866f0cd2120c61f81cf067a20ec49c893311b612d2038cb4f15f216ca033cb1f0481018603082bd16a501860d98071054e018414c806715c217b417b80ed10362354108822f067a03dc0d5800307c503b657c806702661f640e5888500060b041cc86f501da255a084c61f15f21cfc14c800305820e5c1ca83990dea05a41cb81d10b520d2c4c081090a1505a60e58169045101c630f8070814f1cd4638407180e20a641538061113e22b405386df005216bc11d84831885029e00182f708162cfc0534071969e01c41cb839507320ae45a78395072e000c0b442b9854e2b8451587d9053217b4030805300060a0443f825901da0ae4131826c857321fc1408ae1039e26f419488270246171c2b840ed85ee03b20b4c2ad0245029e57087d90bda029c136840b05ee000c2598c05045e22bc2f8881b01d205a2038c2f70fb20a642f6806105720b2436f8ae105ee17b43ec8b67000609b460588af058203a403884b513790b264d6866f07ce153c59c42c185ee17b43ec8b67000609b41cd85471816030c4d6865f115e19a40748933107621040b481ce85730bdc0308bac85431bbc15042a78c3e0a643ec82a716a61d2c58f87d301e20a8a159c7c90f962942153c06105ee03d600184d280c303d4313829901ea0a9c39f875b01e2081c420806081eb20641598b4f0bda03c431687d90dfe01c43358a8a80e303d403842b38fb218b415980e9169e17b4545866a85672c8c14c862d0fb21f4c3a38749165627e44c442a98502000c12c42a78e8e1c0c3ad42479b92091a151c70307410a8628781ce83df32040f7429d92fe21940c642998006097c0a084ae85232b3c1db416b941604b40b540c987e20bdc064428f876609220f8ce8103e109b607b826c84770d3411d42718366195a10ec21d16a507c60f481f0806303dc07a803080e301c461e82a084df1fdc65f426d81ea198a0d3c46f08ea039a05ec0031bd5) (ReplayFast.packedGroup 6 0x29a450d84b713060aac44a80f30b1903360538b76818f1d14567882911910256031884d19da33640da80eb0382357c0b7800b1bd62aec17682e3000202042338f5707160fc40248f091cf2078c2af82f713323b7c097840d019a035c0668001071628144d680a715f22a0c04a80c71699035e7468b4d0282050c0e38f69097e19cc281827909f213fc5e8845d0486207408440cd80020fc41c58e790736281417b812f1dbe157c4268ced19b206d407581c11abe05bc0058deb15760bb40f182e308ce3d5c02480a71e1203347468b37169a0e0461881430d8e07bc1f1819d1ed20e4433980d71179033631189ad05ee180c1f88359068e0d5c5a68c4d057622f40ea8125076a0b4c07340c7862a0d4204ac0950689029e5a78b4d015501a62e8812680c33d5c23382a316b609bc20b824705c101767ab8467056d012618089d6805b112422b82ae804f05041408bdc800300044698b4d0282086c0008027005a2d3c31089a10c060b7412f8bdc807f156c1f6402d8c420d0c17b8b53028225ec2f680cd0bae097406883db07a209d413482670bce304401f802d09460124596402d92f6084461f8ae10059012633b8219067100b6254879507ed009e5a6800112f617b456988df0f1a185c48e8321021a2d3c1408ad3028225ec2f680cd026a175c1338275007e226444d8c110262073c20183f6800301a401380c701fe2d4c021802d00020e6446a832509d207441d6809101a226041e2402d83a605ec57081ff0c3a0b92000c027052e33640da8d7300ba07040058deb00d200b473c83b10abe156c7848ec91dbe2ddc7468609013601240348027018e03fc5a98b4d000101260248abb166e183438389d3061e3a3473c80ff16a60bdc2af855b1e1235cc5a68ec919b2055410b81430d8e2fb4773895f08ce0ae413782e1048e105c64e8f69110210941cb839503ce0f52013cb4d00d203fc5a7802d00c2156c7648deb19b235cc02e81b50316080455d8b4d1b8201a417b80ff16a62d3c0aa8ced109a029c036802d1cf207c411582811e123d5c2e88edf0e0e274c013406196a60a0417b81410686128c12985d704ba01840688269030a086433b833281ff0bdc03480ff018e04a207fcb4f01fd04a614d8aed11ae1f9c2f686f500860524215862309d2165c420817d073903fe0558b4c80030504156817f082a15044c88623000203fa093c70713a609f2013cb5300c609f40138f6880d32d3403489af01562d3a034cb4d02da3b242ad8b4d03f23b7c6b98cd91abe01a402e81b503821cd41f5800b1bd62aec1768b770196026c746855f1e120e040a181e918ce09245f687071dce274c187895f024e04a20fccb4d01562d3a0b6c1410435049e784855b1d92157c7468cd91ae6357c0348b4d0e6a050c6338bed1dce257c02e81b503820fac0058deb15760bb4065809b03d2092438389d3061e050423381f9057230c42e98307054e10447b4812703ce05b2094c55b1d923d5c031846705460a7461884170ba610b41838128880712a42518be688032d4c0fd8b6302d905ee06381d315c21a9c274874305ca05ea165cf5708ce0b2a164cc9d0c6e119c1644117822e28921aac97b07f612ca17ec47d0b290b2e151829d05930a3420b82c885232d4c58a8ae909dd09f67ab8467059505fe25185d702820ab40c2871105fa2a520bec3fb0cb50526021827c8253101c7bf40ff875a072a013cb4f05ee148c12980d101a619cc01383550252052407f8883079a32fc12a831902fe05f419841c7966e1b1c0f782910ba218ac2ad81c685cb1f9c61142b78e5a3dfc31b82e5056d09b61368480833b0a644e98b5b082e07ac77385d10c56100417084031efe0674396423994ca08e20bdc7e70d9a05ea15bc40308020ada208c41105ca1004170840308ce3dfa13ec7e7053609f2216c40108060b82211cb0d005d107658e862112f614d432944199efe10621fecedf03d504ae145851f081204aa1eac07902450e3e17b882d0dd20fec1f342cb8c560b2a1a9c2f70c060e5c1ca83db07aa21fc2dc824d045a0a2c1058265071d09ce0f4860d0e0e274c1878c6717da3b9c4af8c9d0c6e09bc13982e08483234c4d0897b0c4219e40db808f0b9612da015c7f7005508e61b6886504720902051cb4d1ae6028a150cc9d0c6e09bc15b8273848e119c20b40a38e6a028a0bdc17b0541071e383826f13a60b845ad8417048d07160e281c706a505ce06e80e302e5011e1fe8273008d106e0a48bd480bb06d402e8b4c85cb3e0c17244199f0614da13bcf8104ed105e7c082e488233d7c7b644079eba19220f4ce8303d1100e7c48c6c84df3e24137428d9f120a32200cf890a750a463e8829083d707ac14843ed83d618420b7c16f16e10fae6388b7087c7320476a43178d220c5a01ec03d16990ebe42f83ae80e701cc05542f185e22d4a02ccaf900b106b60d68b4c842b08545a6400d801e003209cc0010baa04e445e43cf91a62cfa1e5cae10eb90f1e21882b0878725ec469862d1822254a1d4c3ab0a2d06c646b8acd163e22e203bc33d15c228ac03b81b0816f02dc19243a796a62b0c57284ee828b05140018ad086a70d4c4ba897285371d143c7829a85fb0bf42a0434d96a62b3446b8189069a0bc2179cb4d028209844d4876f05e60d12191c2f707da0c8a1d2c9f10751)))) (q (q (ReplayFast.packedGroup 6 0x187c01387f70716000415283f10a0e180c001831509a60fa41f2820b0c9e1024263807f0da62dca02ec06b00ba157c746801d07160004152850719b2009c30181b51b5602ec676884d01d61c9c1948deb04c21b6c18a8abb04fe009403d806d07663d5c5a683810b7216dc633862304be0a2c0f783fd00fe3b7c01b82e704fa274c78483d704162434327406b803a01ac00e806880d72d3401387f70c06187c3aa8af907160fc4001816509a60fa447483a280d300041c582a507e2141c013860315f22b3446b841d07ce134c4cc89ad0c4601fc4998379169a02ac2db825f03420e8c3b1857915621b4c07980f107b901765bb8026803b33640da80011b5602ec676884d01d61c9c01383291d92156c00e821d154237ac7848abb04fe00940368edf16ee026c746855f051e1c1c4e9830f0592257c7738bed0702319a02cc9d312be0c3c164401d8ab63b2466c884d19da00046d58d5f0372009c30181b5017603ac3938329054a016476f8b771d1a157c02e801d16461fdc7848b4d004a32640ec82ed01960a3c04d804304e604440518b33017a0dac1308141088a132c1fa832304b206ec11f401d80b23b7c0138b7700ba157c746855b1d9233640da80011b5602ec676884d01d61c9c1948deb04c22aec13f802500da0a3c04d8707169a0e040a085b918ce09cc11e8bed0802007202ec55f1d1a156c7648cd9036a00046d580bb19da21340758727004e119c19481b1163a2ac46f58f0904c22aec13f802500da0a3c04d870713a60c3c3158b4d070202ac0a085b918ce063c3118bed1dce257c64e8411082e0c1c21685d31efe30c4396898b058e0cdc7ab40598ab63b2466c81b5000236ac05d8ced109a03ac39380270652157c02e8edf16ee3a340348173065e090473c8deb00b211ec55d802517da1824147859b1dce026c38d830f05420b042e98381186101a62af855b1d9233644268ced000236ac6af81b9036a02ec075872706523c245a6802519320764176806d051e026c38389d3061e0a844af8ee717da1b1c6338e790702028c532836d06d601aa02ec55f0ab63b2466c8027036a00046d580bb19da2134075872708ce0ca40d88acd11ae37ac20e8261157609fc0128f0900da3b7c5bb809b1d1a0a3c38389d3061e18ac1c08c6717da3b9c4af8c9d0822017418387250ba617bc1118c3080cf009c0bb81210312072c42d82fc80572c8c015401d9eae3b9c173801c80c3009c000813b19b206d46d580bb19da213407587271576119c14782730e0e274c187862b04de0b841238417193a257c7738bed0d8e39e41e084d10d2a29ec46883a080b300046768cd9109a00941c08c66807b108c013817714ce048421a85970d22308c3f2870f0e321c5c4458a57070e1ffc54083c901e6018c0cb8580806f1c1c2ad403185ee02f42694027804e2d3c5a680f6804f2d3c5a680aa8037047c17d40018002009c591801b00622be4313813300422d3414489f9006e1c141038083108227444e4816b0d3e09ac0d3840b068100de0008027164600c43ec865880632d3c00d80731699006e000802700360084033824b00890086313813313f22c8c33c8059060a12dc47388148037019c0138045049600040138b2300361d1c3a483f2803b1c6c030401b8002009c59189a10c5a006c02f809f148628bc4fc86c5132627b41c3401b8002009c00d87470e9227e4159401b8002009c591806707e20bdc11c89a100122d3c5a680450c5a050404f828100422c8c5a681410502006c04f804507160fc417b89f912a2264c55f801d000600dc040812d11220fa40d781cd08121014547851b045d0086528894d18f20cfc3828207031a020c448884112ea26ec01e8a1100622b9c01040678002009c316897b0015009e000802700cd01362c58c20801701a46068ae1001217b43ec85731822179c083800b096e1a54108867f009a177c4344069801217b43ec85731822179c08384890d2a08444a1886880873d5c1158068804f0004001802707e20e2c1cd40278002000c3ec85ed012a1cfc013804305ee102c1aa8b3f00e2024431488af182201da048c355000206dc2f680b880871cfc2f680030fb2187c02180590fee08a4053832511b6151c048825101d222ba013cb4d004d02e609983cb0395029e3fb861f15f21bd4136842a812b00040018b4d169e02e2013c001000602e2005cae103d90006013800b008a092c0004027814e002c5a68001008a009c0a081bd07161002013c0a7001626843018095169a25ac31080c7004e0b72063c25f0b6d025600080a7001626843138af90c42234c02f8ae107e61ebc3a086c5121628e44ee400b8016033c08e8b4c8017002c05389ae80c71a442d48894801700041f880a70716012400582f7025e260436d860315f20e2c50289ad0e8a0fc402482f7025e26041cd82c5169a018c1f8838b0736188c50289ad0fb6097c2db406396e620ec16b86ef117a050415685b1173d002e0058e7900c5002e0668e8d0abe33640da8ced109a03ac0e0800b1bd60ec43048001014e0e2c1f8804905ee04bc50289ad0736188c04a80c71ae6085c5a6840d1dbe26642338f571e12020439a814102860fac55d81c71ed212fc1c886730a0622f413c85bf09f213fc5e8845d0486060c19540c78d9a299c3f3860315f20ef447b891f018e) (q (ReplayFast.packedGroup 6 0x4ac152826100f202140a085b70b7226b43da8c1904be188c45e8233103a1d8c17a4069804e00943018af90846235c566806907160fc46558179135a011a034c025003a3da45a6802702422b3446b8177145601a2023c05d162a011a034ca6704c201e42db85b90c02079c12f8623027208c41c78481039616a44de4025804e180c57c806916a601c41308025044a18844d0873311d22c744ca86f1074e01ac4b940259e1200046768cd9109a357c03480711bd600940da8dab017603ac3938abb065209fc036826116a6009c301801d1ed2156c2098b15161a157c0418e8d07662d3439a80ab028221546df82550c46097c0598d730702319c0f7803f1dbe1c1c4e9830f010e098442a84bf084a04441b1833509960b544ff40878596257c77383e318620a0c412810f11a1020e013860315f20e4c42189a905e600ca034c069134200747b4802702e60a9404182610482021c5b98845169a05042dc812b0f6a30641eb83130659021e566841c80d3009c3018af9003a3da404387f70c3e00240db80b300d226b40d582510dd2089c5b986930cfe20ec4208a03096e172c0e580f318f208ec53188690e1a0792034c083169a00747b48069010b01e404283430695021e0348083054a00747b4802704c22d3425f8079028204ac2db85b9117a18043da8c1904be188c16a80850626207412880530441021623083df07ce0344069867309da11cc238841b06ce22f418882ce80d3156c76f80831d1a3c242af8cd91abe0b8c013801d1ed206d40008dab017633b442680eb0e4e119c19481b111ae01a46f586f51d92098455d827f004a032c147809b0e0e274c1878b4d0e6a01e405581410b72079c45e86011b7e1ed47ab8215056a0a8c1748b5118ce2fb4773895f053a105c2168f7f080e0c1c2e98d730505020e0138b76807b05dc58e82df0599007601e8027003a2d4c0bb8aa101060fc40404083807a2d4c00e80670abe00040138aa11e122b3403888d7052233640da8dab017633b442680eb0e4e37ac55d832904fe032c746855b1d9228ac76f809b00f61c1c4e9830f0592257c7738bed00fd02060408623030213a2040c02700022d4c2118acd1542235c57c82910c0601744d68a05081e034c130831e80b32fb43838ee700b101fe013800102ee37ac09080671d1a2d342118dab015636fc0eb835f0d8e319c73c8b511662095c267407b99b206d40008dab017633b442680eb0e4e2aec0eb828e807b00f400e803880c3009c252802d19b206d40008dab017633b442680eb0e4e2aec194827f004e04ec0db83bf0196156c04d8e8d0dfe157c0158f09094a002430f87dd08ce2cb40eb828f0e0e274c187862b04de0b841238417193a257c7738bed0d8e39e44c581f3040a018201cc027000204ec53387f70fba187c57c8003043e2d3403b850504c20504392811109462abc01c85ef063207340ca831c80ef0d7411883bb085623ec47f80b6807b007401e8063005f2d343108027044a2be446980730daa0e4c50d81d30d921ebc01781fd14f62c3c440842104660d4a017cb11005d01ce310897b105a009c0b98b4d039e0bac12f85b680c7009c0bb830c807b33640da80011b5602ec676884d01d61c9c6f58abb065209fc00e8f09007a00dc1f8838b09a60f9c31182ef03ae26b403680439dbe3d5c53380270c062be4233823112662ddc41d8e8d096e157c0e38e790b3a262c330890f12020dda01bcec91dbe33640da80011b5602ec676884d01d61c9c6f58abb065209fc0138b7701963a3478480371bd63c2476f802716ee3a3466c81b5000236ac05d8ced109a03ac3938abb065209fc0658063169a09840a085b9079a100201bc073072a0e5c66c81b5000236ac05d8ced109a03ac3938deb15760ca413f80cb1d1a156c7648261054a053404e860117ba0f4c5a681d705160a3c0218505006e06a2039cf0900920f84068829500c7156c66c81b5000236ac05d8ced109a03ac3938abb0086075c147405d804e05dc533812106ee29a4487890b120e072c4ac8063022e11a42284047804e2be43018a69084604844d383a90dee0aac49f894301e6059c16c8766807b009c00e81770c062be41308b4d015616dc0a085b904be188c034803d08462b3446b8b15156228ac1d1818f0aa21204096801b072a13ac26d403d8002098400e8b4d0b72034406986230b6e0a2c12f814101560a94033803d072a180427184eb07a600dc26d403d82820004130838f007a141408884a3088a312c3928aaf007202a404281cd01120b0c293845b07fd006e515838f07ce073c4c88c2301f203ec2d4801b116900de45981a503460d8200ec05d00e201745a980270c06098400e82250c4226843998b1d11d2265430d83a700d625ca00ecf0919b206d40008dab017633b442680eb0e4e37ac55d832904fe357c012806d04c200741f8805d08ce011c5a68d7307021cd4055814103d236fc01b805d16a6009c3018af90726210c4d482f3006500de746855f0686319c76f81ef03d600dc4e9830f059218ac14682e104e2105c5ad8f57094606442ad895f1dce0f8c141831f0a4a26642068a8e80e32d4c01386030fee187c004813f0fd22c7c3aa80b311e223bc56181bf010e0c22035cb4d12ea050412a825f0d0e1a4c0b489ca8067235c019871280bb0074035805d169a) (ReplayFast.packedGroup 6 0x2d3c02e836f13520efc6118c38802b000425c806b000e0e5404e400d8002055c310800d07160f6c0a984b900d6001c0e9801c801b000425c806b008a004c01388d312f6268400081570a0e0dfc4ec80d3001a0e7c0288a67002901160228013004e00040ab862100ce001c5338231003a034c24986990776308c13a805880d700040ab800d0926042a02cc36f00b2095200ec8d312f60e7c20a8c23169e05cc185401584621cc2009c06b002a004c00e8b4f0d19007603580d100022c1400e406b800201ac0e88493056101ae03581210012066c036860315da00041d581cb0dae154412f802a80db000400d406b969e000400d4067969a1522004cb4d00120004033859f0685019e00082b0806b001c127400d81a609840068035095e067c260406389720cf42158731061601d40ed89ad0632301408088bc80bb000408181d3000e0e5c1cc839506e60dbc1a48285082a211c04c8c2304ca0f4c07e833d057e078442280c1083d00265a6805d001202c405780ad041e018c00185b680c7017400480ad015e02c41078063095d0176000848f00ce018c18184ab0d720174218843b148a22f45a682610d56093c54c8b4f0c3e193c6568cc480d3210c400892b0da500260048b4c80c3096c4db805594420e0a004c001056200240338063000210c421d843d117a01541818001087610f445e800904b626dc510840507d1015612782590c3e09ec51083e500c10026031800100d22d3c5a68261001201ac158400980ce180c00584fb00c600041818027055e133421d843d015222f40fb81f5181608b412781130bde187c00480b3020e28ec02a895a80d7000421d843d117a0074127406989f6018c000851b09ea10ec21e88bd169a10541544067969a1522031c00102ae2d32022c0d9008901860008a4500c210541544061969e08b4662405181b6014202ec15d001e004c14f405b89320452022c8d312f6037c070830a804f000421381fa804328cc0b0806e8017009c000800b169a1ca4158400b8002009c01082f9169a002c013800100420be407a400b8562109c30f800b07f6000c1a1859f07c100863ec80210bda2b841e18483036603b2010c001169a009c158843d087600845a682a880432d3c022802080b3097c1758b4e80a3037402d404587160322013c00116a62bb45678b4d02ae01740228051169a016401383f100020be40978b53159e290400d8343074a2d3c1ba88f3140a25c44d68cc504be00aa02ec56710e6098202cc0010f022d32028cb5305790136633855f03dd011e13882e080732be401c404398ce157c5f6403d81422d3201cc639011900de0ee8319189a0cc441384a90dc900c643d8428805f235c4d8402b84c2053c101837a804f000425c82f916a6235c5698aed02ae17b44d78577027a0af45a78873146e292c37e837304ea034c0688429107e2f9c0cd837d0932013425b8487067a0eba012c261029e23b200dc36901550066107824c802f000417f848f05a1000617b80270032006c5a98aef00022c7439988e9132a1d643ab86f1074e2b1c5a6801714ce2a2453d8a81004a188430189cb1342071416c8686800300ac19380008057006c5a9802700322d3400b817700020fc404040018036009c10e8001169a02d2000c01b16a60004013821d00322d3400b80671d1a37ac764855f08262c5446b8acd1456216403f8cd9036a36ac05d8ced109a03ac05280cb03ba05041308c0f04aa188c12f848100a606b47b48edf004e2a8478480710ab637ac03d809b00b1009634d89f90049006e00d8b4d0a9100960ac84c700a1006e00d8019004e2d34012802b002d00965a6801b0032077403980168037006c1c583f1006200042838f09003233640da8dab017603bc09783e70092134c67689ad0c4621340758727014a2aec5a68017005e3da401b801900360e2c1f88b4d002e03bc269862307ce26b40124037933e075c0368042805f0e4433981c910fe1ff2012c0270c062be456688d70846011a00dc01b169a152200dcec900320774013801b003a187c57c81b71dbe007c0128a670fba04ec1ae8055067a051c0e585910b7612dc34786f500ee236c1e78505110202f47b48060804b006400b8b4c803f26b40d58cc316e5006e00f8027169a180c012801903ba235c5668a2b096e2d3400b8423004e05dc301826102820d0c2db85b904be188c3438481135a26ac00d839509d60d2c08c84da804b00dc7b4806a803f2ddc013401d963e084a00cc019019e04745a64019804e00940178b5300321ccc3ac803c803300bc013802516a605dc3018af90826108c46b8acd162a00e400c89ad14d213a402e401980722d34012802f0002009c1a68b5308262c5456688d70846299c3018af9003a3da45028019081e076c311828700ba10d44cd8c2304ea1f941e4801e807300940178001004e0d345a988d7169a1bd400e8f691dbe157c66c81b51b5602ec676884d01d61c9c0388deb15760ca413f80cb1d1a104c58a855b1e123b2403d809b0e0e274c187807f17da3b9c4af82cb084a00e419a885504c100e6012802f0002009c1a6801d1ed22d345a9841300e2006425f826102822f44088836304aa251c16a828b0a1a144c5a4402f804a00e40318027005600ba031c02500c600e60128039004e180c00e8f6900d22d345bb806b897e))) (q (q (ReplayFast.packedGroup 5 0x56c00580150716011c06a83d907a6016406781df000608d425c8031074a0984015810513fa097c14580bf00d20fbc01b804b00a6004c4d5879b09021b8c0c980dd02e22d1401d8a7b00450056003823d07b2010402c88bd002a0072013c603008e210c4d48345006500760628000802b03540078057019e2d3425c80311dbe3b242ad8051001636ac11b8deb19da336442680eb014a08d4746855f0c12026c7ab85d10e4e2aec4ea804708fe119c5268a4b03360bc40eb828f002a3da402187070c56009c4e9801c8087002c11b8deb03ae157c7648bed00861b1c1c08e79001a16340224035833600d202bc13f00ad013e02782e080b30e6409b405790f6281a02ac2b1169901460058dab19b206d405d404f800e09c2024c8d716a5006600c8b528037006c5a9404795e22d4a017c02f16a500ce0198b52808b0b1c5a9403d80ae2d4a01dc9cb16a500e621a8b52806f1cf45a9403587562d4a016cbf916a5009e76f855b18c900863228446803f044c0888586803b2d6c39682770832011a00dc9ad0c060cf44d34019959a28aa00bc735169900560038b5300022c7c1db40138332067c12a401191d22d4a004c1db0772046a003c0670042180c00a87f7000e031400983f9169a00241318af916e6210400c801103aa061c0a88635002e1c7c00d82450daa1f24079820d004d00460338007018a004c010860307f200641bb8b4d00220bdc00a81b1007a098c1a7834b0c721ce433c8039003e172c01d801d036e01f40478905006d009e5c28a5309520452010c007169a2d3c335401f8a0a0a540168162803b098c072401b8c06052c48986b480330e64469839a802f180c55a83790295004e1fc8012802b001c4028b4c80270bdc524400d94ce08c2004cb4d00120e5c1ca800702ae098c062803500b6048a004c007100a0e245a781b700ce172433c80ed0b960c5a003cb4d000e03440008b05001a268431080091646017a006c0010972004c0038397004e03440ab80670a8e26b4006861f078e006c0158b4f04be2be4301801f0ec633142948020801b001c06880011609001e009800102ae0bfc0068015004e12e403580071832005c00084b900d6001c00a800d02ae0bfc0698049009e271c0af854706360cec5a740178926276400b86990a0213ec00c8623003a000417f828b00aa083a00ec25504ea01846118999018626f200cc323003100561ca80130002055c17f8153097201ac0e9801501a6188c45e849303aa007400082ff02ae054c25c81d3000e0e641ca838b00ce2be430186f500c6308c13a87ed0fca095412f848102ea014c07d80f91356070c08f82da803b) (ReplayFast.packedGroup 4 0xbfc1ad8009039e308a009cd5f0702126413083a50046319c0268f691b7e00fc2e8862b132e2754209885914822934525803d0336097c14582f1198a26b450280131d92010c14182990b5600845ad872d08320072009c9b310ae0c64292800102ae306425c82ff07ce007c149836114422f840098092805f001c000801102ae299c17f802901a6034425c842901aa000c1f38991082621644168039149a292c2c68034801b00040ab82ff01a6034425c8429001900ae003800100222d340ab8a6705fe00a406980d1097210a406a8003126e180c3ed8785007100a600080270411000e00080270006053c53c4027800e08da008c00713aa001c008835b0de100964238018803f0dc4278401991ea0002002c001000a055c5a64005800e08dc00f80050032165c06e80db000e08dc2d68691004a188c2408ab30b75009600c85ad000e08dc2968b4c803f1dfc5a640199352006419e8007108600ba00cc007046e0d6c000826106ca0e12002c007046e0d6c0008261000a0d941c24005800e000411b800b004a0dec12f82090c4626a4014899710860d6c04b8261029e12644ea8787004e00144118019169e007c5a34023828a02aa00ec04f000e09da00ac00b03ad003e05280ca8007000c04580c500020152001cb4d117a003c06280010082)) (q (ReplayFast.packedGroup 3 0x645a64003969a00045a780170026055c503400180222d340018b4f0002003c002884704c1001e0038236802f001c0244015800e011a009c007027d00460038412801f001c42c400d800e15da005c0070719002600389d4800b001c0164003800e0044013802901a6034406a8deb001636ac028884d19b200040028003126e33b407587271576003c00b8e8d05fe3c242338b4d1ae600540ab84b9076610a47ab8013000e2d3401789ad0012038c06e801a8013001c01380110002000c49b8b4d0972055c01480d50056097c12a800d096e22540298065132e001c008802901aa00040028003126e12dc44a805304ea) (ReplayFast.packedGroup 1 0x169a000c000800704c60092001cb4f002a005c00180090019000e5a7800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a400a0000000004000a0000000040000000840a0000824200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a400a0000000004000a0000000040000000840a0000824200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a400a0000000004000a0000000040000000840a0000824200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 59, 77, 79, 86, 91, 122, 157, 159, 174, 213, 215, 226, 229, 231, 235] 0x8a400a0000000004000a0000000040000000840a0000824200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

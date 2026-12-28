import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1e61cc29833) (leaf 0x144858))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xdfdb824c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17e2bc4f88f)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11161b268)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x5702e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14f86e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xfadee25c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xc357f2fc)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13d84a)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xca15424845) (leaf 0xeadce252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xb2d5e2ba)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11ee36270)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1422741081d)) (.fork (leaf 0x13a2644a893) (leaf 0x15687c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x105e04262)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xd259d338)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13a66d4d8)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63cc71873)) (.fork (leaf 0x108175) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x128820)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11762726c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15222414809)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xffdf83ee)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xcad8e240)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x134e624c2)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x110a1f)) (.fork (leaf 0x20220430841) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf25dd256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbbd702de)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x126645274)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xde19c27847)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x63e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10c611266)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xd9dac248)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x14167b284)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(finish h)⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d432855) (leaf 0x14585a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe2dbe24e)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c5d89b)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11462126a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12f82e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xc758723e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x132e5e27c)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021f43685d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee5d53a8)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb6d66234)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x122e3e272)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x108153) (leaf 0x10960b414)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd5da4346)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1418d2)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc33857) (leaf 0x148860))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xe75c738c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11ae2e26e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xea1541a815)) (.fork (leaf 0x1a224446889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x102dfe3fa)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xced96242)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x137e6827e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023c470881)) (.fork (leaf 0x15224444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12d82a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xbfd782ee)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12a64d276)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd219c32863)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10e615428)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xdcdb224a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1438d6)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0xea1cc32835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe0dba24c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17e2dc4f897)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1358ba)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44688b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xfbdf03de)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11f80e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13065927a)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xecdd2254)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1398c2)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a893) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x107607262)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd45a1246)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13b66f4dc)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 39 6 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xfe1dc39857) (leaf 0x1478de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c668cb)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x118e2a26c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14224447889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc214427849) (leaf 0x101dfc260)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x121892)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x136e6627e)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023fc70881)) (.fork (leaf 0x14624c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xf45e1258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbdd742e6)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x128649276)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c2884f)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10d613424)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xdbdb024a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14267d284)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe3dc024e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1622bc568ab)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11562326a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x14620c11803)) (.fork (leaf 0x15e27c4888f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfedf63ea)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x120810)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x133e604be)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf05d9256)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xb8d6a236)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x124e42274)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x20230440841)) (.fork (leaf 0x13e2644b893) (leaf 0x2b9))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10a60d418)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xd7da8248)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13e675282)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1021e43b839) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1298a2)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb0d5a2b2)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xe619431823) (leaf 0x138840)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x4207c0e81b)) (.fork (leaf 0x12e25449883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x103e003fe)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x140850)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x85)) (.fork (leaf 0x1922a444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xf8dea25a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11e80c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12c651278)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023e440879)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x110619268)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x12689c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x145e84286)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023c4748d1)) (.fork (leaf 0xf21d439855) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe05b924c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de33c5788f)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x111e1c268)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x6d05a)) (.fork (leaf 0x15a2744688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xfb5ef3dc)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xc4581300)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12f65727a)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14a864))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12a824)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11a804)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11fe38270)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xda19416825)) (.fork (leaf 0x1aa2644a893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xae15429813) (leaf 0x106605262)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x123816)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13ae6e4da)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 36 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe5dc4250)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da394668c5)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x117e2826c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xba1340e80d)) (.fork (leaf 0x15e27c4780f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x130830)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xcbd9031e)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x107169) (leaf 0x13f8ce)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14622c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12c8a8)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xbcd722e2)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13b846)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xda1ac2684b)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12589a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x141e7c284)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(bitC h 51 0 3 (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63dc798d3)) (.fork (leaf 0xfa1d42a835) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3945a8a5)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x10815d) (leaf 0x114e2226a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11620c05803)) (.fork (leaf 0x19a2b44680d) (leaf 0x151872))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfe5f525e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc7d8830e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13365f4bc)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x12b826)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb7d68236)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13a844)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0xf61cc1d833)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x2b5))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x109e0c416)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x124818)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13de74282)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 6 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe7dc838e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc6d8d3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11be3026e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1035ff3fc)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x122814)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13866927e)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x20238460881)) (.fork (leaf 0x15226444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf7de825a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13c8c8)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xde1ac33863)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1348b8)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xdd5b324a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x145683286)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3d479873)) (.fork (leaf 0xf21d432835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12781e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c4e89b)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2026a)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2744888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xfcdf225c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc658523e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13165b27a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021f43d86d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xeddd4254)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa25449815) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x108e0a264)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd55a3246)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be704de)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc33837) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c678cb)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1378be)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xba1540e815)) (.fork (leaf 0x14224446889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1025fd3f8)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xcdd94242)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13766727e)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023f478881)) (.fork (leaf 0x18628c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf55e3258)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x11d88a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12964b276)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xee1cc2b853)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10de14426)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xdc5b124a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x142e7e284)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14685c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe45c124e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc5a8b3)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13683c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x12222408809)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xff5f73ec)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xc9d8c240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1346614c0)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2022043c861) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd212423809) (leaf 0xf15db256)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xb9d6c236)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x125643484)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0xea1942a845)) (.fork (leaf 0x16e27c4c897) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10ae0e41a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xd8daa248)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13f677282)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x1498e2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe9dcc252)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb1d5c2b6)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11de34270)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16625449883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1318b2)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd1d9c244)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x139e6c280)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x87)) (.fork (leaf 0x13623445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x12e82c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d653278)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc4087f)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110e1a268)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xdf5b724c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x146685286)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de33c5786f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xdfdb836e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be33c4f88f)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11161b434)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x6704e)) (.fork (leaf 0x15a2444688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xfb5ef25c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc3d802fe)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13d8ca)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xca15426845) (leaf 0xeb5cf252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11f637270)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2644a893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x105e04406)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd2d9e33a)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13ae6e280)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 21 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39867) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1288a0)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba354668c5)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11762744c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1005f93f0)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xcb58f240)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13f84e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12c828)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xbc5712e0)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x126e46274)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xee19c2b847)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10ce12266)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x12581a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14167b4f4)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63dc798e3)) (.fork (leaf 0xfa1d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe2dbe37a)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1da394568a5)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x114621440)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2744680d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12f8ae)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xc758730c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13365f27c)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11b806)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x109e0c264)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xd65a5348)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13d673282)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee19c2b837) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe7dc8250)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11b62f26e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a228448889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1035ff260)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xcf597242)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x137e684ce)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023c460881)) (.fork (leaf 0x19224444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf75e725a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc05792f0)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c848)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xda1ac32863)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x134838)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xdcdb2362)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x144e82286)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xea1cc2a835) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe0dba372)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee35c5b897)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11361f26a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2744888d) (leaf 0x150870))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfc5f13e0)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11f88e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x130e5a27a)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x102a03) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xed5d3254)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12163b272)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1328b4)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13be70280)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc33857) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe6dc6250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c668cb)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13783e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xde13c1780f)) (.fork (leaf 0x1a224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1025fd260)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xcd593242)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x136e664ca)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023fc60881)) (.fork (leaf 0x18624c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf4de2258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x11d80a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x128e4a276)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb215c2a853)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10de14266)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xdbdb035e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x14267d4f8)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14d693524))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe3dc037e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x115623444)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x18620c21803)) (.fork (leaf 0x19e27c4888f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xff5f725e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x120890)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13466127c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x2022043e841) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf0dda256)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xb956b236)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x125643274)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xda19426845)) (.fork (leaf 0x16e2644b893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xd85a9248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13ee76282)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x149862))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe95cb252)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb155b2b4)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1388c0)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13625449883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x131832)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xd159b244)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1408d0)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x7)) (.fork (leaf 0x11e23445883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x10114b) (leaf 0xf95eb25a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11e88c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12ce52278)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023f44087d)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x110619430)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xdedb624c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x145e84506)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xea1cc32855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe05b9370)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3545a895)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x111e1c436)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x72064)) (.fork (leaf 0x19a2744688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xc4d82302)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12fe5827a)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x102145) (leaf 0x12a8a4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x139842)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15a29416825)) (.fork (leaf 0x16a2744a893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x106e06262)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x123896)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13b66f280)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21dc2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe65c5250)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c678c7)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11862926c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e27c4780f) (leaf 0x153876))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1308b0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x121812)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13666527e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023fc78881)) (.fork (leaf 0x18622c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf3de0258)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbd5732e4)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13b8c6)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xde1ac2784b)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdb5af24a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x141e7c4f6)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1942a835) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xe35bf37c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17e2dc578a7)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x114e22442)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12620c09803)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfedf625e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xc8589310)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x133e6027c)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1021fc3b83f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12b8a6)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb8569236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13a8c4)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1722dc1c837)) (.fork (leaf 0x10f195) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x10a60d264)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x124898)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13de744e6)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 40 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x129822)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc728e3)) (leaf 0x14227c4d81f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x11c63126e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xee15c1b817)) (.fork (leaf 0x340580a012223846010) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x103e00260)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x122894)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1386694d0)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x5)) (.fork (leaf 0x19226444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf85e925a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc157b2f4)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12be50278)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c440871)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10fe18268)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xdd5b3364)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x145683504)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 77, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63d4798b3)) (.fork (leaf 0xf21d42a835) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe25bd24e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c4f89b)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x113e2043e)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44888d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xfcdf23e2)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc6d8623e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13e84c)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021f43a86d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xee5d5254)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb6565234)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12263d272)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2744c895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x101153) (leaf 0x10960b264)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd5da4246)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x141852)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xee1cc2b837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe75c7250)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xce19431823) (leaf 0x11a62d26e)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13a2540e815)) (.fork (leaf 0x16224446889) (leaf 0x154878))) (.fork (.fork (leaf 0xc214427811) (leaf 0x102dfe260)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xce595242)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1376674cc)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023e478881)) (.fork (leaf 0x13224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf5de4258)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xbf57723a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x129e4c276)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10e615266)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xdc5b1360)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x108a0f) (leaf 0x142e7e4fa)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 4 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x102175) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe45c1380)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee3cc5b8b3)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x116e2626c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4788b) (leaf 0x152874))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xffdf825e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xca58d240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x134e6227c)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x2022043c841) (leaf 0x14c868))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf1ddc256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xba56d236)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x125e44274)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xbe15c27847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x133836)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xd95ab248)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x142854)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xca13424845) (leaf 0xea5cd252)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb255d2b8)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e635270)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x185703604))) (.fork (.fork (leaf 0x107151) (leaf 0x105603262)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd1d9c336)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13a66d280)) (leaf 0x2023846c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5602c)) (.fork (leaf 0x15626c45883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x12e8ac)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc357f23c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12de54278)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3345688d)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x110e1a432)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xdf5b736c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x146685508)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c04449442f8d361bca102c205049d10b63fb87fd080a221a214c693107a1f5a213c73b0c16140c25f442386f2238c1bd4421910a1cd43d7878a883f1fdc443441d8e72092220cc265087d047e08f857f110d10261108210880b0ca41d9426984da09a411e4401910e0d941b68069070a092a0b9c88102560f740b943d584e20f521fec8510c4d0fee30083f99086209a1fbc075018d0fd60cb821085f7084446a820a85ef0bec17b824a87e7215c41d87fb10c50fc632e866111250fbe416893510510fa604080c687cf1c0c37e824e86570cac20143e18eba0f821f2c7950f1e224a1f0c761049d0f56137823c8773039c074824a85970b2c164823c874b0c3403b80c28747334467042a5854a2d4a1bfc2a516a10d761528b4e86a70a945a64351854a2d2a143c28714dd0d3e1438a6c869b0a1c535434b850e29a21a2c28714cd0a4e1498a6086870a4c52f432785262972192c29314b50c8e1498a58852f0a5c521431f852e290218cc297147d0c5e14b8a3c862b0a5c51d4313801628ca173c2ad13bd0b9615689dc85c70ab44ed42df855a276216dc12f13790a8615089ac85ab0a844d542a38546267a158c2a313390a564c782b1052a2602168c2b112f90b3e43c84d4859b1e6444242c7910a1e0c4968786857f09ac1db42bd9102173448285ca856f156c2ae8892854b2d1c0008b48853f18cc31a86370c72093c14dc7190e3a224a0b9c17311010a5e51b825b14710a4e52a8a57025b16140968880852329144638a46850f298c12f8a6484ef288c51088c113f103360668a0c8017002c50e8a0d050e002c14c82ad143a09dc4e789df13e2002c156812f143a09dc50f8a05140e27e44f689dd056e2732143c9e3117e279213bca0d138a22d44e3400b857a0a4415689e10532274c15289c3054226cc14f828705260a5c14d82770016337c66e89428017002c4a8427784ee257a14dc29b12d10a5e14b897685270a4c4c34287850e265a14fc29f13490a461568299025e0a8415189f513ee27944ef89cf13a2271c4df89ad133e0afc14a829112fe26044bd896f026225b215fc98f0a76262a15ec2ad053204bc5048a0b13f20ad44f889df13a20ade4de89b5115e26da15ac9f913c622ec4f242b1856225ac128896c85630a444b742ad93aa09744eb4299825e0a944e0412f855a0ac414c8295052226444c9898b12fe26044bd896f025e25b2158c2a313410ab615089ae854b0a94151829f13450a9615089b085472664001899a8543269c12b89a8853f0a1c14c8994850f0a4c143898485270a5c1498974852f0a6c14b896685370a6c14f8cdd19b6250214fc00b129d0a6e13b895c85330a1c14a8982850f0a4c143897285270a5c1498964852f0a5c14c8cdb19b224fa14cc00b12990a5e13b895a852b0a1c1488970850f0a4c143896285270a4c14a8cd919ae24f214ac00b12950a4e13b895885230a1c4b082910526335466989388527002c4a3429184ee2552143c2870522335c66a893a8523002c4a4428792ae09de43d8952801721dc4a24009801223f40054267801223ec0054265801223e40054263801223dc0054261801223bc0054007801223640054005800a228c003425f800a2284003425d800a227c0034003800a227400340018002226c001425b8002226400142578002225c001425180022254001424f90fa21e4447424b90f621dc446424990f221f4445423d90ee21ec4444233801621cc0044231801621bc004422f801621b4004422d801621ac00442298016219c004422790aa002a10fc85300150856402800a84271f0400542078f7e002a102c6af000d080e356800684031aac00341ff8d4e001a0f8c6a5000d07b6351800683d71a8400341e78d3e001a0f1c67f0005078633d800283b719e400141d98b26001a0ebc591000d07562c7800683a7163400341d18b16001a0cac589000d063e2c3800682f315b400141778ad6000a0bac4f9000d05ae27b800682cf13d4003415b89e6001a0a5c4f1000d05262778006828b13b4003414389d6001a0a0c4bb000504fe25c8002827b12d4003413b8966001a09cc4b1000d04de2578006826b12ac003413388fe000a098c47d000504be23d8002824b001c23b80048223001c23a80048213001c2398004820b001c23880048207001c23780048203000c236800081cb000c235800081bb000c23480008153000c2338000814f000c2328000814b000c23180008147002422e800a8143115c004409f88a2002204ec43d0011026e21d8008813310e4004409787e2002204ac3270011024e12f800481230974002408f84660002044c2310001021e1178000810b08b4000407f84520022039c227001101be0a2800480db050c002406b82820012034c13f0009019e09e800480cb04ec002406382720012030c1370009017e09a800480bb04cc002405b820a000202cc1030001015e052800480ab02840024053813a0012028c0970009013e04a8004809b01bc000404580d6000201ec069000100ee03180048053017c002402780ba0012012c0570009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xd2c192831714950b465388a7485630b7c2bf858b05aa0ac416885ae862732041ef8c8285f33004601853f0625079621582f8839b079408a81cd0a1d08d60008239065a08d2231c2610ece1f0a083c25b024e041a22fc25708bd109e12b84268013002423142f1907e1f14413408b8bba062c5118a210ab203d42da405785de238c1784055816e095c04582c5033a15b2027c055009e0bb2028c05100ae0bb2179c2f311660bb2353c8850f06243c3c546758cea002440087bb10c917262e488808b9b17344404677800e19da2e5c5cb11011a0e000868284c7098c40346a58fb2221a229c26708a513ee12e84fa8d47000411a44b7800612da350c2610f851a7e3c588848d3b1e0c442436586ca221a340c25b020d165612f85948cff0944015467d8f1222121b6c36d110d0d8e1b1888686d30da4443436786ce221a1b5c36b110d051e12f814682ab055443f415182a221fa0a9c15310fd15be12d856e8457001c115467b8f0222122fec7db110d16e63ee88868b6f16dc43f45b38b7221fa25fc5b310fd12563ef888688b31f54443439184ae12fa1c5c00908b10c661c5839111210a8e31a843e807300e424a887e815f0c640578a2b145a288c510827701de283450889fd05460b8e4f189e50a2e2212057c2e3141a19ec2fe80af054627fc4f382df0afe162c16a82b10b5e0b444bc88a712f519ee1718a0d0bfa27e44fe82a3015f278c05789e4829f053c43f467984e609d411e465f8be20f8232ec8850f0224ac2774641954a175c55344298852221a31dc7b50d661be2308c3350479183e004844508b118363b3876d112516be2d7898c85c70b8c50a44af895e3292302c4af194517f61718a168b17162c4dc457f8afe27222fac6930f4e1d222e3c5c7110117be0e588c9039d17ae3498750854f2ee41538bba8bcf2bcc31d8af48b8b0f141ef8329076917066008763180516fe579864115e916f637286e30fee00e443f45bb8d7e1e0a2dac5e50326093c002824a8b632cb43398b2a8acf2c0457988d715e912065dc870517750c4e3b488928183030c45c80c085f309541be42f5867e0f7416d42e587ce159c12742db876a23941d642b5910a0f942774243910e090c20b8364855b1d7c3ad88928533032445280c6852f139c1fe429389121b72148c1af035a08f2143c4e70a81047e1288480823b047408f887e825f1cb43948248819b0be417a8890817722143c2892f0f01002e14885b1050e0a4c1508a53052e0b9416d800b025e0a641568a33144228d44f182b5019a278c51080bb136903364de89d1019a27945118535138d03364ef89cd13ba27cc50280cd14310b6e16d89ed062609dc50042e5862609dc1728a051436002c51a45b194e229ea148ca8f151a16c453e829114fd16c61508a4f06860d3c18fca7114f10a8618f85b105c6286c15082e5140d16c651882e3142a28345178a2311862882171c2a11406280415a82a3852a27a2150c29505b627ba14ac2e30b6216d415082a30b5e0a522dac58b137516c62bf89ca8b5f2624253898a8b3f2ce40038b3a8b3b2dcc0028b748b2722145c086bf1705164661387bd1851163e2c7888718f21fe463b458f98ee0f1c63c458d9982099c66142e79992002466542e585b627cc173857f0532273a16dc2e50b1a162c16d458d8afe27322c5c9b5010626da2c4cb6704b22d922c3c885083a092435d87808b0b221c194840083fb2bcc0fe8af48aff271427489c68adb01e4038456b8f3a11422b4c24f04ba092a2b3c68d0dc915763d187a11125156e31b863507cd1546383870d049d153e26e854302d618b20c7cc5f071e318209ec8810b92063c09e824e8a9705240ba8542831f2204267818f0b91151e440866f0b06133a29fcc010ede300a15fc3db057d14ee42088868a7321fc1e681508a671cbc442452b8a8a05142a8824e8a430ef41e48890839b22c40e6450f83ca04540e7450b8772092c01a80ca8a13221c1e2833306c913fe1c28387049513f605880b3047913e61a48347047913de38b8721049d13d634987930e5620f43a441458a8a05142a044f380c201bc1bc44f18fae221a277c787110913b604080c289d71dac3b8824e89ab22143c489110f15133e2e28880822f221c1c3811706d113361da88e7075d0bee11082fa898b09341c2837d11960dda260c7a90f66224a25ec24d06060baa25dc5ef0bd6224a25cc5ed0be6224a20ec73b083912d635b82488967221439c86b70f0512c644285030e761e0a257cc9f108a328214ec3db053912b61ed83b28957191c44944a995562b020f4caf303d22bd214ec2550539129626e862c88ff0f741d6447d8b06189a226c84b089911ee260842688f30eb447983b088c30f6c23044779916098c6464469910a1e74234447591a60822239c6b30f110bf660082fd180511c6425884f086d11be5ee8bec88db30c41308c3288cb32ac232446b8d26221a234c8850a021acc3c48467926a10f2132c265196911961328cb288c72164432446186520eb222fc4fd097d11762e885d51125116e62f838918c1115e40183ac88ab1bec48286f888a31b7449486da84cb32bc1328cb0889f1124442879d0d6610f2113c43f0c4e089c226c84f1125110e3058609049110fe318891f0c5110f6442850108771ed43c244398b8a24642e344378dfe)) (q (ReplayFast.packedGroup 6 0x1ca243cc3c5110d206640c86e490eb0f7c37a47fd8e061ff242ac5cf049d17462e885c88297020442a41438296050c2a14183954a060c553487382460e1c21144a595e6191457a42d18c822a4c193429587ce156c2524277852a09dc16843a38072124406142b1874600e41584871972e2eb2437caa50bd22a9a436cc5f0fde3182013c0c7004e030a435caa502fa2a9a434cc01060e300a433c0330c7921966248c5490c72a942f28aa690c32b2c56941d5910216042e581d50c61216e44085810c5e07542e5485582360722429c221041505ae0b5863f086e118c449484d95e6192457a44eb980213ac601484982360daa0cac62d032a189a422c75102ce1d22420c6870d050fae1f58880835308641128380834f069c0d4823c9077086410548398336067411e48378dea249c37b47fd891e1ff43704833954a1774553483198a6116c3ad8c5718ca1fa2416cc1d0f4e307a411cb550d2a2d5a1c0c38307011fee34987e08ef321442738297032a18b2394c7290ef21cbc60a874f06ba1fea405c6331015207634686e504021d4240dc24f05ca1a3440cc8ff0dc520462a5874c81eb288c51080f501f6092a406c56f04910f8612783e10d331a643ac480b8c72224a403cbf9181120166048c149003025c44844bf87ce093c34c86fa826f12fc09b85b28ff71d6c62087e91896315c63247e98b22143c132859d063e11941a74381870222423efc1350276150a3eec637049d1f6e2cb859b04911f665698ae68dc31b7c49186e08faf0f741d647d58c6e18b23e9c4d10ea51f363dc84e7094615023e1c4f103a612523e0c5810c6a18ba0ecc1d903a218ba3dfc69302731b7409c86e48f7b0f14266465b8d26211c3a4453b8cb61a5a20dc41b0a751e6e268879a8beb211c2fa47bb8c5e18b42c084dd07cd1ede2bd87ef08b11ece32b86978b32194a321c3df076118f643f8151118a05522d1c3df07b61bca07fc3e70c8618f207ec0ff01fa22422d0c5a30b420922342c6850d2e1a0a2d5c8810ffe17542e4413d8de61bd40f5813c8b5316a42d584f08f57122408f47a9865e0cb411e47a3805e13b23d0c4cb108e1e6e34986608f33221c24a85b90d1e15ec12746a38d121a0a308c3330c2108de11b86a28f23094c351478b84761a8a3c4c87f0f0f043c0a74785806219fa3c1c7c50f8e092231ec4370c7a0f9a3c0c7c50ef71a6c34147799812302c17e8bf517be2f92330c7930e910afe1e18329057d0fce1c1842506f9099e3cd82670cc20fca3bac0c9115a03123b6c43302520dca356cbe117ed1aae5f08bf28d532efc5ea460585be2ea22dacb931751167e5c98bae8b27167c2c945af95f22c322c7caf91625163618a8ae28b172b3c5714589959e2ba215dc2bb158101de03b8a9c8aff2a0c54e435180ee2a5a193ca83152d0b7e2bf82df064e0d445ae457f8b122e5216fc56d05be1ab4591456d8ad21aac5874569868a1aa457d4345862a16bc5724315862a163c56843158576163456142bb84d2162c556426980ee0d1454c407786460c54542402b801e0034128804904d200aa038c257016201dc0d4807085730aec3858711057215a2257c5dd031616d223dc25709b611ea225c8610ee9091e2258246852b0a5430242d1852a2844168857f14510c8e14a83230ada284a23bc477095d16462c884ae8ec73174635475f98b631aa3aecc5d18d11d6e62d8c688eab310c628474f9886313a397cc1906fd1ca65ff8c0e8e432ff4607471f97fe303238ecbfd18191c6e5ee8bee8e332ed45e54717976e2f2a383cbb517991c165db8bcc8df30d4c5cf42a596320a9236dcb1b05491b565788b048d9f2bbc58246cd95e22c1a364cac915b5002e0058ab88d5f002c55b460594220c8a14ac605052a27aa302c9e713fd0b9e65c82e6869f32dc1734343997232f218fccb7197902be0578aa085ab02bc54f400b815e002c55142a185aa2a1a057c605063e0d3c1a180af05422942302c2d5151516c616a8a8885cf32ec1734265995a0992257cc9b095d167664b860488ef31d423b459198e611da287cc710a1d0dfe612837e86bb308c1ae446d984211b42c88c2a88db11b461a435396c60d4a1a6cb6106990d2e5af834a8b272d6c193458986a2164c2ce8b590b122da22cec59d16ed164e2c98b84854b2ca41524325964e0c9218bcb25062d167e59082de86a31ab41a8859f163e16c4597459f8b3e2cf2356cb0b0d572bdc354cae10b5f2b342c7cabf0b1b2aa42c5ca95068b0c545404323944e0b4218ac57f0b160d141918a49144a0c522c5ca7114e515fe507856d93ce27ea158c97b05610e8e4bc82b085cf0e8c173858d198d0b9e1738cce87470e8c2b6858d198915b61738ccc88ef11dc644858f18fd11de23b8c928a1f143c643858f18f9143e23b8c9086ff0dfc2c88c2e86ff11b461c435d86ba1644616435d88da30da1a9c35306ba16245b8435d8b3a2dfa1a9c59317190d361a683530b122dba1a9c59d16f90d362c98b8a86970d2c1a6858916d90d362ce8b7a8697164c5c44327864e0d2c2c48b6a869716745bc43278b262e1a152c2a5064e16c459b43278b3e2d12192c37f064a16c459a43258b3e2d0a18bc35d062e16c459943178b3e2d0216fc35305be16c459842df8b3e2cfa16ac2d5069a02bc526832685ab29c453b42d185a2) (q (ReplayFast.packedGroup 6 0x13c23c6c7930e561e323aac827123e20ba3a7c44910ba0822083c113020d191e50682e304ed05ae323816a8e5f1cbc3aa437f86fe1d521a5c37f0e9d0c5e18b834a85ab0b545594823815e2ad23aac8e70ea90d4e4738c4c869b0d3441183531741200e1a68b9c8bc70d345cd435d982e0d722efc4eb0bc6177c17c43eb90060faa43bc83904191abe357888686a30d44442449f8b36127a3c5c0ab111d1e064018329076d1a7634e88848e6f1cdc3c0478584e21e12196c32d04a61e2a11bc26f067a08da33dc739120917b662f8c61031e19ea167c083059d091634a8877048915fe2f68aa689cb16c42bf442789921394213494d889220aa4a5c8431055252619e833f047916862d08652928f0cfc1a0833d06520cec11e888704a220f42218828928b123437149438f0620a229dc5070cd2181c29d4941910a1afc3c9867c816b19f426a80b5041524fe1ea83c3075d0ce660a835c8097012c33f4337866e0ce411e493d8d261d4a05bc0b7017208f249dc72f0e9d24e613488ef095221ac548407b80f60a62476cc0508db23b4609846c8fcf1f9c63045bb8f2616ea25ccaa509722a9a0c2caa5030a2a9a42ac5d310a9197e5528aa710de197a3a2c7430e8a13c20ebc1d7049d2476010801f01e9245e5fc8805900a0d72474cbb911d22eea25ac6b9096918ae3da84a30de90e063da854081f318b448b862a81e70e0407980f909fd238e56f85e715ce2bf21bcc3dd06f2238c48e444f85c6113c3f4c9f90fd10fa605683e886f7102c201409186e602441bd4579910e15e4278493389ca182c1fe493195e62bd42df864b112524be05680d90ee924ae0068271006224aa2c2c887082e09042c240eb81d603b418c83b88acf2c0c2b38adf15cd24b605c867e892f221439584968f230cf43c8492b847a13f433f44858942166c242811e920f1294426824e8cf70e544484191910a241c33d418d831a0644448492986162242493c8e71895248e04084f492430f741b9491d87ba0dea48dc51b0a32092246fc08101061982177c2ef11be0bb248cc3c506c9243643f83cd1219244e3f780030495244600183030495243601b814e92131a2c41e8750920f1af42c349058f8a1a8e35b86a285670acc4484901806a092a0a0c88704921e0c0a048ff8ce618ba115c0eb045523f62408bc284031b9409c8201049d199e3d387a50189014e06180530189174644086670ba1062e5528aa70316064c12548c7829e01940a845498a8a24242a441cb8392019c0e54377825a0dda458c4a30a8922be07580ed1121042e085812182421a0211bc2c104a608da3d9c66d0f65225e2248447104d20b644383c304851fa613b8323112e28321a8c7b50a2619ea189c25f049d0aee1898c590ec6231c3f442b1915e2a4415889f906a2220425488a105751ca6189882d11622f245ed8bc30e510a864578a93110221fc53f886b05422a6c5574831862620c247dc3130fd11cbe416872e88db20b423645b1915e16c22c9c8230b250b7e457882305620b7c5d7434b90460d2a2b4c8af056215a4589434d90460d3237cc8230df10b5645782d491f322bc1504077856222bc03b40af915e02ba302c2b1115e208c302458d915e0ac42c64345915e0ac41a248f7856222bc1a8456d915e0ac42b648f3856222bc2b48b0c91df22bc15882ba84d322bc1588268864722bc158832284ef22bc1588276862b22bc158831515d11b2600586c88b230c4c2c84477862611da287c3130a1d1d5645887548e9f22c43a7435d905a0d721bfc82d18360dfa476c8b1187d239e4588c40825304a434048e1843a0fd246ec8850a1a1cec33d48d9910e092c27f824106cd00a60a7802902a51d363a589230e992356398873304910ae65dc82b91775234e57981fb15e9233630388511049154e5118553144113be22484ee8d5f1e0c35782489197086c10748c798ce314c62a48c598be1fbc63048c3843a02b410648c1856222bc13484a905761904549469d8f2e141434e48bf879a22ee1d788f5076122e63cf867c916f02040418748892f1e4c34e4483892e120c08f48b5879a0eca35ac037061a13b20a5c417029518a610d8210854f0a9c5d68b8f172d17b6552886b0bda21fa313c6291236189a358c6b10d6a0922456c5170a021dd2357c887107a1a2c278400b915e1abc45a8a91116622b400548b585aa002a459c86b14f922c661d8341187922be522811d148d22b615080ae915714342718390915302b4110820a914f02b4447449f8a22127c3d548a3816600bc06148a18c8229fa44fc255113b0f6c1b9489b90fe00bc1e2811b029d172e44085810bba172a16bc2d705a6030a021c043005a19fa3f7c7ef0fda093a3d1c309061e224217dc0ad05f501463d18838809f013c02880c8913313a427382ec8f6f1edc4434897944603bc51041418d1213c2098c1410262092244ac50d0a220922447c049005e19fa347c887049e1e6434782030dc91f5626e87d483ff08040ff874a8a57093c24d852a808300b4020867e911b1b8c3728493078e053a22fc4e308bd1fe6110820a878f1fe41e38886887310e444044bb897612da2abc4ff084515562ab8555112520460a1881091170f141d74889884a1062441c37306f6093443ec06d049521ee44085cf0b020af240dc3e710351ca65ec8beb17f2) (ReplayFast.packedGroup 6 0x27966048be506722fd41bf88ed0575278e58a897693c31ddc408431398be242c6304307860e0c4a4efcaaf100127764318906895f12bc55344cb899617e24edcbc3136127664218603104d275e01b815093ab097c4af491b910a1e4c48d82c6834b0c9c25441a38346069411e49d38f261a9a4e8c039006e1b7235fc6bf110917e62fc88aa91c302b4470418d9802300c450830505fe06321cfc39f18c1273e2548ad4939b12a42c549cb91c62bf425488d3031527266008c0310d20c4a4e3cb9917590c4e3b88312911b1e941f3824f0d1a22324e2c58b0119270e5fa89c1978626c45f249bf9192001448349bd954a2a9c0c5825d120526a65f88aeb10c22c544bb85e315ce2bf438b8bb116222f1c18b87dd172e1c6c5d6872891c72b5456f88e315ce26a24ddcbf511d926e65888316936f12a456a8ae68adb173c1fc43a18ada164a1cfc39f0742092a4d5c693107a21123c2cc5f135631822cecbe717ea24142ce8c04836f06dc0dd8364808f011c0558784936b00c40154993806219fa0f6c5b50d51079e0f681e70ea117de2fb85f90491257601f88868adf160c2b7436d86da221a295ca910a56220249cc7b50cf91dee0d08607041114ae47b852a823f128408f465b8d161dea269c4d30cb5244e0cb88ca914321a4125830398020c0c601452b895222841714109821214aa488c84507cd1bde6008c0310d22444275445f8992117a0f8c1f10ded240e2ee85e5049d043e087895c8e6f1a2c39b48c995e607ec57a4681821e1a02299c25d049d00fe08d8532805b00b401f46058c0a1aa2418cc0105fe300a2a3c8810946151a37bc6f712061bea10bc2170415167617e8bde88cb16742324533883620f41b242bb93260d4c15d883112250b8e46482e312710a96299899305491ca629989930e510ac617188c90561230646482e3118126ce4c9883091f7264c47d46a98a661aa216fc8c905c62c7416f456985c623242b4471b8a661c6a237c53308dd01de17180768c0b0b8c46486048b1b0b8c464858c868b0b8c464834491ef0b8c47b456d85c623242b648f385c6232447948ef85c62324477426985c609a213bc2e304ed12a646484a8862b232417183148d932324364400b9192002c5648adc84cb264c1324465932611924d8c53317b126be4648ac69003232456247dd8a662f6a32dc7a50cb500fe01f867e86d318d43ee409b86d220041b2809b06d126b60f48ade9357242c12e87ee93532bfc565858a934f14bc36e49a592160dd2095c433025514564d288850e56145232ec575105d145644287b50a2a19724d2c85d1109268e2518145027926860f98890933f19e4230499d886213122c7c58f062d266e3da84d491630f440a742ed84a60bb21c5c7b511610c6e18d838a9333138c4c6499780da01a40aa49958d2626124a5c72b129523a65d188e89327329c21a8ca893232bb42b341fb83f607dc12548c99576068455e436d86da23241b4403b8076092a4c7c92718ad263635d86bd0491262e1f287508b5f1e5c3a9408d8b5e164a038c08d058a01c2242c5050d7a12124c4c611075d261e5118a210ac6158444947e9878e0ec2191c2e306461fa24b2cad515ce2592424c5e31761154e44383c510910c8e2a98322930b1e4c3a8449f8d72127a4c1c3cd0761260608e811b09e125fe0cf820892fb21fc017814e86270c0c3b5831292f700e401b86e292df03a44b74979862e2bf45884959896e093a475c2c104790bae17488eb05d50c9606280c90f3e22da18bcb1d062d0a9658e86cd15da0a9458086f9162a1c64192846f0bc61c745d8893b178e1d6c5ed895911f5164e58e859292ef2c7419246db963a1b6a478cb1d0549181658e860486c7221c20b811b06c623c41b2497584aa1152189c313049521d61ed887492e71ed409e4971833e083a4b7c0330ee924860968583124222024b6c49110fd11a644287b508d125ae421872710510fe639583f880f3046c41c8079039125a643f8037029d259e2e08bf090c32c042b385e710c123fe105847511fd1d0643484eb000613fa39fc3e705ca123c370416782ce1d0439f820092170e5c1cc824a90b70f341d741d583aa242c42d45f1954a17c4553471197721c445dd496583d22bf2489cc45189116ce1e383c308b1075e1cc8912826f04dc0eb85b28f9b19bc3e644d5910a1e4c35984d492c7221444a82490d7219f2300c8850f2618024b0c005049d1ece42e85ff0f65244e1cb8912913b22741ed806380c60df2406c12d1139029e05380dd0b2e15cc2c1880c825704ac4904601910a1ebc23945cf8c02180c12444f7977213dc5dd45778aee18d42e785949253039c03d4823862224a2057c823015e234454d40af815e2aca468caa5154e2a4c4688a908a672f442998bce901b1e0c406495f8ab2157c127495d83320cfc094495b80720552352c7930dc919ae339866b041516e644386a5124a16e219bc291066e1a024accbe918ca2fe462b8c090672249a4abca7f09ca21fc5578ab110d62a44193447588ea082a4aac8390411254e343812f0d052546339821b0c59253e2368905980a301c2e08bf10d55239e27e820891af1cac44246d58e561b5245ecaf303ee2bd220ac41508a5083e10488bd041d223e44386d5907a1d52366c6d50d9a2bcc57a8aeb11ae2b7a417c887107e)))) (q (q (ReplayFast.packedGroup 6 0x2744629805710fe22143598793069e1dec10582090dfa241c5848b8f14fe23e4057800b15b21b341a18c1109022b7c0dc815500fe04c42ad883d110a1acc3c984870a3e14bc294867d0c2a1ba42ba857b0cf6092423d888c826327e43ba82d709da02543c885ed12aa26a42fa808b15a9015e5658ad315ce26a44588c5f18c226e41cb8b97137a2eb425489db0b1626d43b14051822e31b443f836308d2280443f84d507b622143598793069e314c1058bf105fa12045d18b09171e29fc47c80af00162a4454d8a0b064e200456c86cd06861c6456f8aeb10c2278c2f18bb1178e1c6c38e8c1107b20f4c64a83df110227e402883df09aa22143c986b310fe0d3c3bd820b0ce61a4c10481b912fa053c0a989550b7a274400087f50ab61c0437f88850f26220425187b509961eec4b1844d0b0604c2028cacb15a62b9c45889b9172e2eb44ed89b517f2302419c837f057611b42ce86a90b6a014416082a501c6037c06c805705b20fa2028c87f041608245848a7f11f202bc0058ad90d9a0d0c56f805112aa0c3c184802f113612bc0a88c4500fe17b44d445c79072239a252c0d700ad0a963598adf011618ac2c586fd0e06241c04641318bc2171a08bc87f09aa23d408b83cd117e281c09841939072083a098c8850f2609bc138834f12a9045e5c78bdf07b6120463684d516122e8c5008c9517e229fc47c8a911536220456f80af001621fc08b83c7078a221c622883d0d26221460887930d661d44505886d094a20cc19386cf13be314c152834315b218c208bc87f09aa2e3c1ed8c6d16122e8c47a8a0114fe23e45488a9b140e22146088a0b064e200408b887f140e22142408b8f14fe23e4057800b15222a6c505832710022b6436683430e322b7c5758c1117be32545f88881107a064c43f8a07110a1e4c4d584f50d2604c442b88590236053c0a989d112f61f443e786fd01fe238a098c693107a22143c98755092e1f1c3e287cb02621b720c9cc450c622b2c0c94117822e0f6c2408ba307b223d464a8bf117be29fc47c80af00162b6436683430e3211bc56f8aeb10c2278c2f18bb1178e26bc5fc8721188e24ec443887f1366249c19c83cf10ce3022481c4a30701238e1f3890311c50d3e1a7888493e72eb44e044d5910a1ed426a4959878a046c20b836e8e531e0c3aa4003920e000c464419388de314c56f880115a6218457389e31162178c4dc8bb103262e5c6008c0310d22eb43b881d70e51238e2c085948ec72fe40468c090b6a0ce435482bb0b3a11b2318c7190bce2b7c5758b0113c62f7c6298bf10bc6064c6008869060627cc0c584a915aa075c4d4419397622f1c4d78bf908de314c38e893b12b22e5c4dc88e3181212a419c8aa5154e218c493819318ae1e143b142e789ba18c2045ca0d0115099613282e6941f1a1c3304a0b864627e4504c79712710bbe28b80ad0f99011602282ee940f1afc1d7486790fe22840c68866940b179c2c74a03894605120adc4e10ec2056c3164751908a08043a84a01933222124ffcc0506b927f64018bb093f71fc422645f5805e19fc06985f493ef0a0c14080c08fa71d843e944bf87ce12fc24e88368d8f21fc36389811219266635984470f2626643da84d493430f1c1e683c5092a13c40e98200800f001c449478790fe0f541418786933325fc1a7c517069d24e62808938869f1ed433e431f863e0d3a2b3c99907010a9653f88f9015e2b2c56b8ad315da159c4f185e31762002c36686f90e3211bc43f8729054a2eb44348303172e062c4d044c989921d224f7c581049d176e511895f144117662ec85db1125279613b832693bb2ec44e5cbc7135d26864dc84a9125522c645889cb15fa12a400289dc92b32ec45e3871b0e3a256207eca2301fa28824accbad135e276c5fc89e492a71ab44a745f5819203143ba80830be924ae5658ad30b1222c23b3cbfb1811164e5658345011a26b42c944af95e62bd40fe89a0893312bc55241d798be075c63043378932172200bc01700260cda109c765040e1d9c109895880f30054006807891e31adc0808952814f040430480a6820f0cbc0cd81068db70044007892a869b1b6c1a647dd91e20d3237cc6db0df10d0e47886f884cb09941a1431f84ca0c7a38dc7dd0e3526d63ee8bea935f1f745f442d585aa26ba057c0af135d25de58b897690032ac4400465b8e4a196a235c3cd078e0f1423584508f67144c3d94965868211241da4585804200742c242798d7e09e2265c72d099523ce05589b4865b0b0419648e392ca238a0e4c075039120165118a2113de03d22c9c8f30b250e7e1cf8c5e8e9b2bf42c7456997f6201218bc569062d056e0ad874c91f712a42c447638ec623ea4fac96f05ed0a86150880092af255c40049b1978a26c24eac5e715f9191e4548646811712a40458aa6930b288c51089d501e91a36346876b130927ce26887710e9927c624e84b6811729fc045887e8c7b18f44f68847110d27be002895e93db18f40aa811d09e100f601e80c286a70d4c62b470f97721c3c5dd48fb98ca23ea099c133049127ae53f887f11022a4c43581a493d313f410448fd936223f24f3cbad13b50f3e443811b079e104c1b248b191c607a457e43059802300c17fc2ff060a2242101c87f006e22c20f8c20303e103de07b80f2811712a4171808b1549) (q (ReplayFast.packedGroup 6 0xea3acc4e10ec21d624acc679075925160598031009514ce437853303050e4604188d5072124e624a83c7076124ce3398669041524ae1e383df076924161e384cc91eb144c4424731814e0922175c24d05d519fe398867e82b30564441460f8fee16e2190c3210c1d23c61e2861491df1cac33f48cf8f260b621d2c3a507a9210612c89748aaf0ca42ab47b98f721152358c6b110810ffe0d083fe8b7316e444348c1907208421ffc3ff104912463d284910fee0aea3ddc03f07691db601f83ac8e7f0cfc1d644d98f6a1cfa03ec3b900fa092a261c4c309b20e42363c2550ed91426191850885c72304171887e824b049408885da85ab0b5455280af11f229fc53e88cf154d074e09c81d2823b047444346c38d861b1a179c4b505e51e1e3dd83168edf23943c3431591de0c521cec39d11090d261a489568c7f0f143b7422d845a18fa3fac9391109005e00780168c931cec3fa41fb8c9207ea3c5c2750f15238e05488f085a30b444ab48cd803a00640c148c38046007c0c14789806e1e2243ec039018500a61b5802902a50f46443811b07a2090a2c6c3c3076514ae1a0847e869316c4168858d069229f454d8a9107c6260a1aec90506b9142629581a4895324dc412423b910e105c443823b0a1110561e5841484831c0c25b40f78652092c27f824112b103ce4fc8a0d095223045528aa710de05fc4024029805221f2078c0f301ee03c427f43fd8c1219cc110821d07fa160c44048b5910a144c458c7b5017508d612982348a831504077854c861321fc1e68308913b16344ab488d907e20a217fc83d05fd219e1e688ba8af3221435f8938840b15e41028494839b065c0e64827878e0eba1a4c9df0c82255a1a3c34706920ffc4f441a59522220443f8a7d0c820692031c06306e5202e1e983d9115d1fd630588aa8fcf095444e4401910e092c11f8400806b00d407480c484031e4c443883d0fee26544d58200885f1ebc217446d980e11b23d5c30d006203022dcc57d105d01f603e80c6856719e4159411d8b7212541e3811d0afa054a156c2ad13151e361ee88b48a13221c08d85088e7f1acc3c647158d661cfa14fc7150e260a7a2c6c5b111022a4c54d858c8baf2b4c576886082ff175c0bf888085e7092444a87aa85830b0412982f28fa7111c4a645f58bea22120fac40d03e90c5619185b11536277c56a831513aa0c5a095c253067a04aa3b7c3c708510bfe42e872b104d05ee43f817b006627b2003c76905fe1dbc00343bf87ae0efc1d8465b87ae0ec2278c6b10cb5074e278849503a60b923e8c33d08fd1f2e38189448f770d1450244df8f72137c3ac47a1910e0ca427f85528e5b0f74216463f8c7e03fa30ac32907ba0ed20d6cb8f0359062e39687a083072a94553818b10fe190444081830c291e460d085ff04111dee0ce82088ec706e4107458f832e230a18bc3230b622a6c4ef8327095224ac5658345062e26b42c74729917a201238ac80b0e2a0a7a388c7f705b119fe41e867e855312bc15482ae8cff1e0c413439d8f2612d4353439b87360e7445741f7823207dc0e340ab815619fa374c8850e56144c37488850f260b1a385c46f0e390ace3c5823c855f2bcc57a81fd119207cc15782b28e0f266c44246e990ba2212355ca230ac228822dbc5d30b6d0806349883d05b2080424487830af11aa63fb857d085118c63d2849108a118b641e87288ae7221c3fb85730f8e10a230ac17f04950e3e1ca838f11210a4e35c829280d301a40e341f583ea071a303c7230fa517d63da898d0175167625a820083f30a2414580c483eb07e40fa824a8b1b0b4445989de8a1f31b428745758fce317a297c483049107060e0814685a313944ef82d1100114a65d187190e0e2ee45dd871117621c2c2f189070a0b2bf44bb41fb8c8a25840fd44d58f4a269a243c5e313b911ee5fa8b9913e51086273862c807f0f7401f43eb978e1c6a1f4cbdf0d550ea604685e70b250e9e2c9858d0bce0232099c87f078a04cc43f430993ae21fa16cc6930db90aee34986e6854b0cc43de41d5815a082a0d7c6b30dde1b920d6cba3090207b20adc209035a06bc02841338236054a098c84d11a6126208bc87f078a046c0a7403f807e1cac442405187aa216a01fc88500a221fc08b8a01007d045e028887f022e04c42238132807f21743038851119a20ac1a0883d110e0f1401f413390a2221447a83a70f26108435e86bb0886253441e895c8263280408b887f110a0144440885111ea0bbc3bd882b107a221c1e2803e822f221442f8117110e21fc1f5888500a2220450083db11ea0f1401f88510f5e0bbc445877b0d7e20a4300887f041619cc3bd8851110e0f14440836300ae056c00084bf0b02075449981770265045e442805111022664428885f107a0bbc3bd88290f8a1f1c44288950c0101fe282878280b31fd44fd405180a2221422487930d661a9a02bc89b12a9014643f84d511ea045c02883cd117e281c4428793050621fc1e68969069e082402c83d508d20e92028c11707b631b443f84d507b22804442879300a20f1c1e583a9078a11ac4438c45110a1acc3c9869302721b9437e890718222fc417e848117462c245c78a7f11f202bc0058a911536282c193880115b21b341a1871915be2bac43089e30bc62ec45e3871b0e3a24ec43f8c951102) (ReplayFast.packedGroup 6 0x101c223828307f106364ab87a7069a278c584826b079a12b401b8117110e20fc42e866f121a070c28a86c309561f2a0b2c87f14fa1ecc1688b090cb103ee42f8406812303ac50682770b6202bc045818915be128c3da81650f662c243ee89e30f4e0b443828a7d006e0f340c6885f012203ec36b86d90d8a0f7c2e289650b71024642f874f0122082a0c6c6b30e561e4c353416581d6283413b85b1015e022c0c48adf12ae1e9c1a689e3161221744de40918372058c0ab408b81160244223844911ae27641fd839c82bb1b3421d4091910a057444280910f6a128c05980b101f61b141ef894905b5057623a87b310fe2174433872b06a103ee28b86b3069e24d41c6409181d6283413b85b1015e09ac1a488610122145458487dd13c625b445f819711c2232c50682770349024644280eb141a09dc048826b110a216c23a879106761da2048c87f0f660632045c8850d66022c42e88b4811703ac23489f90682283413b85b1015e2c2404588850f6a1acc2518341093e024444280eb093e1ed435984a30682283407d86b310be24d4140834f08e903ee2d08783110a1acc23480fb0a2e125a07dcb0904ee16c4057818d01f61e3413f862881f71c1443087dd13c625b41588a23144224743e580fb038a1e82048c8870f8a1f1c3c18895083a1684239885f0da221d416d408b90fe29fc4ab8037079a218429c88c70fba278c4b6808b05c60c9c07a8a9102ca05742198090850709ac1a083cd07b60eca140c3c30da221d41da427f84e209bc0d3418d961216c40578a7d05a221843ee89e312da069410d83f481d712cc17d844f015a11242228441110a063420486bf11ca09fc14082830a76031424b83410a3614643c180eb06d910260c6858f110a0bec1a084090a3614643c1888707ba0f0c1d94409889e12cc224818d0cae17fc20c418d8b1e011c11082fb122a16c40578341015a2c240c687dd13c6238456f87a705a229f4460803708120f3413781b902ae05944d3458f889e24542d88a9105aa163c44287b3089d163e584818d0fba278c3828ad911c2256a29dc53b110912ce44282fb09660d041ee82da8967113c259844f0f660f3417d8341015a082c07086db12aa09bc1d744b394fa23e438287b30c8e2c244308ad90fba278c2c7895a887719743ee42fb889e0bec3d9888485f7113c17d843b11090bee47085fb15be2c2422785b1015e06343ee89e30f4e1c1417d88a9110a217c1fc443b864627e42fd80ad131610ec24f879d08160004496885f096524b6105820901b203840de8839006224b414080ca8cb31f743d389e2889f19644ee895710fe00dc1e6899b041e113a4eec659161229fc47c80af10c22b643ee89e311c2256a32cc88510ba1acc45a44ab8bfe1964255443b864610ec4fc49d784ee16c24b6cad915aa26423b4c7b310fe00dc13583cd022e1da4443495b95be179c2fe486180162b6436647a795b22bac430418d815a062410e83f483132b7c00586cf0d9a179c5658ad6830f06340c3818906090ea63958884868b0d141d443a1874206b22b1ca230ac62882235c7a7018d11464ad846b02a5024e1e383c512da1142014c0930051275643785f11035024e0498364938b0f744c144d98a26217426c49bd8a2613624d9c3c707861b923fcc0ad0ff104d609a86f293631acc25f45e598be31843f68397154a2a9c46684950f0a21fc2f2886b1101220e3e187508ae304b4441412b886a10ac414410f8256043a2b7c85d10be244a205c2490ae215ba201c40b088e0cec20145b593b626c447485b4935b02344d4c8cd0be226fa46ec66f0b060a5a3fac50d09c6240a143c7b1050d1f2e01b80c30e560b34353445f8c16117a3d2c7a50f9511ce44287b508e5191e05782d50b62191c54846c58d8a1b4437a4769895a0bfa2b5c33b088e0dea249c4930ad50dee0cf837a8ec3252444f473b863e1124132450398021da4601407f8a0601fa1bdc2c306f51c5e0ce819b09fa08f433c802f00951086428842088ff0d0423f4467910a119c3fa470591022a4432089988cbb175c4f144df8ec2137a2d0c7b511b9130e39d84c28a1314242c545078cba221a258c7050e2e23a45d844ab8f3a141c42e84b309621682116c323064d03fe38086ff045a12ac07f49a7879a0eca2a2c5450b7912363e58703091a15121c9c6890725266e0dc814e93332a6c4ef43938726221a4c5c3230a0227e234bc3df075910663348696871f22441c78418924b150406349238106248a48ac3230df711a44fc420d832e0832087c10f04791b7e33784e70c4d17f65758b008aef16042bb45e98a122712299cba30902279a143c66f050d131e1a083ae892b17c4299410982060422079c32701e510ee26386488213041408443179526220443f8a7f062d101e1f1826b13050dee215837a80cf019c0358152826b04d437d417d82fa17a443f4393892a24542fe431790d60c5a101c87f0236080a090c407065504360868120871b2214359843a8253044c09440eb81d60e341c988ae8cdb19b428989028a8b249436f413b828a151409d824e8adf1f6c2b743518d7e0d42202c3c3080925d60238a0c895b0d042564415861e1052217c6bb085d07961ed833b03c90cae215832a8f131e2443f454b8946152a4b4c6b311092576244871089f7134427d403b80da))) (q (ReplayFast.packedGroup 6 0x21fc14182690985200e3f28978898725e44698acb098625e40c1c84d0305192e1f18800895f2fd424089c085372bcc57a85bf120e192c14d4185959608bc56982690506130c4bc8185095d200633c84788ff7113c04647eb8c122372227ca91089e2202272cacb10d20c0c3f284e482632b2c1218ad31522220443f8a7f045a04c23f2c645117a1bda392c3c30f01179656585e5139a1d3442688d303ad12ce39287e485f7141425982fa86c70b741b1444f90fe29f4320844e8fcb1a6c08046c58d8a2f92087c8850e56043c504407f858e01fc36a410f821e2632398c731131a1cda324c6930fee18c2291c64909c6148c2a647e38a0a234c28282fb109a12644e64675909e19d23e5cacb0bca23144e6884d01191ece22e82bc8f5322fc138826f032518165d186048f4f22044d14731890a1cc239cc0ff11fd04c656f8ae712f204c426142438466090a178c73905e11e7639a885112991e4642887908f3321444b542ed847a0b1417647918e4e20aa37dc6fb04ed1e1e5ef84588ed71bec11647698df608ca39dc4090e751d762c088fe8ccb19bc481465b877a196a1f6c6650ced0c6e1f6831a8e972214395819f0dd2111c19d87d70d7e1e4c1a7820880f7031403d89008637088c18d4733856e093a38ac71504ed19c6332867111251c864908894852b0a5441b452f912a14ba38dc29f10311c5645989988dcb2fd436189c080ef08bc45980768d9f2e8c240871889a72e3c26946cd924e1d72364cbfb18151ac65fc87208d1f2fe460542a185421b3a005c00b0d9d196636486ce8c070a84366459180161b3223bcc950b21119664a84768813325423242318cb2221a06ec4351349029606e80a4845308c4114410181ca0402187c441061d010e13a8042865f1024443428384fe0a0a0d2c603034904a6197812882cb02a40b242a7854e162213fc27704fd0a3e14780c480ef01dc4ef45758f861a3a29fc46f0e3d14ce1a083ac89a72e5c2998be488a70f1c1da44118e56134a0a9c36102a50f5e1dd83d707690c3e1e08411061e114a090c291024114ee1e183c70db1014e2de80528a07191440244638aaa118a25dc53f0a06272424787030975121e2ba853b056e1ac222ccb8f1746120424341d98af6076422c46d98f261c52253cc5f18c221b41cc880482e7129c25181728daf27e41d3418390de17c40c145df8a7e140c2ef46c78ed626141a245df8bb2177a2c4cba313fa1622362cb99175a23f2302c4810c09191657a864515e51b0e081810509ed162624089ca84c7098c3f28588830725840c146b198be31842ba88c50fd61552173c63705cd19fe342824e8cc7230c402465d846e08f232cc7ef0f3114e643f8a7d10de14e232bcbad0691195626d82488ca716d45f244b1953612c2323c975045d0d264ed8348854f27f41534519972e1462307c9cf11f50ffe56983fe8a330c8c28c45ff97e2245a264c9cd099117de44d823c8723221c27f84f0854f272c15383908bc707a44bc45bb8b822fc45fa45b987ba155a16cc299019211ac01c82d88b63256c56585d68b430f8c1d64315972e0c52296c0830a5a11aa2cfc3c70c29163e3fb814086572e642cf42cb85960caa162c2c511d516361a083dd05b501a603780688b1702b442945898fc6093a29dcc5f0fd63182121c2770e0a29fa089c887047a1ea408982428a7327944e643fb95220fea28cc9cb072223a45d6412f825e08f2264c74d10e1118639984c88867221421987930e561acc353885f08c110ce1ed83290d8e19e405884330652227c0ee888504e609d435f872b0a321e4c353885f10ed146e4f188488a33221442e85130b75145619483db04d61632278c88706520db213bc27713be2004468822c89cb02340c189cc898723ec4bc82e3096707a420544b193be22cc11744ab939a22cc14043098612019448644038fee1fea161c8470e95068e161842b0346100a22fc7930f7d113e11689cc88771a4c3c986e488331ebc4d8440b95be2732204c36b11b60d9a1ffcae70a0901362788248807b013401e422f845e277c40088d113c90fee4eb8a9b10021c1453f89e482bb1b240ae407793ae01da1c8cbc9135d0d265e489b4866b2f2438d4327900612c2191c80317650c862f184b0862b178c5d942fb95fe25da171caff13710b5616a8ad685a30b5456c400b85aa002a057c0af15ad0ac60578ad8854302bc005428385c61622140c2e30b1509fe1718ad484ef0c8c2724233864616c2117c27709c902960528390845308bc1148233086e1acc40c426d8bee102a080c1010d61071618a87868387166433186550ca5024e1e18092821b0cd408641a58a1a130a0ccc5a1110904a60cc812882430b0c090418d844a0c820c4c60f110d0596072867e825f09b44a240b9817209c4016410f8e66117a07dc34107fd03ce14680c281d7127c0978a0f049102461a087d681171ba40458091113a2452048c08b110202445848a9305aa218456c87dd13c6256c4b6821b07ea238405880b308d203ac0878a7c81d727e419180f281232a4c16a82a115b2218458487dd13c625b44ad89eb04ee2384506408b910a03ac50682770b6202bc045818915be0594048808b01d6283413b85b1015e062456f818d0122022c2fd80eb141a09dc2d880af03122b7c3d98b090fba278c3d3870501f6) (q (ReplayFast.packedGroup 6 0x2b7c15086e916120d0c38c871d12761d2c349818914fe088c339883f13f2314c0a68a930946058c08e818118be21b40c78487072a150c3d184dd03ae0f9c029418188ca0ce43b0834910e225e441b8125130e1fc40e9414d97e22e8c4eb82a106861c6438e893b045e27944db897910e20d243b0833910ca119447684a717ea0e9c0d68736826f03f43a58091107e012c35987b50bf60f7439587930996198c3498473016a1124288867305b6114c412878313a2074c21a818902f6097417385710c7903f602586b311e2112433140dd814e2342048c04b0d66221c47884490cc5012e1ee887f00962e3c048804b171e08dc374827101ba0eac19f894909fa1dea06ec04b171e1acc1ee82db0892198a048c72d080a221c2be80dd0892024421440dd8d66198a025c87f00960d0419481890d26221a025c87f07ba012c06e82db089223ea06ec04b10fe1acc2b988da80971acc02584490cc5012e43f804b0afa1fdc3a5883f04ce1acc2fd83dd05b618541aa8379025a1cac3c984cb0cc61a4c4ae8711087611cc1148859104a1e0c01c855b0dfa1bfc425844d080622b433883f10ac20b9c09b85a50ced012e3748b090dbe28344eb8a7d045e0ac42d889e3008a2e8c42485e715be0a842c3874b08d227e424086b30f6a0bf460883dd18a6221c623830f08b621cc39587930cc611241eb804b07ba0b6c1a78ba3090227e453e85e70dbe28344eb8adf05421ba4584822f056216c44f18587110e311c439845b109221fc17e874b0bf6314c42884e7052a2a4c06e888707ae0f7416d8ba313f229f42f386df141a275c56f82a10dd22c2411782b10b62278c2c38c4710e6116c187884910fe0bf4629874b0862109407e883712f221c41a482c91276119419c87670e6e06b41d38aa5154e27540c0825d082e08243d188d681bb131407a883712f221c41a482c91276119419c87670e6e06b41d3865f0d321252025cbf10e3a24ec23283390ec20d244388979106e03d4460824d07e5011647585390e962364443883f04aa17ec1ee86e9008a012c1a0833f067a0fbc27e872b0f26132c3498407112e20143f4820b0a0e05ec33984b502720974173812d01b9012e29c88d9110e1d2c2fd85a108921cac26583f90f8e0e72022c8eb0e962364443853911ba20fc2fd86e9008a112447d404587ba1f5c45d847f0e7e0efc3e883cb029a0fbc27e89e9009610d410b8949058a0c6c066804491d7236443f88eb089223ee395857309960e72475c8d9110e21fc2be85390e5a1f5c1a0842891bb17ec39a828509520d043eb45398a7219e409385390cf2096c13586bf11b221fc46dc8870afa1fdc3c984cb12ba1aba29cc5390d7e198a2f1c887107e28344eb82b10bc608bc5498a7f0afa050644387f7014e127c0a0453981621ba4224877a8957283453e89e50a7212aa46cc3dd11b211e422486630d65236646c81070cf1236646c83dd08f2112433186b291b31afc3748663016211243bd48c181ea267407e411f833209243ed811e816b112449a80b48cc71cac4e944ab941a273433184aa8dbf230444242958dbe128c33785c30b020a52142c8510509235e04081b9004e2362468c6b30332127c12448cb912a17d2463c89508e5230605682210dd2082c39584490f261acc35342df90e20b7a366c6b30d4d11ee5ef847a880f1b54224840688cb263c366846491672e8c4fe889c913f09c413788388e770ce44e0889e88cb1ac4232873a91530ce44dd8864913f2fd4476837f10c921a6358840890cb0d4c3af8477063e1024287c6b10a1e1c4c432475992f226a42054727867213964c786b088f7201c34784e508f5164616a85908bc712c4168440b8c1e178c20582e289931c9c3ac83e08933201c3478c01180621a45fa8771093213244e042df86920b7a44ec4810e391c7e5d189c710dd194e1958652866b1c7c4b38334911b2fd4362cba30d8921be240834890a7120439b471589022702164c2fd0e3d08d6164823485bf1d8419c41c5838a0d145cc82de846708cc38a824289630fec4eb84b08a1f319c287446598ca1192358cc650a1d0c8e5cc832288ef31b423b43eb87d61ac219ac3350d6111be23786b08e3b0fac38e471f866a1c7a13fc27f132116d62da8be68e6f276c5f3473190a621fa2dcca09110912ae25585088b0f0d34367452382ba1b3a161c68b058509062e982408763029c21387308057015411b802a850b17ec44640b78d761cda03bc077048500ae13583db063a1cfc1d880b7047a01240158285053912b613583cd117e12b444b441d89461072091c01f0036048c2dc441d910a1ed4280866f014e121420e85870a460b1a093c33f024d01fe44287970e5601fa093c12703361a02433c3dd06520b6a32bcb970cad214e1e28361029d209641f878307dd10b61ed842c8d4711243de426d8d4609b202dc27500b619e23b0cbf105fa201a02dc05b0ec11e76429882489531cd4428844909521e72430c7df049d0be617c880690bf0ca4622485b92921f5a429c937105517ae41e85ea8f7b0ca43de483784fe2b9a402c3e3127115d619d892a827304e42ba463789c218dc07c471388b631122c9c9070e2624c20c1c8d30305130e5658a7d15be0a0443f89ad0b25126e44383291059090624d82408507221c1e1839084d32b2c53e827715a6) (ReplayFast.packedGroup 6 0x156c38084d10ea61dc40a481750c1a03e4409863d0bc219dc26a877505ae033c252413f800e221442e81110d6600ec49a8449110211a43c9834f0412248c0ce81b9027e0f1c4be8955129204e209fc7930f6a19bc35987bf08760b64172855b0ab213742a584fa8273114c413812b810a00fa021c8850462217419e8449067e27a41ed813900861fa413a8838808722140d280071102044443f844900760cf419f84fd126617ec173858304aa20fc49a834102560f6c096837504ba21744f487bd10720944021824912160e4a09cc885022221fc224803b04620d043de83db02721afc3f4813e8273221442e811110fe00ec118833d08920cfc4f48341110a1ef41ed883f027209d441c41398fd204e209fc693099604fa09cc7930d2604e2118c88500760954088887f08921ef41ed85fb107e24d40038881120a0eb435f82310076204c224811110fe22141ed83ad04e609d435f8905000e21742fd885910ae2204337883913d21a04096862f053e10ea118c66f02560df41b9812d05ce117c118428790e2063a136c2870fd6225210ac007110219bc3e0413f8a0e12d2088c88510ba044422481bc8223001c10a8885007620fc49a88810afa04fc003883f0bf622042bb888506521f240958110827f16043378141054604fc2fc41119102029c08281110aee1fbc2c0849f0cde0a8c27184b504da09641be83df07b618ac21c86ec842b221449a885d042a11240a6429587b62562149c48f0b6d085610a8885000e220401d857d107e0a5401d8885000e22041948292852b06940a04293814e17ec41f87f70afa127c33781a504920b9c3ea87830cf61a2421a82590fc20e241bb427d831626543c986930b390856442803b0fee1b62106c8470f261a4c3034201910219bc43d403b910a2174224803b110a24d43c986b3069e11d20dec79308ea1acc0de41d9831e12020dfc88109461c0c3fe8875076906f6395834e82af231c442410198a610cc22d818f174621c2075c84309a20694075403b889222143c9888702020f1442e89350d660d3c19488bb076a07642248101110e0f14442893511760ca442187930d660d3c3a7834f110e001c440811b033a066c0df81bd06ca0dac34a8085070a0e2440c823d0aee00bc1f3815704ba211401d81b483b300fc0428056836b0d8c065418f97e20d241f5805306721d843478bdf138504060038885110221fc49a885710b2063c443832918a62e3c0038a910bce2b7c0058a7d11f2220443f864113320ac42d886f9110a217458489e30642210c49a810117be1e4c6088bf109021acc3b5834f136e25e428c846f03b2300418181b50d1a080419c868f17ea2704329887117460f6c12a842306fa04b421a820d141a19bc239853d0c4d083656f8469130a1b5a0ecc88708b6311c6088885100e0ce40ec80528403221c22d8c53188e3044442805303b3067c3a741b5871215dc3a0410188920764443845b18a62e3c0038a910bce2b7c0058a7d11f2220443f864113320ac42d886f9110a217458489e30642311c60882fd036a2fc41008887110a0ca443f82550bf624d422480071102132c33784a3041a17ec440858110f61f0421c87db10261bc4080420d841a1f54173843510190836443853b099908065d184810ed621244db871d12f20b7c02941d986760dea0dac007110221fc442885910ae24d40c7c885099621442fd88850f261fac3d884e7096a258c07c86870e3506264fc87fa83032fc417e89ba829b1acc23a8793069d04de09488e6823b2a44440887f14fa19043b589cc820f0fec548888110fe29f432089e5136d030e19c805392761192003c74b000e012c029400780a60f7400386e90b1a219c16d82f5067a239c0dc86a91219014e442872b000e011644383c3110a0f744338107080a112422284410d7e0f5407e80750b721a9c14c879f01e2030c13e84f0800f001c2248052800f22140c081370e96011427a861310861cac4ca84110d26248c37484cb0f2617ec08e87f704ce0ca430a82930d660f5c1ad83c10f0623bc1a789b305b21c4409587e110b2085c1058209042a0e8c11181b5000e02541c7413783021a4c44284cb07ba1e4c395887f11e20534331834f07ba0114349887f0dd2132c478814d09ea184c421872b132a1e6c48987930bf619ac3bd8209026e25240dc83410c7e25f20c0c6e90ff228344eb891307ba22143c9872b1612221c62381070652116c30a88f10d660f5c1e0887f14fa08bc15885b113c60d3c5c786e91612179c4898adf0ff228344eb82a106860c84022874b110a1cac4218793078e207460885fb17be085c105866b0ef6088c4ac830508b21ff429f8c5306d224ec21085ff08c9012e44285fb0095053635f84b50fd211fc28341378d26210c1da845313421d4440981d8823b1cac2b984b5040103f64428517116102463b385bb0d91014e44287930e561b32022c885008a086c37486b30e561e4c331834f08920832025c4cb0e5620fc224889705e21f1c465404588d2012c09b833f067a13f402286b5171d01163a585fb012220fc09b834107de212c4278851067a0cfc27e80fd009621ac36f804508d21acc3da8ba305fa30443748b090e561e4c2658663112e02d42f18857042e256c4f1884900a600dc1d289c480a731145f884811746179c36f8a0d13ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2c33780eb040225cc2e28174807719bc470803a8253001c440866f110a132c2fd87b50946005c39588430016221c09480eb0b5605dc26e88e1043e20442a1894b0cea1e5409b4177800e002c44388851086005c44084a30f6a17ec265866f01d604a41e181770462174c3c085cd0d7e188431185830a5e0fbc0f1845511c21f7a0bbc0070402221444084a30e56210c127879307ce079c31d413790961552075c329078622043ed83af01d6000413881a68253002c00b81ab0252079447340eb91021f6c0008136802f002c00380eb002e22042be88850996210c28a8140802f03ac00b84470095005e003888101d62214265857d108605040038881110a03ac25184cb014e26340bb872b0cde00ec00587b5065207840038881110a03ac26580a7131a002c3da801683c3078410089730b8a05d20f0c881014e26342fd859b0fb60b6c3c188250d0a0f7c43a84390b02187c430403b8f6a128c0a1803b0a960b0c44a4177800e22040758885099615f44218177028106461ef82da82eb2634251857d0e56210c3fb849f0f360bcc0ba87830cfd05de194800b07860ebc138826f1072083a00bc8810cde128c19483c3075e0b6c138826f07be168c148842b08720964096837706b20d5c00b82ca81d7002c44385150016221c00388810cde179c56f8b090116221454884a318a605dc53e88f90e0a0b444ad89e30d9e09140f080ad05de2834083897904ce03ac2d5819113f2091a0f0c00715222c244408adf0bce17ec00588870cde128c629817714fa23e438282d112b6278c04586cf048a22143da872b03c228340838979050a002c44383c3065209141d7827104de0a44104428581d608042d5819113f20a141234267800e220444280b30a2e02c405683290f6a128c00583c30cde132c2fd81e509fa262412d82db0d7e17d42d18875102e07ac3e0813a848f2e8c4fe8bdf0b122b7c3208c11110a2fc4123846f074e010c13386b30cc61aac19c885905f10a1613684e710a218dc34d86bb07c21f7c3dc4245889209ea0f0c00b01162c240038a9102ee29f447c87050d9e220433784a318a622143da84cb0bf619043958843048a03ac10085ab050a1fac2738851084218dc3cc8791131a0f84319863910ae216429781e105590a165ef8bf105a2256c4f185e715be22143958c110f26099c35986630ed611cc42c89b70a6e25e42c4846f00860ce440386f7003612ea0c8c3c3110a1cac4408797021e15e43c0854681d7002c0038887110219bc2518329110a1ed4265859705b626341ef88750872160407583e682ef22143da80071102128c443866f099617ec395884300160a1c056851712060a1422488970fa613bc33a81911096187c3c7879502ee1eca143c00b050e112413d4287917e09c41378954850b0ca444082db0b8a1acc2d186f504fb10e40f58581027509ee44289690cc5062e2be88430316163a13ccc530085091e623888708b62e8c4e38c5303b10916223897082b70d1c0ad423580921b6a118c8810ba60cda10fc03b0efa278210ac885048627e43cb843c841b2fc45ef868f095d081e4fc844e83cb09bc11a415b888e056a0eac48f057506e65ef88070d1e1b9427541a593ca102a014c887078a046c014855282eb0a4c43f4153910a1ebc35987930e461a7a0a4c3390087221c623845b00a5002e005804282232e3c5d18481050d010e44286630d65002e0058449110a1e4c42e893508ea145c239403b8f6a280a005c03b0892221400388810086211c005820d0e460444391820d0892001c44081490bf6205c10a414983aa0f1c0a48449067613320a4c5750831044614285fb10a20d043e3821504fa24140f2400b8076010c34988850f26211c088887f000e2a442f38adf001629fc47c8449171e3044440814910da20cc2bd899905a216c437c81a5000e044444081490c6a00ec2bd80430d2622143c9884710fe11240ba86b30372054c1e3887f0892220419d88bb125604e4229803f048a091c13d8279016600bc49981510b96193c4bf41b9889221fc423869313a206e441087c2834b217449a885710b217ec2088c531612265410a89f913c6087c409822d064218fc4db88bb12f21afc18a8231053e160431a857b0d261e4c19487cf034a16542de82070bb10a7e62281d910e22e8c1a7827504e62552118c87f0c7e22ec35f89d1105e0ca40d241e5925610620eac6930f26211c3a886b282a70f1c2c083310f9e114c2ca803f0bba054a0dcc331034b21fc1e287310f7505d61528175067624120bac7b703c9052601d80430d2622143c98847022221fc49a89ab0d660d3c1f387510e9e25ec1e3899a827f11240d0864d0411010e003803b08922214440856b126a17ec02186b3027e214431b8285042a10641f38341125610ea09fc04317462e3c442856b10ba2c240038a91022229fc37d82d10b62278c42484810bce2b7c00583430e321dac359803b18a617ec49a887f08923044440813f10da20cc2bd8215136e204c4bc8871031e31143c9863f0652222c1a783b5007e021402b413f800e221442e811100761124440813f015a07540a483c7034a0cf40ba41a58076001c4408885022204fc056844910ba07540a483c7027205d63b1897d0325052622489330d6617ec41f885910ae24d443f87930d261efc21d89d105ca) (ReplayFast.packedGroup 6 0x794442872b004a009c44080a7110a02b4074810f12460a62012c7b50cde043c3fa898d069e19f444a80010d160c9401286db03cf20e43a7414d804e2204053888502ea247c0b2889502990716236818107d1070e4e381c5174612b453e414d910a1cac3c982c68293221433284e3119501163ff87f304c5010e442872b10ba009c0ba891f05fe1f1c3e2891a804f2214395884f1096247c443802710ba010c44086690b32128c3da85130b56070c15a404387860ca41ee83510765009e442872b008a009c12189f90d6616e2013c8850e560114440864103e21124584800715962214395804515220b5444385150bae148c4f183c3065205d44288bf118a61e4c359834f03ce29f43b5860f02920bf4040830d0b0a053456f8043119211a40134149910a1cac3c986b3069e2c24003817510a22fc4629814908ea2b7a0a4cbdf152229f43b5848115960b542eb852313c62e8c608811d05c61624237847b029107c644286b30cc507b653e81e79116227c10441e5910a2024359866283072b2c282818305f5078e48888188187221c349888280972e3c2948ba315961f8c22c846f01861f9402586f6818711645d180a9100e179406141e18b3e107a0efc481171e001c565822f0fb227945d18c530dfe1c0438185930972261c4e6874d10e20d243b0833906fe09e44328649030227e41d0873683bb28344eb80af11020fec2eb89e3161219b4312861b15be2bd41ff41d18f120f520d5c17506820ca444741a784ee1f640038aca824327243c2812081ef0a8430185e7159602ba02ccc45110e006c00c8bdf17462fc4089886d03ae1bdc42689790151001617b883d0d2610d412580f7000a093444c85430ac2257c02c87c280171ffc00540a9971e1c640544113971e2e8c5f88bdf08b211bc49d875b08ee047c20486b1131e0ce440388030225068e23887f70d49062e18a8bdf17e221c41a483eb0226270419c8bf502520dfc43281ed11da300460183030bbe2a9c363417582ea1acc4424177910e21fc11d85f682eb205c331888482b70a9c47489ca82831d840894121900e1d6c19c8477131e21a408fc31f08920992089c8710419041e16682c681fb086411540dd912a199200bc481171e2e8c37c85050e3211642378016815321c4240870b08b2201c39d404b90da1264061403d805e252201dc3bd07a60eda003c007110a217413d4017900e0ce413c400b8aaa1cca003c03d10fe002c00b8515110e15f441f8007110222142658140802f221401d80ad0f6a001c44084a30166145c058803d10fe005c005866f129208dc27e825b0ace012c003800b110202b425188850f6a145c337823709fa096c2b384490175012e16d83df0b4609f443a403b807615ac00b403b802e012c003803d110221fc07e8113007603f423a8007110200f443f8887014e19bc25185fb0016005c1868107110900ee06e800b078e001c440887f110e029c2be883f0cde22143da85fb0e56132c35780a9131a166c28884830cfa1d143a18341102616cc22b87d503e200ea089c0fd000e00f443f804b110222ec06ec8870bf6221422482f101b9041e224841d05e2225404088e110fa159c08f40fd800e00f443f88810cde128c2fd804b00160f0c19483b307be10e42c180fd08920eba07ec8850f6a132c1fc88cb131a078c2d140a9910a1abc05488ca8117023438f4043974630444bc89fd1166010c19c88070e3e0474046407190fa14c4233404b801609c4025826f10721d3c442404b8016001c440803d10fe012c2fd8885002e01c41378271034501c617880dc8097002c00b888701fa22142fd804b0e6a2144421882a8097221c01e800b002e03f4137827111ca2c2402580710225012e17e8bf1000e21fc62985e7110e002c47286bf17462a4453e88f9110219044cc82d1011630444428adf12b6278c367810704de09c4472804a820f2834083897913fa22cc02183390ec21c7c39585b913f20e9c24d8585023203d207ec26f04e2111c090404b80aa044a01ec0fd007a111c025403d801622fc44287b5000e2204251872b00160f3400b830d0d7e16e401e833f05b60f7c2d1887503d6056c0568517110219bc09d858108721e220adc00b04de09c44aa40f181e2221209bc79308e503f6443800b002e0ca41e840f18d66198a00bc00b002e21fc1e68789002e21fc0788449001622fc137827109fa255201ec26f006e0f5401e89e881e303c4005801710fe22143958843026e0f34223815b068e0ebc35f80fc826f1d5444287c70f8a132c46540f18016005c1018886802f001c440888501e2002c00b8515093e15cc0c540eb97be272c075412997be1ab436483390e5e253c43240f18016005c28a888681d70cd44e0818f00a617042b4403b9102215412781d10579005e01d84470096221401d8449088e001c44084a3002e1cac421800b110e0f0c07586bf0d761af42b685cf06821f4c1d983df01e103ae01d8449002e03f407583f481e322043378623087103ae4438449110a1cac3da869f0f2a03f410e8673065211042228449000e220425188430bf619d40ee81df0fa6212c31286230a8610e41ef87ff08460dcc2aa82b7071203c442085770a5a07fc127403b910a001c44080170e56210c26581290afa029c01d8141000e221400b88810946132c09480a7131a)) (q (ReplayFast.packedGroup 6 0x11a458484490e9e27e41a1877b03360094442800b0f6a000c3598793000e198c05a82230e560d3c3a7819b0892078438382170ef61da456580af0c062e3c584834308d227e44098857141a009c442856f01e1009e56f848103ca30440ba885117e2314c427884b0d26248c388843b0452068c16c887d0dfe03fc4c389310ac201dc2fe87d913c625e41908315004e0ca44cf861511e20f5c5d18355013e29f4182837901521c740b48bdf1526077a013c4290b5216b41f64025910e311c22d8329024613144cf88f101ea2e8c53e826910e21c6413f851b031d002e44286b3001622143c9872b10ba1a9a005c58b089203c2001c8850086000c0058adf11c2065c312861d043605cc31485170701002e00183dd00862c240038acb00160094005888503ca009c02180030f6a2c243958007159605d4427884b123e112444b8165035601fc3e388cb112a27e445584e303320b1c08380830d7e1e3c3ca878d097229f413b81a7081625e41168af51526185c2518149015a2492012c2f50ff20b6c506833d11ce13f441c820b04e21b6c4e2816f02be29f45498aa50c8e0692005c00300860094506800b0b15009644280270086000c3da83dd161230440038acb02ea21445f88c5313ae02bc005886705ea1fe416d8c45067a239c27e819d1072082c335821707aa04bc02086db0446271445d865b174605bc0af8a7d07920c145498aa5045e27942eb87d90306273429189fd113a24ec0128501021226fc0458120804b00c449180f28017112407840038006212c4278885004e010c44080a7029a215c0158adf008a11243208a91161207940038acb021e27e412187d9081625e447b821d1096213c442872b004e2204053814d10ae204c3228af50c32186c30b800b015a16fc0f484490086079448f87b50946043c21c80350ffe26fc15b82270ba615343868895096e00e406a40039096213c442802700862204053814d10ae00ac56f804508922c240038acb004a128c087805113f21ea40018a0d024a17a2012c0271102029c012810f13f10146003804316122a440138881014e212c4278885029a215c022802b00a22b7c22481e51596128c08781ff13f204943fd4051941a043c4fc84c28057112444088e10c4a199428b8474804b212c4278027110a053442b80451026001c5658a9105aa220405380431612079439582430006175c0ae89e3064e0c8c012814d102611240138881014e0794442872b182205d44288c53123e283433784a3021e02b44948035062600ac056803512522204251866f110a1ed4224891f086a0ca427f8191087204b430f83770aae09642d1877f131a0294492402b988a00ac3da877f131a22ac27181b8805707644e38ba300561e4c34989230bd626ac3fb83a3040a1c0c15d4025804a2bd432288d3117a186430d8617001602b4092849d137e241c00e80350d220634285402580862c240038acb15220b5412185d713c60c8c001815d064e053422488810c820794442872b182205d44288c53123e070c437833500a20534409888510ae11240138881014e190454880430e5630440038acb02ea21445f88c53109e317c630871310da1fb41cc893b05721bdc403833910ca23b45fa89c10e6e2f7c040807116121ea4015802480e31ed433784a3090e1fd41c58543131a145c44a861f09ba01c434586830872231442a86eb096d01460ec8c450652145409480071596105c3b0833906fe21940c088530c0a29f403c814b03360142094cbdf0d8a04a43c986b30c0a0d3c0f6418d8f2e22da092c84b109e221439580271102029c0a688571026191457a86190c36185c00580ad15e607cc2df884d03fa07a422481e5123e10d421c83df0ffe063411383e5098209842a88521024a22043b28855049e084c245887d03621d3a092c6a101de04941ef85650c860fdc16d8271129104964df8907006a1a4429285ae8017220433280dd0f6a128c3bf86850872002c2a140459102288c51081250cde128c4c3855f0ffe1754022870913de10e20dcc0831249009653e86048007010c584800715962a4416a82430bae278c0ae8327029a11240138881014e19040f288850e5630440ba885117e2314c48f830d17be009462f8c610e2621b43f68397073203d400182b90dee1c2c49d821d0a12023419181c302b627040dc88a8804b0c345ef80431612001c5658a9105aa090c2eb89e302ba0c9c0a68449182205d44288bf118a600940f887a9089e087c1668027110a1acc0ea421f937e2724046870b0646056c403833906fe014c4328c4511da1454446421d941a128c0ff41d58fee1c0c0ea41ff815a2294442872b123e1ed4337810f01aa225445c898d1156138c04185410191035605680010d160c9406a80d90db621da0f8c025114a0c3416680431612001c5658a9105aa090c2eb89e302ba0c9c0a68813110a11240138881014e19040f2872b182205d4629884b10a2247c50687b50cde128c08788110fea26341a7867d112a1a2c342868312121d2419282cf09ae112c0f881050d86157c2ed85430a12186c30f8af5087202341ef832303860b6c42f818e83e32204251866f15220b5412185d713c6057419389bf049e0c1c2c0877308721c3c2b183df0de2142416d8ba3011a0ca44fe89c7188a063a012c8a5059a05340138881014e) (q (ReplayFast.packedGroup 6 0x2a9c435887f0be617c40be804b076a0eb41e386bf110a215c42c87b50f260b940b584dd12a10256078844904162214021404b81e2112404a804b0c820bd4440409581e2221442e809908920f5404f809510b5027e07884491102190445f887e813303c42248013002902560788449154a02cc4c9815f0415022e0cf81a100061e72043c7b5112a02ea041c5170a26082a03fc7930d661a7a03ec003088620aa03cc0071596283425887d900560b8c43584aa80e71fdc36c407181fe1d72035c6b30f6a01ac2248935027e000c038888700c6019428685110f0620f41f740718666222a035c7930a2e01aa037c2e312f2009c1404015801a00542e3406b926a19f2033c5170ca20822032c1371109018e0cf804480c3114443f405d82f211f202dc3df07590166039809901422242028c19b0089013e41e88d51285012e43f83cd0f1101061a083db05b500fe030805d038d00660328018807b0aa415582ae806702b41044017845e220454886410349001619f88e6800705d44288bf1086a2214001887f14fe001400d801f118622f418486b30df6005c003887f06122e3c53f88f9159602bc30185d70df2045445e801f0036314c04081cd15be0c4c3ec8505064200cc622804104aa0f6c3f3833d009600bc41c81cf00c201bc1ba401797be010c0278017000e21fc1848481171e29fc47c8acb015e180c37d85d70df22e8c38c88850f261cac5ef86b3022a22f412f8c11033a065c56f87d90a0a116442483eb00a2094c01e83dd007e220454886950ed6126419c827909ea17ac4d5816707ce0f1c2de814e80a306740cd87930e5617dc41c888712fa13d42f583c702cd005e00b87930e5621fc003811504be248c27a85eb039e059c1e38066802f221c3d08133082601440038acb11f202bc37d85d70c0630441ee83d915221dac3078187002d014602f8556807b21fc031803d0095013e395887f022a10d412a83db0fce012c19e81ab005e079a025c99702aa017c1ba4041971e30444428ba3109204444bc8b0910ba23d424b403390fe045420b8133003301ac0e3400580a22e3c0018a7f11f2001c56580af0c061bec2eb86f900822a443b588850d661204440887f182205d44288c53109e10d43da846913f2012c234800310fe221442884350102001405689f5058200644b7879f08d601f406880db05d5006639580ad08d222143da86b300f21a9c22480b512aa00bc497400590a2014423489f900822204251866f110a1ed45c7800314fe23e40038acb015e180c37d85d70df22a443b5848110fe30440ba8c53141a077419080590f3e01e4584800500320074466803301ea102c1a28117062a0cac4438c45031e075c2a581430e5620f449e400580a2221402c879f0082220433787b50d660bdc078844910ae20541a7867d0e9e066c0ce8005000605dc03c887f08ea22143598851109e10d401c802f0a8a25544a482ed01fe000412984e90e4210fa002c8ad0006001c02c80bf022e311444380bd00a22e3c53f88f9159602bc30186fb0bae1be4020888503ba0c8423489f90d6630440ba885118a610d407882d309b2011416e8449161206740cb803f02620c5400284530fd2016c3498c5f0f0a0c4c1b887a5009d016e02d8110800b014407888130006016405f8117110e1a4c41e82d3110a1e7c0208881094619bc3da86b310fe10ec0e986ff04ba0012025cbdf0e5603c402184d9008a1e4c22488571012204c05a8b09033606740cb89e315be04c419087d900e22b7c5f880df01c6012c129833d05d2021c044876c80e328340c58ba307b61a8c02d87e900e1012e5c78a7f11f2001c56580af0c061be443f80570566221c622804a80f3221442e851307190166442808100a211a400186b310fe228c02c803901e20114224819b033a065c41c8177129204e44674059910a11a402184ec80a3014422480f080a3000c43f83cd110a1acc45f81d104e209bc058819d12aa1d3c45a4041800e2b2c0018a7f11f202bc43f8c11110a05d44288c53024e01140ce819715be120437d85d70fb20144224885d006a23c45848a0d110e05744f18469124627e403c833d129213f438b802f1146085c105852301920254020876f117d01061118ba310fe23c4622888714fe001c5f88b8f109201041e5841502a22f7c02c811302c6228425383170151010600385ed022201044bc4079910a000c02887b510fe112447888871026202435983dd086a0b6c22987930d2602d40bd81d313a227b412e815880e31e4c0614051910a1acc3314045910a1acc331874f00871acc3958793069d01062818184806b112442e87f880572834565840b12f223dc013c6450e51002e322884d137e0f9c24785d313e1000e442884f10961cac00187930d660d3c0058881004e19243fb869312461c4421d80a705b21bfc331866f0946055c42b88130d0611740d180ff0dd6158433b85a70ba1009e001800b02ea2144443832908b6311c5c78769000e2b2c05786030e0a175c37c88850d661e4c240872b1822314c38387b50cc611a4584844913f2278c0df8321004a009c5848007159625e43ec8adf0379009e18a8101031e044456f832b0d461fea012c645109a206a005c0030ed2001c56580af0c06221439586b30f260d3c2408b8f182205d44288c53086a002c50687070cc6) (ReplayFast.packedGroup 6 0x343c58c5301b500360038251005a221c6238c1102a62e3c5658adf023a0032018c88509b2002405680d9041500be36d80d3005e1364442402f815a0574105821102be1124220888707360f0c11f80fa801302b40048039110e226c017804711e602e401880f517be2fc4450800715962a4416a888509b22c245d187690e0a035438585b113c62b7c3ec8c11003a228426c8b09119225e415380e2805f018c5c7888509b22c2456f802f14fa23e407b8343000e2b2c05780090072221c44d8c4702ba304438287d90b62278c1908481023a0b8c18a800c801f112445d400d801e0034629845b026621c41958ba3011a09d4024831d133e0a74220803c805f001c0048039110e226c3c5876900c61c145d18481171e221426c8b0915be03dc1a18719159602bc01783c5182202b4623888718a6116c025805a80c7221401a80f080b7001c5658adf0fb216c44f18112809702040da4039910a13640078251001a02b40aa8003107a057c1108881152200b4224874f034200440938c5306820a5401c8449107a02b4138803101ea131c08086670d26118201cc6b3124600e443f8a7f113600bc622888509b22c240038acb05aa011447c89990b62278c2918ba3107a30440aa8adf171e012c24086670d261acc3b5884912760c9424680d110e20d24031813306721f2c07980b2807319243fb82d8805b20f40aa812f01ca01f2004c009046a09d4453887f009202ac01c800f04a200340aa8003110a016c01683db128e01c4098895880e3003c006888702a611244cf402d8f261a1c35b802c80b71e4c304860b088612d4343802d885a1b72008c155000620f402787c7024d00260b28881015a221400484e10eae05ac0a9800d016e02b4224874f10ae216402d81a100e10026006816502ce221405b83fd02d2002422481528013059c1fe88850f5e136433981651102004400782510006239c02d81a101f206546298009084e09244c6869b017d00260a9888509b22c240038acb02ca2a4416a89f9048616c44f1852315be1f6400187af02ce19cc440805b0012003c00888e7015a00b4112821910ae22ec1d6882707a604d4018892905320f24062824b037606c4185882306320c044444135910a13645848c11174605545c784810c02106435980ff1092213421d86e112f2221c6238161026901c63d784d900061acc25f807108a905ae44287af09b2000c35f845502a60f9c224874f10ae21642c081a10e7102de0aa8003128e0ca405b888682d322143d78881015a055400186bf1282054c3a7885710b2068407c80ff08aa1a6c44a413590e2116c07540bf826a02fa0b3c0ad110a1364105844902a50596442803502a5058e0cd820882c300e428f877481f70554001808b01f60db20afc1550422082c224808a82bb02b42228225041505660d0874e82ab1cac4424151910a13645848007159616443ee8045064e053e23489f9005505363a3873d024d052e24782408293221c08d891882831eac32e4021910e1fdc41e87930f8607544d5824e803b008400e8887047e0a0a09dc7150646056c0484117822e064a052c3490669013e052804e80fb029403e4121814a0482089c0a5022503ae05280ea80a702940294139814a219209bc0a503b104ce052818e82630294254412f814a18b2095c0a5129904a605286d4824f02944144125814a20aa08fc0850f7502ce1a9875f0a1e02ca068cacb0fb203442058af315ea233443181fa822f09cc035407786921202013c9d7015e175c2fe802700ed023e0038acb011d043e56f8acb0956043a088cb8f10fe0cac0468631040d005e00b887e821f283404680270985043628c853e82130d2419a410788de259c29f4101851a0a3a07ac081061a032a079cbf1035a214c5fa81c481b72e8c4fe8c11171e12040a980da81c7201c06fc3390e5e030e623888718a6116c06140db8cae0052047ca7d10fe09dc116808e81ab0574240871881a31d3402289cc819300fc0348422802b2e8c5c7804b028224ec00a40c38eb6030a00ac75b0029030e27280b2811f1f643ac40158e4e02ca002c08f07560012009c013002902ce05980a508ed02fe00184c8805708cc0154095800e025205ec8e503a101fe03f888480cf112403340bb8cc6221205ac19b0219021e0438884802f29f400b40b3823e029420440b181ce03a42004029805221fa052c0a5110a1aca054c881094619bc3fa84390b062632052c0a5110a067c1d484470f26198c033867c814b22143da40a187be0b6a04fc6ad06b9026625187b50c561bcc0f5813a812b0d7c1b082391072072411e40638ec20832025c48117462e3c5f888490e3a0fac17e8786808b2214078885d00960114440864110fe03c404c844911360f1430883af076a010c23a812b00ad012e03180f1126a221c02587c50f8e1e4c0ab404b910e20f402180f1027e000c1f7404581e2112402280950096068410480b30162252204ac88510ba03c2025c09f110a01141a0886b10fe15fc02580f108922a940cf819b10ba215c42c8935000620a441e8887066613f404a81610415027e0788449041202c40598885008a0d0430884f90006221c41e83ee812b2a9455385f3107a20d444388930aba10dc23c87ad08c61afc4ea404581e2011442e8884808b011407884490006068404a8aa502c2)))) (q (q (ReplayFast.packedGroup 6 0xc24007811906ae00842cd84a1090a133c2e480c7025a05fc0e04021805a09242248257127d006662280190f5200dc224812b018a00840164019974613645848007001222f456f8acb00162a4416a85fd13c629f447c87050fb225e44fe8659069a1b3c440801b003e0c4c6298c1100760ec40998019138d00ee0568923018d008e16d8449005a12140048341005202b401180ed0a420ecc1ea807513ed00be4438283082e02d41948695005e112409586090c162634330828b0512125c46f851d018100ce26c8b09000e002445e8adf1596002c53e88f90e0a1f644bc88810036007c1898c531276014c090833917e200cc1d881888073003c003840f17be1034622800901462b7c56588bd0cb22a4416a85fd09b22c244f1834d1102314c35e848513f2090c3ec8979064e304401c8589020e014c19c8033011a113c3d48449010d00ce04880390d89008e491829880330474046400f815a003c1a08329003a221a007c4d90012097c0aa80070006003c443800b110200640048309000e0024007888702aa008c56f80071596002445e865909b2003c443800b15220b542fe8b0913c60d34440801b003e0c4c6228c53006602b422481630f5229f447c87050fb225e4193803b04a2121411e89f9046e30442278bdf011a0c8c0ad810700a60ce404886c507b6248c01e403b89b22c240038009117a2b7c565800f110e002c22487a914fa23e438287d912f22204053803f0076136405686db01c2057a01dc3c909b22c240038009117a2b7c565800f110e002c54882d50bfa278c32c834d064e00cc056816307aa00ec3d4801b003e0c4c6228c53047a000411b8c1104922f7c02383db07b216240af81070432014c18283390122201c3628bf1011a109c10340478012003c4438923007900fe26c8009089200cc056816307aa22ea011c08b1246072a00cc7930d261acc49181cb00320684045885910ae008c039895d1032004407f84db01f100a60cd810a804721fc08a8060801f0024019811902460e1c05a8881004600a41e183d506de0254128800f005900a641e800904be02b40aa800700061e4c3598923039607dc0d0808b01f2049c01887c50f8e01cc4ae865480472b7c0038acb001222f432c8a9105aa17f426c8b0913c60d341c38119003e006c12f81550006311c01187a100520cbc1b3836b17be2e3c34a83c70a761e4c24083210126040c4fc84eb011e113c088810d011a270409d834b0186027c4ff81ad17ea06bc26f8bf0807b001c0644033800e0674019403984d609541ed87e7076613cc21284310a4203f4036805f0845008e0038009010201a400c803f0232051c0f7801b004607d4194830f01021364056882d06d60d9c1e383bb0d2a057445787a30196031c249403380ea072a012c4d301210086304860b131a055409f869c803b20f40aa8003024e0564094400b815a08840af400980160024012801d0072221c41e86cb0d821b4c36886fd008e221c41e888509b222040568021090a00b4224816300661e0c12b865d08c100ce26c81550006049c0d08032804315cc4428887124613640568155007a04a4010844900aa058c0a0404790fe24344c087c7007b05543e28156807300e422481550016007436086d10d4d00e6005888509b202b40b18329005f004c49f401d910a13640178039007a00e4005802f04062214359879309b202b40aa80070342182430582110652007434989230fee124409485ef13ee1b9c16c844909120e8c07683b901ae033c01d8443009a0c341888059097a242200ec02f001602b4194888509b200741dc8469008e0a6201ec46900060554093883d0836002c1e180ad0652011c05882988073002c01780390682221426c803d08d2011e1e180ad003a0ee40fc807b06da0c2c18881a9036e084201ec03908d2002c0568299003a0ee201cc8850f2605543e387c502ad00be442879302aa221c01787c70f8a055a017c885110e20f405681550006049c09f8128804b221401a80f0801b314c09c400b8012002c41c80f10892221426c8032801700bc4438333110a136400580ad01e200c4004800d188e11240ae820b043200e444284d9110e0ccc5848b8f000e2b2c548859106860b540188a7d11f21c142d889e306422b7c3ec879318221afc1398089010a2e8c240811d10920b8c438810900ee00f43fe8025011a06b42da809101bd00f62408449110e311c60883b506da314c04b845b070603ac0408417061e03343d182e080730ebc44284d916122e3c0038acb152216441a182d514fa23e438285b113c60c8456f87d90f2630443598481023a1ff41718025062a02341958c5308b60cb4075400d910e02b444284d908922c245c7800715962a442c8834305aa304456f820f032620ec00683c50236057411d806b06662e8c1da8bdf010a12043b483cf02921c64382809b03661f642d8883115e614144bc845909a6043404880de8063112426c887f00ae0f140358333023d00be0788449110a1e4c26c8009015a0554001883d027e064c09380010f8e055a006c44909b2045a005c885006a03c2004c009110a00d40784009800e2b2c548859100120ee40178b8f110a1364584834302ba1acc16a888101ce120407780e904a22b7c0188449005a08544438c470fb216c444d839f13c6002c1908979062a) (q (ReplayFast.packedGroup 5 0x22140aa80f100860194018813f0a22003a00dc881110a127c0788793003618243058443103e12d434388e3103200743778ba2803b221426c8b09000e2b2c0048a0d13ae02bc1fd85b113c62e3c56f87d901e2215c3c9801b0c12182c25a8881093e110c3438819103e238c0f58859053625e418a801d188e221c5488151182221c42598c5308b604da00dc01b110a03c422484d90086082200dc01d110e03c4224801b003a311c44388850f2603c4224800911022e3c5488adf000e2b2c50683fb0fb2136458489d7015e16c44f181510cde30440228003003e2e8c3da86b308d221244fc8c5308b6128c240802b10e204cc2a787790042206a00dcbdf003e2a4456f80071596002450683fb0fb2221426c8b0913ae02bc2d889e302a2006c083801d1822011423489f901be00ac0124021910a1acc0aa800900ca1e4c3378003020a123c1f3814b0dc614d4343814d00ba037200fc19d03360f6c400401d910a1e4c4408155014e055c440888501e2112424f84d901ca000400881a100a2239a00dcb8f110a136458480071596002450689d7015e0fec2d889e315be1f645488045029e146200cc10f138d002e23c800b110d003e0088886801b05540018533024d002e0aa8003107a14ac0934009910a1364056800902aa000c007841b00161ae435b84430fa60822005c0ad00121d3c05d400995be001c5658009117a196426c8b0900162e3c1a1800f0836007c00d8155008a000c0d08125024e00d454882d50bfa278c1908019174612044248c110ed226643ec897910e20d240068417110e311418987c50f8e314c00a88950c010036004801b003e003c0aa841b000606840058b8f15be001c56588bd0cb213645848343024a00d454882d50bfa278c190801909022e8c4248c11008a1da44cc87d912f221c41a480a50d661f4c12f8bdf0f26134c04883390e5e00344a981ad011a273408e876b14fe078c34a869310f20e4200cc00302aa003c20d81a1024e0d043e9819d03360a52005c00f08361364004801f00360554001802f09b20024056801d068200a400c84d91612001c00488bd15be2b2c0058a9105aa17f44f18659069a02b400e83090036007c18983410f8a1f1c01c802d08920104367800f081e2f7c3d48a7d11f21c143ec89790b12041c44080a1013a30042068c450146314c12f8c1100a600cc19c8103100e10645f8401980320f2422083af00260f5200cc009015a00741a084d902be086400588810612057401180ad09b2057c10c815d09020024184800f0836055400183df07b60f4c405882300320024056801d068200a426c815f0ce61f1c3e2800b1102) (ReplayFast.packedGroup 4 0x2e8c44284d91612001c5658009141a275c05783fb0b62278c078800f0892000400288bf002e27f443f820118a61ed444084a310ae21645488adf0fb205443378c1102aa05142a487cd0cfa13dc293848713f2006409940038026003400080091102128c337888501e2003c2248005117e21fc2d587b510ae21640aa800307861e043d385d1027a151c3798777112a18342a7814303b6203c3a94013910a03c400784490012001445f887f110219bc3fa898d0152029c3928886800b221426c80f1001e09bc22482711072239c44280f109b200340048001001e09bc1388839000a1afc3da8449110219bc0b1851701421e9a000c00911020034251888501e21124007866f09b2004c00086bf07aa02f40cd833f00ce028400d4001910a03c400488810cde00343fa84a30892003c26c88bf10fe165c3ed898d000200744408885001219bc3fa80f1001e112445f887f11760f0c443859b0342004200ec06711ce0cfc34b801b8872160404c400d81e21124007800d057e221a006c88511020034000801d0886006c24f887e803b002400d888510fe220433787f5000622040538885093e013a006c83d01e2003c135844907b600740d0800c803b2214078805109b21124473401b81e2003c135844907b6260a007c8850012220400d866f0fea))) (q (ReplayFast.packedGroup 3 0x3444285110a1a0042006c88701be221426c8b09000e2b2c56f8009141a14044fc802713c6000403c8b8f062a12045d188710692024439b81ad11e2043a002c19b033a0f540008479127e05b436d86108007112400488850002020c0b885170cd606740cd81a115be28344eb80f7000e2b2c28089f9004e136458489e3069a30442518003110a0684288850d0021000e4438c470c9611e45d186cf07aa2e3c2408849000611244788000800729f40d3806f10e20d2422d8c53002a0a5c13685c3085d00064428009110219bc3fa8003110e0004288800503420042002c00101e2019c4424001800631144438013001a) (q (ReplayFast.packedGroup 2 0x41048449121e055403f4001910a0554000890f00fd00060d088850a22143422480830002001400888868003221426c8b09000e2b2c56f8009141a14044fc802713c6275c07b834d0002000c5498079064e11240d08c11171e120418a800d089200040ce819b07c6068433c800a801b2e8c4388349066a) (ReplayFast.packedGroup 1 0x885000213640018449008611d2001c0bb0d650006000815500c9000644284d90a2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804400020a000008000008000000000000880048000001820040020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804400020a000008000008000000000000880048000001820040020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804400020a000008000008000000000000880048000001820040020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 42, 53, 59, 60, 87, 90, 103, 107, 159, 183, 205, 207, 213, 230, 234, 243] 0x804400020a000008000008000000000000880048000001820040020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

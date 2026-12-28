import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc54839)) (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a224447889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14e29451883) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e434859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14227c1081f)) (.fork (leaf 0x1101b1) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e27c4781f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x10f1dd)) (.fork (leaf 0x13623c45883) (leaf 0x134838))) (.fork (.fork (leaf 0x109151) (leaf 0xf61cc35863)) (.fork (leaf 0x1722dc59897) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0xb956b236))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x103145) (leaf 0x5)) (.fork (leaf 0x1ca2b452825) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x120890))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1942a835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846e8a1)) (.fork (leaf 0x10e18d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f636c5d89b)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f22e45a899)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb5563234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12e25449883) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021c436851) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1111c5)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x10d1ef)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d439835) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x18620c21803)) (.fork (leaf 0x1622b45588d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19a32c6288d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15a2744888d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c48851)) (.fork (leaf 0xe618c29833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x101147) (leaf 0x5b036)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ea2d459835) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x17627c4e89b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1422744c821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce39471863)) (.fork (leaf 0x19e27c4780f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16228448889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de33c4784f)) (.fork (leaf 0x108a0f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1c629c51883) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2d459893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xea19431845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45582b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0x13a2444688b) (leaf 0x110619430))) (.fork (.fork (leaf 0x101153) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc53897) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xba15426845)) (.fork (leaf 0x1722d459835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8b1)) (.fork (leaf 0xee1a433847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844f821) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2444788b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1101b9)) (.fork (leaf 0x1021842e859) (leaf 0x11b806))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f470881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744d895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021fc3b85f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc2a835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x19222424809)) (.fork (leaf 0x1622b45288d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43584d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15a2744680d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1be35c4f897)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2644b893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x73066)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b234464889)) (.fork (leaf 0xde1b435863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd219c32863)) (.fork (leaf 0x16a2944a835) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43b869) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c456891) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844e821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c718c3)) (.fork (leaf 0x11218f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1be36c678cb)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc4c839)) (.fork (leaf 0xba1542681d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da394718c5)) (.fork (leaf 0x16224446889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x110a1f)) (.fork (leaf 0x15629c51883) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61cc35863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19e3346588b)) (.fork (leaf 0xd618c2582b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623c45883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x17e2e45b897) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xce19431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61d439863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744681d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722dc1c837)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1161bf)) (.fork (leaf 0xee1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ea1d432835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8a1)) (.fork (leaf 0x11218d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3945a8a5)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a839)) (.fork (leaf 0x10aa13) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239462865)) (.fork (leaf 0x13625c49883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c434851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x114a27)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021f43685d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62d459893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca19422825) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x115197) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x15a2ac4682d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba3544e895)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x10f195) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x10e1d1)) (.fork (leaf 0x1e61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232462889)) (.fork (leaf 0x105169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d44a835) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19631461883)) (.fork (leaf 0xee19c31847) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c456891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844e891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10d18f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc217c2781f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da3a472865)) (.fork (leaf 0x1a22c448889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3983b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1d436865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d439865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x10f1ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f62ec598ab)) (.fork (leaf 0xd619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e234467891)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c828))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x5602c)) (.fork (leaf 0x1101a7) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63dc79873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1942a845)) (.fork (leaf 0x16a2cc52835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1dc34867) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b42682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844e899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10218428821) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1d439863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744681d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x2022043f879) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1762dc59833) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d432855) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14227c4e89b)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d236464889)) (.fork (leaf 0xf61b43582b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15623445883) (leaf 0x10e615266))) (.fork (.fork (leaf 0x106151) (leaf 0xde1ac33863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xee19c23827) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b839) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x14224447889) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742a84d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x14224446889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x16629451883) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca31461845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1161b1) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2582b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1141dd)) (.fork (leaf 0x15623c45883) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 23 1 4 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1aa2744a893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x107145) (leaf 0x85)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba3346288d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846c8d1)) (.fork (leaf 0x10f18d) (leaf 0x114621440))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1722d44c839)) (.fork (leaf 0x10815f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d2394628a5)) (.fork (leaf 0x16625449883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021c436831) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1121ef)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x104a07) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d432845) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10d197) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1cc32855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12222408809)) (.fork (leaf 0x1da2c4568ab) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x19a32c4684d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc53897) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239c53867)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x104147) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232462889)) (.fork (leaf 0x102169) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b454831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10210418821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742681d) (leaf 0x11a804))) (.fork (.fork (leaf 0x107131) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a228448889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021c437851) (leaf 0xeadce252))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1c62cc51883) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca35462845)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d434865) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35462895)) (.fork (leaf 0xf21d439835) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11620c05803)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2444688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x108153) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc39863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x4f01e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434865) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x133836))) (.fork (.fork (leaf 0xc214426849) (leaf 0xda19426845)) (.fork (leaf 0x17a2d459835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045f8a1)) (.fork (leaf 0xee1a433827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xba1540e815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3344684d)) (.fork (leaf 0xda1942682d) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x112a23)) (.fork (leaf 0x1c22844f821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc5a8b3)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842c851) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2644a893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61dc3a873) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63746d89b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xda1ac3284d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x116a2b)) (.fork (leaf 0x19a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee35c5b897)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7506a)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac3182b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623445883) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33847) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43b859) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e32c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1d239c728e3)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ba1742a84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da39471865)) (.fork (leaf 0x1a224446889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16629c51883) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1941a825)) (.fork (leaf 0x16e2d4598a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x110619268))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xce19431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16a2744c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x20230440841)) (.fork (leaf 0x1161b3) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee1bc34867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xde13c1780f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x14227c48821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x11318d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x1021842f851) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c428831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13225c4a889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b435865) (leaf 0x12789e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17e2dc4f897)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1de39c718a7)) (.fork (leaf 0x115195) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101d1)) (.fork (leaf 0x1e61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x72064)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232462889)) (.fork (leaf 0x10a169) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239464869)) (.fork (leaf 0x1762744d893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x106a0b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c456831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1de3446784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227448821) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639471863)) (.fork (leaf 0x11018f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021c436869) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x10e1c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1b432845) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1d439855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x14620c11803)) (.fork (leaf 0x1622b4558a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b633c6584b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a815) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467851)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x5702e)) (.fork (leaf 0x1111a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xda17426845) (leaf 0xea1541a815)) (.fork (leaf 0x1822c4568a9) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de344678cb)) (.fork (leaf 0x1da1b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c22844e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1f63cc5d8b3)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2644a893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0xf61d439833) (leaf 0x12b826))) (.fork (.fork (leaf 0x102145) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f636c6589b)) (.fork (leaf 0x20220430841) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120810))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644a889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2b44682d) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3446684d)) (.fork (leaf 0x1da1b435865) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023846e8d1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec4f89b)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ce38c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19623445883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x107151) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc598a7) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1101a1) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1111e3)) (.fork (leaf 0x16224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93a1cbcba30f790e564438a5d14350e4e5988271171a09b21c7c42f13ee2cda1c6cb3512aa06ec4ac438b878a0f0c1224389873e0e94127437b9f863f4a17dc2fb1c490dde17d8e2286eb0bec710436f85f6387a1b2c2fb1c390a6614c8d3886bb0a6469b435b853234d21a3c2991a650d1614c8d3085970b2c6954343859634a21a0c2cb1a4d0cfe1658d24867b0b2c69142cf859e343219dc2cf1a150ce61678d08866f0b3c6834335859e3412198c00b19f90cbe1778ca4865b0bbc651432b85de3282194c2ef193d0c9e1668c8285bb0b74639432585ba31c2174c2e918c90bce1748c62857f315417982bf188d0c7e1798c42863b2c9c328431b964618ca18acb270be50c4e59185dc861f2c94196430b96420c720aecb2102b9027e592809e80b32c9402c43098636222c59b43078c5a1ef2182cb3915ba229452543038dc61b945a4430183721d8217fcb37110a297450e42fd84be189430c42fb9c32000470d42f983c22cba178c08500f500b61bf802d070d0bae596876917961d9a169cc7b18fa024e317809316690b3e68082631a050b2e68f8d2102df2cbc0b78b30856b343c5c28d10855f34ec69e819f833e2cba14ccd2d04d234ba065c68101962cca084cced19d632fc5bf40f999aa03e466b400b8016339c66a8cd7052e002c17682ef19ce042464a8ca5196e002c17782cd19ce04246748ccd199e32fc6598ca305f2324a14bcca916fa32aa084ccd719aa322c5b98c8c80170bec08482ef194e0bb464c82eb19120b7463c82af05320ad416582cf052e002c7e88fcf1811002e0058c16852f0a5c61242cf859e30ba165c2cb18790ad615a8c4c85330a6462e42af85a631aa084c2ef05da0b3416e82e9197632f46548cab194a325464b8c8b191a32146398c6505e20afc1578c45188e310461a810918650bc662a8c4f18a203f417842fb85de0bb41668cd119a632fc17b8cb7194a325c17ccc8318f62db463e42f7997e32a45bc8caa85e70bcc618825318650bce1578c3485e31ae459542ef9936099464e42ed859a0bac64342cd85da0bbc16682bf055e315c62c8c51188a311c6208c35020e30ca177c2e918cd0bb616e8c7485d70bac17482d318d10bae16e8c7685d3317c0018c6085bb31b412f8c6e85a70a641668c5a85330ad414c8c4a856b0b2c15a8c3a85970b3c1658c2c859f0b3c1698fcf1f9a301a169c00b18290b3e14b8c22859b0a6415f8c4885330ad414c8c38856b0b2c15a8c2a85970b2c1668fcd1f963012166c00b18250b2e14b8c20857f0a641578c3685330ad414c8c28856b0ad415f8fcb1f92300a15fc00b18210ad614b8c1e855f0a6461382af056a3f1c7e28bfe856b002c60642af852e306a14cc299055e3f247e38c00855f002c6074299983a0a5e5928c1880172c84605400980122f24005428d80122f1c005428780122f14005428180122f0c005427f80122edc005400780122e9c0054005800a2d640034269800a2d5c0034265800a2d540034003800a2d4c003400180022d44001426380022d3c001425f80022d34001425380022d2c0014251964e2c8c5a2424f964a2c845a1424796462c9c5a0424596422c9459f424380162c64004424180162c5400442399626002a11bcb11001508d6587800a84672c2c00542319612002a10ecb070015083e576800a83f32a7400541df9536002a0eeca990015076e54b800a83b3279c00541d793c2002a0eac9df0015073645e8006838f22ec00341c59172001a0e1c8b7000d06ee45a8006836f22cc00341b59162001a0d6c8af000d06ae4558006831f21c4005418d90de002a0c1c867001506063a0800682ff1cfc003417d8e7a001a0bdc73b000d05e639c800682ef1cdc00341758e6a001a0b9c733000d05c6398800682d71c1c00141678e0a000a0b2c70100050586334800682af199c00341558cca001a0a8c663000d053e33080068293197c00341478cba001a0a2c65b000d050e32c80068283195c003413f8c1a001a09ec60b000d04ee30480068273181c00341378c0a001a09ac603000d04ce3008006826317fc003412f8bfa001a090c5fb000d044e2e280028223170c001410f8b7e000a086c5bd000504262dd8002820f16e40014105800e16dc0024103800e16d400240ff800e16cc00240fb800e16c400240f1800e16bc00240ef800e16b400240ed800616ac00040eb800616a400040e98006169c00040e78006169400040e38006168c00040df8006168400040db8b2a002206cc57d0011035e289800881ab106c00440d388320022068c3430009031619f8004816b0cf400240b3866a0012058c307000102be1828000815b0bec00040ab85d60022054c17d0009029e0bc8004814b05d4002409182e60012045c147000102060a1800080f302d400240778162001203ac0af000901ce056800480e302ac002406f81520012036c0a7000901ae052800480d301e4000406780ee0002032c0750001018e039800080c301b4000405f80d20012016c063000900ae02f8004805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x285c59b410b82162caa2d7c2ab16650ab61568b328b5b1b2c59545ab84be18622d4c6cf1655166e3628b2a8b131b3459543398d8e2caa195c83516650ba63648b2a801300242cd40bf867202fc67a810919d633b467b86db1656335c66d8cc505d232a40658caa852f32a43488caa817f16241958cd719aa0a5c1958cd50b1202fc1748cc7195a0ca42ad82d3064a0bcc2bc831f187e2d7c6204297997e331414b82e8817f32a405f8caa8b4f0b5c15845a59db2130c76d41bd837a2cb21aac35506ae09122d1c83f0c5a1aaa2d0c77b077d167e597819902d20be22cecb2f02c607b40f54599885a09122bcc57918a50cae1958cde88bf117c7cd459588be3e622c4c32b19c10b4e1698c7e8ab7156c6474583807a017c1c045819d120e9c745457f9db225f476d457d86fe02d41c0457b800a093a27dcdff059637f2198cdd11b6a36b2193ce8912423a2a17bca8d09f62ce2177c38716ba0e0a176c31707c5015e02b85f116550b9e59d843883d307a459742d992f225d45a442cf966209d413742cd9666064415b82ac85970b2c16682e7165d0b3642e8b2a85972ccc16c8b30845b08bc1168244856b064415342af81f2135214cc3f712fa2cd20adcb370851056612985c681f305640ad8b2c81eb022c057824480170ad42bd829905960b7468e82cf064e0abc00582cd05da0bbc67e8ceb19fe32a417b80f5195633b463e869881eb320c64b80f9195632a46768ceb1916323407a86b3165503e66528c93194632e466680f919c50abe1578cb3066204246644327866204241938ccd19ca002c67f457b832a351a15acd5b1ab215ec6a482b51a9515ee16e8d1906860d7419dc1951a890b7619d857b0656339416e8327199d15ee67d832b19be335466b8cf919da2e04675432b85ba332c66482f705d30afc65742dd857e0abc65a42bf865615ec2be82dd05d215e415f457d85a632022bdc55b192115e62bc8b2b189e17c46284579989e015c62845779c16001c70645679c8a001472345639ca6233c72a45279e16274478444ef89de149c59b8f6b150e3db2277cb2d1ed613bc7b645279ed6134c7b6445f88be3e5c2938f9488bf2cdc22f8f970a6e3e5222fc45f16790cbe7d9828d1f690cb67dd80091f790c9e1578cb9065e156c1768c94855f0cb415782d3064d0abe2ad8c92832b34ec0ca8d3b055e2ccc3a48d3c832b2cb469e81951675157671b88a71c71099e1338b3080972cbc0f8804b0829156e645809d1919155e6758ced0dee1bc412841e59d063a5c74c8e891d1639f45d98e7483c317343534091965e078404881e48aab09442a9c265049d15364dc89b71691151e49185468a97189c3de4547925209422a2cb37038e06dc50d45438cde17342e3454182de0274133453f8cda19bc123453d966e28745f88a1e8a770ee41d7824e8a7300f41dc838084e309c459845378aae14d62938b368a5f14fc59e452d8eca2cb20cfc19f0e922cca293cac10ab62cf228fcb2b0d92142c28dc6d504a1146626c84e1168d145e45289708a2b2dbc12d425d84ee054c12e4513842201ea02bc057165d144606080c30489143e22184410489143659a895917e2256a285cb2b0d92050c362450587120e02281c955166913d650c8b36839b25c40e6896689e309dc13744eb84ce09b405284e984f2093a273c6f30dea2d2226fca5f14b6296452e82510dda1bbc5a444dd9e9e29847a844d797c2268226ac25716d2096a269c4df16751346757893f1d61133e31186a689971de43ba8b4889931ddc3be8b48898f231c123445f9f2a3e5c22f8ac51669130e4c6898704a112f62b083e2896f2cbc20b8503096b2e240f344b39aee3632258cdc104fa370a255c97117b225aa252cb3b0869128e4ae8b3489432cec21a42a7854e2cca24fc6d70ede21ca24eca4f17ea294a24dc7150e19125e59d8bbb09990a067bf82811f01121e4d98486839b051c0e6449596660b54225449391862682248cf4f1ea229ac5368250822b2cac16f8114888b2104222448f939e1062246cbef1569027604e864d1655122e7558ec089133c5413f8f16890b3e8424244878ce6230c4d0445988b23eaa242c4591f51119e2338b348907296c52c8b4888ff19cc354447d95b62b445a4447b94a22ce2154cb3305522e741524471908219c4354446f965a1d940bc876288ab1154596445d95ba1172236c66d0c3111ae38d825088d31564109853e88cf0f9c5d683e888c72cbc280841488c33d3c24c8f5088bf3e542b18f9688bb22944b3445b93122d2222ccfa5050e3e9a228c451165511560b881730ec1114e5f7883488a31b145ee86c6889f19e4353444d939625ba225cb33044e0a920f5c1eb165d1116599884f04360a9a219c91b123a2d22187c30f11522ce20e6c1cd04a11096420842488630aa459943c187822cd2152c2a51665056e0ad8721166d027604e8b30884f10a42178305167910964d9867f0d4d0d2e1a7834b0489108e597816d09f20be21dec353077910764b381ad12d9106e598816304e110664b78bf712d9105e546841583ca2cba209c90f17ea244a208cab5167910264fc89fb048d0fe656e8b3c879f27144e68b48879315c459843bf92ee0efa1e0c38d12b20efe4bd8250877b0d4412243bb8136099a1cac435167210a42228b37159e0e521d4c1190236) (ReplayFast.packedGroup 6 0x2ce2374c2d505611b963a38745048d1b8e3a2849a8dbf18a436986aa8dbb1a344d686290da6210435546cf8e3a09420e1c5bf038613d2366c9ed13de091a365c87f0c011b260ce8189165a20f40cf832a8d8727b436146c794ba297c12846c5965a07c401e81be896b2cbc25a84148d872204306459988561662170c2d105c22d1a35fcb3d0ab208842974469966a156404383e2887f11a459e4229845608a4122443d887e10f412246bd83da07c412746b985aa0af40c282b08d672cb4161814d03791a7e01a81a10b911a1634285aa8d3326bc2038b348d2f3cc47a1436f9e4a3c041b746559dba3bba31dceb51d9d18de75a8ec88c673a3c7514631864a39e2317ce651cf1158e7328e7e89f713ec2b1461f9b8e377230ccdc71bc5185e1a28db08c2b366c6d846139b3636da19ec33d1b1901460288d688bef353c6b4459380a2358a2bbcd4f1ac5159e2b3863b1dbd159e2ae86331d9515762ae86311d6d15761b2862f1d490d9619f85771d210cfe19285671cf50c962ae8325067e0d94717455d8aba399a192c591064a187c6fa45918af218646ef45798aaa185c6e44555868a18546d94345868a184c6ce4345867a15e46c7433d85e20d146bc42f180a20cf46b2419584be004c1c582f080a30cd40ca8d50805f003c006825300a20d2c017449f9096001c24f407b84be0304042822500f50ee61dc892712620ebc2aa446d8c42097c3ca864708d914264ed865489df276c31b445f960a20621bdcb050e590d0e58285f686471424191420b8a12082a199c593066501762c9805c82bf16440af42bf857e0d0a179c2bf19b60bcc2778cf2866b0afc19a837b19b90a06140845e8c7f18fc22f464585021912349c63f0c891a267a68f5c8d033d2c7ae46799e9a3d6a337cf4b1eb519b67958f3c8cd73cac79d46699df20dda333ced71dd5199676a8eea8cc73b5c77446619daa3ba232fceab1d8519767568ec08cb73a1474d46599d0e3a6a32bce871d39194e1ad8e7085f737a417d46519bd60bea327cdbd1ba519366df8dd48c9736546d3400b801636121aec00b1b050d0e66d8334857f0d0c15f8cb0868732b4663432d9f5a0cb219dcfad1f6102fe05f8d6c863f02fc6b5400b817e002c6b742dd863e354a05fc64b06760d741a180bf05ba346a325c31f1aad192618f8d54865b3ebc19644599f46116222fcf9308bd19167c8845e8b2b3e3c2ca46439f1a1652140cf69050118fe7b382808ab73d942ad45279ec6156a21dcf6108750dde783837686eb3c141ba44899e0612242938f0e8913122478d463b9d8e18ce75986319d4218be74685779cee159e2ae8e6286b738d41ad43479c660d1a1a0ce310681158e716833e8abb0d942b185671c56157471d45678ace39222b1c5631cad0bee6fd82fa866f37e419b43299bee0ca227dcdf306490d9630f83650aee37c427d8e008aef15dc707461f9bb618666e286179b5e18566cc86139b1615e66ba83459ac20cf60ca8d4c866b33c4179419589de06541a2833d1a2633bc19a4195832a34fa277ccd906f732b466142d398820b4a197cc3f05a50cb61bd832d065e3ee2196c32d1f810dee1bd84ef065e3eda277c32d1f7d0a061408f7d09de3dca140c2811f0d156e2ad8f7b09de3dc22adc2811f0910ee21d8f7909de3dba21dc2811f050dde1bb85271e250dde2448f1e86eb0dd42938f1086eb122478e436f86de149c786436f89123c621adc35b06de1574721436f8ace39421adc5631cbd0d1e1a3835b0aba39021adc5671c9d0d1e2b18e5c86830d041a3855d1c7d0d1e2b38e4c8683158c72d433f867e0d042ae8e3c8683159c725433f8ac6396217dc2fb067e13ec704433f8aee385a19bc377066e13ec70343378aee3852194c375065213ec70243298aee384a192c36f064a13ec70143258aee384218fc31f06b602fc68b8340863f06546a142f385e60d1c19f83371a290bce0ca8d4085a70ca42ad82d3064a0bcc18f8578885f10ec59c842f13e22cda308cf7505ee3dda307ceff1dfa183c77e84071dfd183e4d78b348ae315bc2b88517167113ae2758b308a27097c04d85128c1b000446588a110f5150e12f861f0c31145612f80b9013601ea12ec27702a6145412e44f184a6150a24dc2630935139e598816309e1137e52c8a5b09ce137a267c677099d182e12f846c884f108421346098596218a303c43516790bf6349878f05f90aae3548bd50d5d070659982a7172a0aaa04fc065013a027a0dfcb2d037e2e0c0e0445388a62cca05bc265016d181600388728c071dac59643e387c62cd2300c00110f517fe50d8b368bfb293459c45fb94aa2ce22fcca4f16710a1e1438af28beb001445f45f394962ce22cbca5316710a3614685968be3256c59a45e992ae2cd218ec09d0639179e0b78b270e55179604e809e8bc3256459a45df8006183a13fc27f13d10f861f08b3487cb0f9459a43e787ce2cd21f5c3eb1669107e13f841e87d30fa459a45dd84d21d0a2e5c25f00f51726129802e83cf079c5974349800a0d2222bc457166d078e0f18b2e8b8f06fc59645c583822cb2266c4cd1675170e131870c84d709ac598426d84da2cc217ac00705e909be1378b308b83287459b45bf943e2cda2dec767165916ee3b08b2c8b731da459645b78ec62cb22daca21166d16ce55a8b3c8b63))) (q (q (ReplayFast.packedGroup 6 0x223e6768ceb024a1b6c595476b9da21dac1ba43b79d120edc745488d9d160ecc744488b9d122ecc74546558caa0dba263c8c9098d2176597819d10b91d864e587608b1b16345808b3291072cac4e9859a90f71a0c655810919ae335436d80bd197e0cd2068c0d1049d21e66da8dca8fcb2cb42eb87e48eb719dc3ad487793a62caa3e0c7c116691e161d4878489d309dc27448598fb6216243acb37157e1fba435c1a7001a0d4c01a886a90e700d41bf4871855a2ddc152486f8d8e165a436c0c90b9121ae12285110b9121a62e681588ff737043fd8dc290cf0e0c5d4838085db1a644d682ed1669208e05c80bb0489126624c84ad1672093c535882290c710045a345838afa160c12748619dca3d5c77a8f4706ea217e33b8f3690bb140417c485989b2146408e8401081a107a42bcba907cd21563148250894f129c5308b3890a3272c4b3483390662cda421cb37157a27ac4194837907e18b435341bd965a138c0de48358006093a419c5ff17c616d20dec03f037914161a685048297052c13b84d49047000c128481f914618020f3cb2f03ce2d8c0f4414d829a0b0c12a4819880a1c0a409c31911020f8a28bc9cb0a2d10962eb84248e570f9c1f58087061a0912343ce751d263a541938e610c5d081e343872a840b35c46b98205040e093a28dc6d30a35203e18b84db06fd029e0de80a70b8d047e1888386823b047408f8b4690132cb426d8b370e3e2a1c2db4807950e0d3426647eb8cea1aaa3e7cb3d0886143c1c586be8f370df45d783848e8315641f145e984d20942251cb35094617a2197c741065e1e6a3a0cb37065e3d2434487eb0e810b763088d5f165e2cb46a5878905ba359c6bd4669865e1d0231fc32f0c7d183e307866886df1f3c307836e88770cbc21d44898c1e1222324c6110c9113ee3b484fa864b18443b482d3064a39fa1a0c769068115e630882d30af2378a1a3c769068d194e3b48652863f184418f48058c220b72028c2d30c22014205fc611017d157616987690c221574764433f8c221da4169833e8c630b4c30887690c61185e30882d30c2d155630882d30aa90d9616986110ed20d94751459385a618442c945918c220b4c2c8480385a618442bc8ddc867b1844169833c85e3184416982f0866b18441698334821318441698108868b184416983451b6d192e005864a8d270cbc3494281865e0a02322c32f0c89156e197855a8a4f0cbc293466d8f9e19b2335c7cf0cd50dd6307837486ef183c77d837690031f3c79346778f9e3ca20cdc6770cf6091a0cbc197033609123ffcb3902da09ba0d2c1a5034e09123fec4b11b9d1fee409880f04a11fe659c82510d8e226c23d479d957a1e723fbc0c5049d1fd6596860317c614b20f1c1e3172e07aa3f9ce8907723a2a3e0c9ad0f8100ee1d2803b0709070659982b903811b6e67686db19d51fc636389eb09391fbe4f586c70b7d1fb6599819d05aa0ab23f5cf571eb213747a08f448fd3221c12847e7965a17343f2c84d0b6d1f8e7a787cb1ea11f8616986111abe0cf23efc4e303221f765de84cc8fb70e841d18b468fb32cbc16a87d782da07a23eacd710f121ddc59647d3967212744528483151617ca3e6c8c1118a091a1aeca6109522ce2005c61106ba1f4c6ae87d10f9a002a3e9c31f00151f463c48d488f9f2cec2178f228c23343c07c8d10865f184459d42d38f9e0b4c2ec832e8f9f2cb4197804305a51f3616e80be8093012401885c88f9729e453b82508d171a1c34582468f9306ec0d58970806700cc2e447c78b5a04bc2cd47318daa174c39887c597a61aa23e1c6d70db22d22184cb3506121f06316850289472f5425147bf965609442f6851e808f00c402385c88f672ccc0ce82db0551134e2698b368f5321243574407880e26f459a47a1806e17223cfc2db16551e764f585b28ecb2ccc16a87648ec7259c3b18971028e09423cdcf490d121d043cccf571eb2118479f8f4485e735c41008d72857f357c2bb4109857e042417947979cd239f23c8cd710ee635ca3c5cf4f14f23d423c4cd7103ea35ca3c3cb2d0e321dcc2dc42259e663d120b0c33b0659053e0b0814f0bc1088e25181510a05086611182250489085e10b821904891e1604c80b68f073ac475c478195ba15d459c477f92e2051c4b3476d9da23b9203ec07d0b951dae7728ef48ed3389c18c8e288ecf2ccc16d8765833a0a923b1c89912e2071448a444b85ae112a3b0c899122904de2db81370b711d6e79b87499e8e3d5a3a1c299049d1d06349852708b2190c19d848506591cfe38f85ba8e7b0b5c595473b9b3e36d239cc77b0b751cde315895e8e6b18842d5417b89ea05ec2da45af96660a945c885ae8e6716a45ec82e88e63174c36a86ac8e5f2cac36986410b591cb659a8889159e140a395c6470b551ca64dd85d70acb18b442686a68a6b159429a4727827a04e43544725925e24ac5a447218da6189c355470f966e138c596871f150e16fa386c2f709990c66184831916691c2e4d389b509051c2617b850112151c1e441860c8e0b2cdc2df86c7026a04ec2dd470389c600fc1bf426b84d62e24136470183da0ee237fc2f709991bf655e8b3d0a6e084c29746fb89be1b1c2e882aa8deb2cdc5a4848314fa1702379c87d11261802376c85310b6120a375c50b05d204f4363449d893a) (ReplayFast.packedGroup 6 0x1422aece9f0196278c48c855c867f032c4f1833e8c63032c4f186308c2f032c4f186168aab032c4f185548b27032c2c945918196278c2c848038196278c401433d8196278c19e410981960422259c9e309650d164f180cb0689192e4f1864a8017278c0058d951b5111664f48458890b27a42424a179d3e3a9a506c9e31b25282e4f18d908bb73a7c75444078bb6101c1c345db9376176c353472d93761cb24ffc62d107e168c09a86a68b4720fc2d189ff0555281e4ea85ef1215280e45285fa808b01142e44a0195ce259a4e8c6710a361ac2203c40713a127fe02189fd880e0dfa4fdcb2b0ce2275439787be830305d40c0847a86cb278c74f80cb067e18cc4f8836493f312c46d547cb92ae09943e549f789f22cea4fac9e30196164c25987d10679186630c832893e7015c17c49f1911639d24f4c9e916723e745738f9e93d33e742ba8f9e93cf36ec19849e58d562f343574295850a2cc2148c2950522093a4f1cd87042a36223fecb311b5a36e43fe4215842a2cc201ec03d0701278642f8f4693bf232c466824693bb040c07d86c7166e10a2439c40510e5276e59b8a5d0b69176630f84fa808717640218b2c93a3010c35349cd966e297441949c59b820a0c6e149c39b2e12c46cf8878857b0b5c0c882bd017a162c15849c189ca1332300c601048d0bc60658b2b19aa1b6c178433589d209c214bc335019732a4655829701962caa4a0cda11b6a25024dfc84f1d0126f66ec882f1bad26e63c6878f048d26de59d858b13610cd619a81090db6335a4cfc25f048d166e4ce899f0b3526c60c889af89c613324d5c19d0dd1258e1df896312ca1f1a4d2c037165a17643fa4821858e208446e459788f62fdc2cb42b58d8e1c6c29e412596660adc599821b0569046608c81251125266e744853b1d15265e1948dcb1bc1265674485e91d15264e4d6899280eb0f8c03a83ea932718b44af432992320ca227dc91909f50cde48c83368ca3246432842fb92320bea19fc919067d18c648c863086cb24641b246898e3a146a197cf3f16720d6c7a3832f0d123ccc3348f2f09ba3d5a4c8cb3305aa0a924c7c5490a9e23ea146c54f051925b6599858b129d25a6031806704cd258615b86e892bb1d94598448793a6121a4adcb3d158616ca3adc501092d19767348e8303ca195c754865d1d7a198476888ab1dca19bc45f875b0cd1256657e8b3c92af129c1ae824e885f10bc59d45fd879215bc2fe495589ca136c29e494f96661fb45bb87648ef735c43bd8d7292973a244988e8a928312c46e545b189ca136c2d8417f826e05fc2dc493d92f605044b745518aa20a322f9cb390be62fec2fe493b9352230c26b44999e9e3d445368498927326a424948558d3226a438140cf90aa2cd202ec05d019d24de0028250926b0b6413f49338c8e166a496c2c705960ab242ac85507811e16044878489472cd44bb84a28927272c249492984f609d45a3492182de09ba2a1c63d0a85218e3c98795048d1cf620588628b5f1cf42d7491d965e0b540ce842291cb23945e586de923337bc1638dec817f02fc6af8d6689333d3c24c8f50921f16c4482cbfb09e91b9e52f8b350d8e18a41e046e18dc21b9c12849039046065247dc1f303de2d1a453c6230b5501de12784e9011a01c60388077114e02da47ccb35135e1782225c44b16651ba610686e891db15fc77042a796660ae428882a691cf2cb42e888e688b7260422d48eb811e0952251c887094523a61df8251113a25c2473c1310fe9239631486d30d591fa659b8abd0d8e1fbc421871b0fd123862e686ae87d32cd41f48b6f07d5237659982a716f60ab2380cac9050d19363268db91b591bb659b8abf09e9052635481490d4d19de15c866d84360ac2107c4f5041e17022e2c71f165a03e438e87010b8919ae59586ed0dd5183e307866c86ef0ddc336434186ee19aa194c32906810c7e18f8d7e817f02fc6c0466d8cee19b21adc6771e710d1e1a3876906b639ca45ac3471cdd213e1a38e6c86eb3bdc1ba4675819619d459545758aea2cc2348c0cb0d222caa163c2c7165a213a347c0cb0d1e2caa404c0f111691fc63f88b388fdf1fbc59b47ff89c620223c0cb3115ba1e043ff47df8fbe2cea46cc67110a61b5c174470793da1c1a387c4db0e1d1a163c786250d091a7e1a9869e832b00340ca4033809e00ca2f4c9270a7624c42f44499895e1262438c8711665078e0f18b2e8e271e3438987450b8518e63c786390c3a1a1229bc58d0a6e2aac297431b81260c6a185c31906151f563ea8d728bef19242fb48d58b1e2cea464c43708720912462cb3d0a1d1e7659e8add0f391a0e56e84108863268426b84310d0522fe77a8374916b22d459b48bd8c8e106245dc0530b9113b6276828c91730aec1598b46916f175c2ec837e916b1b1c38e85fe91671c5c2e148b19672297444e85f88c17188c30548af856e0962456c0c701920912455c60f0cd5061e7308e68806702ec0c380329153137459c43b7911a0edc5a34891912215fc59a48a780d601b412c48019dc212264008ef1091109ae0108019166213a404c826a913335c42648d72840735c41018d72912f09ac598407780ea01e412c407180e201dc12c48938d562f2c35645a19ae235cc3c885a082ff05fc12847858042007c00c84e90f09224676c83fd1db5)) (q (ReplayFast.packedGroup 6 0x11042178b1d1636233c7af82f70b1a2cc45908e7504ba375c59784f309fe3bb46d68b31165a1e246a588051abe359c54f89c314c2398405f8d971b4636e42588dcf1542213c005864d0ca63a0432b8213167222942bf8f8b09ba138c2d48eaf10320f6c65f837f052e00dc2bb87cf040a0f2452f85fa8b53352c40280bf1b4636b46dc8b310962373c550884f001619343298f2d1e7e3b14197420589623e2c7968d971416270c5308e6903ca39f42ed8ec50cc222ac3a488bf1dca3b445838a9d142e3a247458aa30c5e0ebc132820484bb084c59684e3056e2c7c5958b2f0d8a2664417882b0b52277c57789fb01f6001412e88ae96472c4c7684b21967614045974b1f915a169a095c21b056e22b40954b1d967613e45974b1b96762cb42c68b33056e2cc45108b2e8dc333b43708cea963304242bb4b178c821b4258ace8116273a5c5064b119d8a18da587cacf09452c360068f8b065e197c35f8eae961717642b14b09830a182a49dc9cb1275071e6cb8d9f0c26071a54cced31dc915362a6827e951f365c2aa85d913f2200a481c97b12dd0ec649483b1153121ae010809909d5033e07f80ef019d197e1c58a8e8ca3004c00a8902801f0044007886a868f19441a342fb85f60d1a329c6510ca5116617d86528677116419d45db8bb6197a583c5db1d7d28362ed8ebc863f0c7c50640bf817e283219bcde7066d282e6be8a0a952b2a54598485989c22162582c59916752abe5578b3c946b1a4451a42bd844e0af2581c429167926c64d88b3a95bf10d459d480981fe20223d2c2150f491cb63968b349043085441045978b2e2ce246cc8d91655016602b805882bb03e40ae494195be2cc230fc941166113ee30f84fa85a73ae47698ee50c760b4a54acdad0ffa25046f28de1066e2a52579c0830a292bc64e18a7882cb2ce42cb81650a792bbe59c8a5f0e46165a576cee51d8a3b42575c0870a25258659c85970bf62b9c2a04845830a2582401c80309f520ee422883b090529465288f4e951f3b145474ae982ca1c742f34ae59662084c11f826e8cbb099c036826e87b7100c2ac83db07fe24a454244078cba17d21c1c40707052b866e5861895bf36b44a0495f877e1b1c314895e95332a642744adb9d8a3b322fac3bf0d8e17d41284ad98a7a2b5e07c8254915f0efc28684a3012618a429a88af15a709442bcc00509d10ca62bc832895a31b1c2fd4a8d9dca2a3212ec25d0ab201da562c111048d182e59982b704360ab22d4c6470c15147e595851b0b52147a560c6611da22aee4558ee5157322fc3a4cf3f16722cdc79684dd0e9117c64bd85f0956b12cc3094a4b81fe292a4c9cacf1325187e30b84b10c3d2abe431895a8beb227444385f485bb0b745054a179d2a285a556ced9065d049e676812719d50816102889a82570b6c158412999d604a40954aa5914e091a44dcaa509f5154e7a78f51092212bc2568552836b2ce444d81b50bf52aa659c8a5d113617ea367c6cf0a791fe608280fb02061fe2142ce751cf90a0e6e08dc30ff60a14141857a954f0d6c7a3431580ae0c52552c5950c3d2a8e7448e8b12961972531ca630f8504d609a86a6909318b436b884913f91a1e50b888b0d0d071e59884b11b9506d60e381b49543379419b49579e9e255c7a840d180be034254fcd7b1415047e1cf811e953b3a4c50b4a9b86061b1a549ca171b6a3a4c6e58a9295330eac4944a97843e08841224a95909e0ca41974349873e0d22549ce7d152337841948e68951f3abc1974a5194a23d42169c8bf1dc20b4a546c8bf0e9129a674b86610bb622ac75e866f1da229a2542c2571706096253fc16f03d529ee2598da085a712241694a7994c20cba2cac4b30c2912162ca84848c6718bc4ca863294eb39ac73e4a738c2a1762538ce93142e3ae2537c6c708f529a6430866894cb00142ab4a619bc20ca252accbf1656335436d8616825704ac5a34a53870e2d841c245918b2213ea3a4c66f10be1d243344a51895a12bc12747cb9e9e1f2c7a84761924e1d822a8c04f01761a7a205c3430bc50b26164840b0aa1293e12386858c8e1a12526c62f0c65292e07783bf0c82123a14acdc1052a370a524c099049d291e2e886d50555291616a8b30948317b4393890c946f19bc2458a36947f226c493890c947b22742554a3b95aa2d2251ccb39165a297c38d859702e60baa51bc661115528d633f867308962caa519c9d3134104d609a86aa946326b43534a2f806632fa515c3bf0c521432396c62d0e592886599820d0fd91efe07d87be82c339d473581e51cfa176c3438ebd02c1287e13a8270943b2cdc07880ff0e3a1fba4edcb37110e276a251c4a3019d06d60da8918852337041488dc28b532f642d441619da2285c7728eb902c1286e44089b89433099412849fd8556010c4f4c9e513fa1aaa4f1c38d029e0942022c031008918c63188632923324445e889148ed322043e0465d924e0942321c3b91229156e4e589a082c33b3445f8ee110be12247a38f331eae3d143228f5308b2156c0b086118c8612122b3c9ad06df19cc4e789a0865f3a7c4f4865c85a727a419740cb9d3e032c4f1891906de1da416986110ace3bba3f0c9e301961f82334c9e90cd118ce74f8632864b278c0658919064915e606589e30af1197e74f865e89173a7c24540518196) (ReplayFast.packedGroup 6 0xdc659b86c70b7e276c235436795fa2cf219cc2e90a162a6a038c4e900e2093a199c58917be0ce2191c0dd048a014c211432183f6093a056c0ad15fa2cf2187c2df07750b461688a1e83ef07dc5a3430b966e20cc52d8302852724142d8428f849e0e24026839c82cb2f84364411985be108a070c19f092d03760d08a02816b05bc17c40b385260a3c12740ad88520d345808367015a0f5428081651656015406e80b306160c8419988410afe3b1466b8afd1f1626b433f84a1061e0e741b184cd034214c4294850f1dda01a40328935016a046206ec84106ce0f5459b83190a02275c4d6867f08be135c58089af086a2ce421780dd01c2097c36188ff11e6277c3728aef107217d2070c16519ae042432480bf0a022cac4d6867f16020d9c4d78d49057e369459b842f063221041ea845f15f610d459c8af701ba1bec4198acf1b2e367c6dd8331197e137479f800b0c9a3d7c776857f1d8a3abc0568f2d00aa2bf47c583c70a1e0f2c0d08323100e1334185881b06e60dc400285571cc221b43f086531bae2a5206ec3670a5214c4221842f086a2ce42808165165626b433f8b0113ae26bc57d8af709ae0c641ea845f081e02b402a85511046143c12f8065041e2cc449a826b112e045401180c504f609d406e80e110b21412139c16304e524d65958b31112e045408d84e891d30afc469c7d1153d0d9e58083668dbb3d7c29343d983f6078a1b3c67f135a210421a8b39085e2cdc18c86dd114a156c57b8afb11fe2cc437a88330bf60f2437e411996620b7c10981090a0226bc6a482bf0c9202fc6d287fd001619347af8cbf166e10d459c84dd1e7e10bc796831906ce0e941b18e6109d2133432981a1033a067c2878dd71072026c20d83891abe0994447807f13ea1b1c54a88331d5e0f644a98119016d20e62e882ab02761fd237ac6fb09be18a444946dd82ca2cac2a8850f04422bcc59845198ad214620b2c42916020592184cacf0611059657e81650dea2cc46d68319166e19c44208a470dba1f8c65f82970a023b144e7856715ee2bec7af842f086a14a459c8a1310662b3c41c8807103623cc2fa48398962192405f8d971b4636e46e784351e7e2ce4221842f0afe002c3278eed1e5a06840ce81890a1e375c6a4825f15420afc1a389c3041e298473088b51619206e59b871b14be170237acb011b5a059465f82970c9202fc0058b310962193c59b850115fa10d459c8a131e7e3bb43388841148e1b743f189ad1e5a3e2c18c8ec50afe273c57b8afb1ebe10bc4198acf158e1bf46cb83c91b4623a46dc871b1b9e1704541880714fa39840ce81890f86194c6eb8d4911262a8415f8953109e270c2deceaf14f102264a98eae80e302240384303966e1bd45408b370dea2b2c27a417f818a13a20b2c43508522f04217834d02ca0b2c2808b3105be26bc59c8a4b0632159c59c8b370d862bec57b89cf0d1a233447f88f31202220c17486471536277c0bf883315de29f456383030be9049609289de82cb0d342148b37086a2ce45e0842f0632140452589cf135e16f44d68b310442097c57d8af7139e10d459c8a4b08522cdc217868d0632135c45288ff11e624044ef8aef0bea059454d881b1072214c3ba82e90c0a026c579827d0a52225a40dca59126a120a0b2cb310bf611ec0b283c902de0eea0b2cb3702ca20cc4b08a7d158e0c0c2c445bd8a1e094c0d08551100e1334452881b139e2cdc34688bd0c8e25144b387c712c61b1c2de481b95f62bdc59b868d0d8605fa2dec71b12a905fe59b86e5048e1c542e08a5d0d8e2a6c0bf85ed10360ba22a6c7710f85083e59b8a831522234c3a28715041e14f42db85bd0d8e20e42a6494592ea2bec57b8b3710a620942418207128a20ca54dca5914b62a6a4d7c189135d2a464d484c7134128d66cf887990f22982164c4e105910afe2fb82bf141528ce204881e8ef3162c05e8778816702cc05a839c942719fc42086dd148e1b1a501c19904891de60ce82db0ced15363bc84cb027604fc16c854c93ff372c19b46a9909e2c52205c40b0629174e2e986d50d510bde17b8b3a92bf3a5c2ed48af864e398243bc61f152120de5918ee4902f2ccc15b821711b91cde0728b3708511c464d68a350ab517c64d6832c825304a467645e39b5a0ca22d4cee106e9168e45a8e80845708ac28a44c192f61cda092c25f0a1d0396596858d167603944d488c31276049222fc6290be10f6e36d859087732c1c2ed8ac08677198c55d425d91562ae2092c12506761a4412e433b966606440928b7b0c150cb63398a3284bb21dc4d042058e22170a072c2050cfe26b4072855a840b2cb42c68b3b166604940c8860b16f62cac0728675135a28ca0decb3915ba280a087c33b0659039612e8b3b177a13042178205159e233c59684e305ee18b441f867f135a043c01f870310320bbc07287c1037a029c44080f90772140459743b9919a2fe44dc87bd029e0ee2087c9ad04ba19fc1028b3b177a10bc4678b2d09c60bdc2d1883713fe010c08783130bc60dec22f88cb137226b441f862d16722b3c45283db0b2e17ec5748ad5072e1ef40ba8155031a205a1dccb39114a060420383b9121a04bc09086b087b72b3c52f86c712be284c0aa854a84bb2ccc59d84c1165a16345978b3105aa182a102cb1b15fa2cec26084290886)))) (q (q (ReplayFast.packedGroup 6 0x23c21243b59dc612221d8c4e700dd09ce13b827280df19441f180c500de093a1c1c5410fe101be00c806f09d50bbe1778382875b09dc1d640a5965e093c35e80a503cd0eb613c83b1075a0ed412745ab811a16ac54246b5858623aa33bc71f0dd9197e204860d048d01ce03985aa89ab07b40b181e880fb025403e404d965e0624280804c80e30b0c274807102a613522d8cb2f0a0201542d8434b848a0d2c0cbc1971175022659781850111194659a885707c916ae59a807910ae16aa2e5c649165e357c6b388e880d701ac03783e48b7b18b44d686aa8b5701e403983e48b0b07ec5974555852e19246b38a9f12810f1e29383c687733cb41dc45218f1e16aa27acb2b0d8e2a6c2f682e8880313cc26643d99b5a200a1e5c9d50c8225ca1e4cb3b08410f1e32286111602043a1ddc63d0b550e9e45086ca874700341c580870b950c866b88d73165e0bcc19043a19662084c295826c809b07c402684b4873b2294500433f914a27544854329936619fc249430b9b2e2cc46d684b1067d0bd66cb8b311b5a12c453942d1852e19246b38a9f0aee12cc0e38d970aaa0ca44fc8618859305bc23d42c18f0e105205ac2cb016902ee05d85c884f7058c1ec420f966e221c4e6411d8a36224a08dc48b0cc1045e5988213112d04562c282c882172cc4109856904f609b2056c559011e10141c583ec811323ec0f44031869a00c201dc7910ef60942018cb31006212c46d68afd167a10d459c8429166e13747968f3f085e3d7c7c58be115f62bdc7768b01015a140476289af1a92201405f800b0c9e083c730803b197e21044d682970dea0afc6d287fd0ca6042c2728a7d100e06840ce819f1bae2a844278117166e210441c8d49197e0a5c15f89ad0dea39842bf8ec509ba3cb452583c7022a2b3c56389c30f8629844fe8089065d0456419811512a2250c44986b5091d045e66b81170f9e0f2459c88a505a2156a08bc805017e0a5c15f8da50ffa2a84427857f1b5a2cc47578a95065e1f845308ced19d6270c37c862d022d042e1078e61166212c46d68501160226bc6a48805017e002c327803b197e0a5c15f8da50ffa194c57b8afb135a2f8457e8b3d086a2ce42148b3710821bd42bf8ec509ba3cfc2178f5f1f163bb429e8715021620e42e887471062133c3538dd7048e0bd444086fb1d5d042e57e8b3d08522cdc01d89ad17c210d459c842f025a0efc08585f5139623cc26b411785b2143208ac57f1d5e0f2c578410b935a18a444981431396106201dc20f1cc22cc42588dad0a022c044d78d49100a02fc005864f0afe3b1401882df00aa2bf459e8213086a2ce42148b3709ba3cfc2218441085e3d7c7c58eed015a0b2429085511046375c287845904be026c041822b0ca214a4757826b09ce225c1c4827b05de139426c812d021600ec08d84010582045a085c4eb05ea00141288a4b02160454207811c85eb3cb46a48841100a02fc6d68b31166e0bd43bd8d49100a2a7c6af8d6685eb36943fe8aa1109e0cbc53089c30e3e2b3c27a42c1881e24a2107c501160226bc57e8b3d085210d459c8be115f62bdc17a89a90a022c044d78b3100622bf459e821308522cdc21a8b3917c22bec57b85510a1e097c04d865113962294160820e85eb10943148623041e267436b42c1927a25ec28642af907a1c7c2dc412d966e1c6c52f853c806333540848649017e140458089af1a920afc6d287fd166212c46d6800b0c9e2cac57e8b3d086a2ce42148b3709ba3cb479f8443088210bc7af8f8b17c23bb40568ec50afe0c2c7308653006233540848649017e140458089af1a920afc6d287fd166212c46d6800b0c9e10bc57e8b3d085210d459c830b1cc2194c5958a4b139e084c59b844308823d7c7c58be115f62bdc77680ad059214846eb8aa1109e0abc2728a7d100e0bbc06e83a307420e941d3839f09d204b41c482690bea0eec04e8897083615a417042af8b021964730857f1d8a33540848d49057e2cac2588b371e7e2ce421782af058220f438f8acf0d0a13d2160c77b19aa042415f8f2d1b2e270c5308e6903ca176c33088ab0e9222fc7728ed1160e2a742b185d90c2a12cc6af8576855f39842bf8ec5166e1374796842f073a0dc41578acf0076270c1e985bc806332fc50988410ace1b6c3f08a470c3e0cdc4278031100e067406e8dd714c22c341e488a505a100c673084351672292c2bf8ec51662084c2588dad08522cdc26e8f2d1e7e110c217853d073a1c6c38f85290bea0efc1288d97074e123c0028615013a186444b832f0cbe13a4757803105810b4647f85fa85830f4c3cd412d9662084c04b88970ada15a45a382e105820b4409681c905e913d627a81368a43067433b42af84262cdc217839d06e21b1c2908bf1159e14f440d8ad3055d0c2e5958a4b139e2cdc5f08afb15ee2224541820f10360c2a33bc51105aa19da185c8bd0c8e0efc4a287c686072cdc1818ac706150ad615a85f48dfb18ac3de46fb92a620ca27ac4f511021b9236bc9a91396135a2d8c2df0b3d14163b985dc88e315b4207800888bf1ddc0f3420f966e26a44448a9109ae27bc10743cb90922b3c31682d911f10f1e42088b7070e11c43fa83a70dae1f0c2fa82d9158e2b540be828687772cac3e3848f10a60b621cecb370d8e0dc429e86fd0e360f241df8a3d04a1) (q (ReplayFast.packedGroup 6 0x2cec1a68afd1666067457f825300ce020417c80130116020443880d5019a017402c406795fa2ccc59d88cd165617bc0ce8aff077a019c15684f1056e2cb2176cb3705da0b6c4d742ed96761a6446688a51396094c59585ef02b2244c49e80430b322cc430d806900c226b423382ed166a11243cd89a90bd126be5998599018e0aa24d4c3fd0a2d205e16a8b3085a703544b483eb0a5611dc7c482d28f5323342e689f302b10c1659d83c906a20d3457e8b33033a2bfc57a8af9119a22944e5825305ee1c244fb8a07122a015c08381bd060a2cac0ea8a5b090605bc16d81e3102e2cb442584c90fe917ae31387a88a5b2bf457f825316760f241a8861b16610f2659d8afd16662bfc34588cd114a272c4d789cb119a2bf457f83c9166e2bd41298057020e17ac2f78b2b13522ccc4d380c705b62cec0ce8add0a26275c27284e309722cb420a82f902de1f4c425852c93af2ccc0638b3b033a144c45289cb15ba1c340de8a5f039926be0ac870913622cb42e6452d8eee14b24d4cafd16762bfc3d943c996762ccc0ce88a515ba136c24b870d07921c2421381bd0bd605dc0e6499d93222cc234ac2f7016919de33b8b368d172cec57f8b2f01c6039c3458b2b0d2a1a443d947198e321dcc3014983936619f4249497182a205044b949638912254e5888ee292a32cec5998b2f166208344a74945966608644a74941965e05bc52282f8927b24f4595438f82de0e3c23c8304927b0f2c32081570b1124d659e8bbf0a5d24a616c86fb0ca1241614f829b04b123e659686e50b6d19b615b866c91d72cec21a48bb967621dc0188b2c88732cec21c47d7965e13e43eb483980861aba1b1c56106c515d62ba8ae71671029e5968037014d1d2e2588b30828f055c0a38332863f0c7c6b880bf100a352c6a48b9b1ae5062e5978b2d03161d2a066c67501990c4e021831286470c8c597455590722cb2095c1850255085e10b8b32867b0cf42aa41978022065a36bc33d0dad224e0758a328a472104291485790ae2cda08cc119165d0e8e11083a289ab135459743a793da0e9a37cc9ed0df121fe2218b3a84f709ec5974877935e2cea067c103019d12362468b3c84570f14115407d817201f2199c333165508461088af287d70fac76c401d803a0064190401f8046007c19048218596099a30dcb3304321d921ddc61b07750dd61ba8ee11dc615fc758863686d30da459a47e9908204d23e5c7c904a11d9e13485a48e872b1c5658b488ddf009c28746298d8e17022c2cadd12e112f659a83170979148e1638a2088fb040c1b6416782ce2b121f6c31907c50fae76d88910e850db6595851b04a219042c44369861a0f8a1b1c08d04ad0bce18c807483df07bc0ff82ea845b093c35e820105d5085e10b82cc8397138c43341c387fa1d0a06ac1e900560be2068c16f05f102b603a80d107d5025666b8109167626bc5968d49057e35c46b982f30f221dec0ff8d5f015a09941288095099a125c269836d1cc203540848649017e002c6d2864d085e2cf40e187fd0ca63e2459b87cb1e5a223c44882651ebe2cec0e58afd1679072e5998dd90f6602f40648aa1018e3bb465f884f0a2627d459c8f3f038e1fa45308eb11d8a0cba0e1cb370e3e2afc0e140d5892e133459d8b3704ca10d459c836306d2072c598822d00f2035428c88970a62148c2038074845b08b4298852904d5072e04c8b30812b335c0568b3b0342067459981cb012a143c4ac41cb967635c466b80ad039607240d083ed1676067457e8b3287db2cec59e850f00420bcc11083e9866a2cc21d5cafd167908b62ac808d07d902b659d89af165a357c6b88d730b0a1e440848649017e002c6a482bf1b4a19341c4832101a214ec73a800506220eac1168b3b06420c446b88d730b0a03442a883e911d202b21f4cb3d15fa21fa116ccbf0aae27d411683e91676067445d8b3287d33694005864d1ae22cec4d78b2d1ae61614068853b071239d4190800506220eac116877b0f220944266849706d22cdc45d8b3307d202c423e8859167911f659c82e7115a1eca1f4cb33085e2cf4596877b0f220c8400282511ae235cc3be87d5167611f4599842f16762cb43bd8791064200141288d730faa085441087670cea032406383e90c5226b40a486ab0eb21bbc4aa851316722be457a848288fb0fa431489ad157a10443d98af50cea032406388930a261bbc23e8b388a272cec1738437048908b66d08dbb06622cec7458d711ae607fc45e822d0342013c26684a106d60db44368e611666375c329851304262cc2289cf5f1db23bb432d8da11b760cc4550884f1d023a5c43b855916762bf42978519166108b64748b3b135e2cb43bd879104a235c41c5850f002a08b433f88410ab2021c32883ed0c5226b41b486ab099a050c0e581c9086a2ce4598851312d2272c1ce48778a663b147c583b9153a39f46d688768a3315b428c422d966608b4456876691d32cec22148bd967610a243fcb3305b621fa115c085045522ee57e8b3c90ff2cec599819d017a0aa242cc9cb15ba22943bf48578e3e2afc2df41ad835a0714486484996022cca196c8cf0659208e0468a8490073d5c7a3885f117e1cc656d8ee689a72a1c26946fb9306262c5a446f990fe207a2aec9b30e61032e2ae865501961bb62bf8eb08daf155453044eb8126) (ReplayFast.packedGroup 6 0x1fdc1f140d181a222ca177cafd167a10a459d42ed8bf21a542fd427784ee106a169c6fb1db50afe1cf83a500ed02be057802904890a56541871f0fc90a4e447879114ca0c820fec1fd168d0a2e41c89e8840f188410342898bae16da12ec8a515c62a2c2fd41e59abe2cbc65f86db13e9077606f80e302fb277c4e5890a82f305e40be87bc816702cc0ee80b30512022a0eec08b0516093a0e3c09d110506de28582e9027a09420d4c71f11f1030e06185d8832f0d343ad40c3852a030a0c9cb2d09c607b40df416386220e120b0c90b03ba244a053cb2d006e029c2c185c682332cbc0d0804f0231043631682ee8203064c1a987a081fb2cac34689d30a1503de269829281871fec5988003138a093a01ac0c3006a065a07acb2f03d22d9c0f540cd8f22286419040bd848e227c30040b18b4a000c1f540959cea3a0432b8a3702c1022e27984ff168d01e648f841280cf3d7c475874880bb272c466868b134210bc7768afd1bb22ccc7af8b3b15fe2bd457c86990d16260c73088cd114a272c129805d021a04440d4806700f2075404588cd0d162be457a8afd15fe0174086811116762ccc0d4806700f2272c47b8b3b114a2cbc38482db00aa0e3c17c408b9cea242c17b8b2f1abe0b6c18f89af00161ecc43d80bd018e172c65f850f0a2636944d68f890c9a3ac422c808b077a03d404082f901aa03dc07e810119d6335c4fa8da11b760cc4550884f1d02195c245816314c239a40f28e7d141a033475c8afd16660b6c54e8e89075e0fa2045cdd91abe0c7c00585cb1b4a193422c8eb1166a3e245998add16760bdc59787b3017a32fc16d8f5f114a1c344d884e5165a35242bb8095165a37646af831f0016369432684591d623e2459980bd197e2cdc59782db114a297452f8a5b0906137c2ab8899109612cc3578da1012636ec1988aa1109e3a0432b848b0116020445680b106d214d42d9821511ba06dc4a581cc836f3a5c50680cd1d722a7473e8e6914c209340e3408b9a922cb47968b371abe0be422f81010b76335c38f86d7151e39a42b1862f03ca285c5068eb90115025642b85f902de1ff417c8aa101ee04044278ceb19ae3a044fa8657038e122c5308e6903ca39f450680cd1d722a7450b8e890c5e025454741638c3e36b207cc01f0fe50336796808b9da6199c398825c80f32ccc59d88a513962b7448b841305ee0d3459789b1092e0b6c02a8b2d166e0be420a87b302de11e405e88b1093a297c52d84df0e16269c264884b0bbe1abc4b8825080cf019c59680f91396229402e811116762bf459981a915fe23341298b2f0e12205c2668351042d019e07c8cd502122b744e588a50d160174088893d16562cec57e8b33035204347768aff130639844668253165e357c2e58709102e13341a683511cea244c15f80670ea61d5c6b98d4900f1019e57e8b33102e33545958b3703aa2cec57e8b331dda376457f8af515f21a64598820d0fda251430d82c7197e26b436d8eb101160b346a482ed14b61b1c54d889900061abc0db809300ce3e2203ccdd90212192405f800b1b4a193422c8577096636846dd83311542213c74086571e5a2ccc7af8b3b0d322cc46d6820d128a186c30f8cbf14c226b436d8e691d6213ec0f28e7d091618bc5068a171d723b4c33388ab0e6222fc0668b3516622cdc3a48f890a1e14cc292852b00c2018c133826d07c619440b7816300f20c4441a87f0857f2bf459d8aff0d321664598861b00d201844d684bc84af3ae47698667115619bc4018668838b071428d408b858e2cdc55f86770e3e022c18c8931027e0c043cd40f99676260c57f8afd166601742718b2d165e044445289cb0d16205c6af8d4909b62cdc2728add127a335459581a9021a3bb46ec8af515f21a6412982a905ea272c3458afd1666017408889831676138c5968b2f102e06a457f82a9114a357c6a484db166e139456e893d19aa2cac7768dd915ea2be412981d512a232fc4d686db1d620c144c18e6115fa376466a81090c9202fc59d84e31a920afc6d2805d01be2cb46af82530d162bfc0888b330352136c2728b2f119a22944e58709102e0aa44a88cbf16561b6c4fa8da11b760cc4550884f135a3ac4005864d08b23cb459b8add127a0434776869901c603c4001894b0ef604fc09e86590dae122c7348b311b5a07941068523096213ec50686af0b76158c04987b9153a365c18d8eb906ca18d42778ed306f61e9c33385e70f4a22ac18580f916622cbc7af8add0a6a284412b849d04ee05b416985128617019c20843058d8e215c0458aab156e3e2444c81b685eb2cc4106894f197e26b44d386db05da1b1c54d84830eea177a176ceb1166e215c1768aab156e3e2444c81b685db215c7588b3b106616fc18c874f1ae606dc7c4850f0a6611a20dbce610212192405f800b057e3694326845913ea36846dd83311542213c0e38a611cd23a0c32b848b03ca28346cb8f2d1ebe2cc46d682f50962158c1858365142e3aec31d8ed31dce199c45f83410e9203360b6851308ee25a2045cb370d8e20cc3f781b708d5019e29985250a560ec202ecb2f15fa2ccc59d8aff0d16260c56e8253033a0f241a6835105da0f2457e8b330a5a0c1402e8b3b15fa2ccc0ce8aff07920c1429683510d16094c16d80c7115a03d404088dd0f520adc596405d902e))) (q (q (ReplayFast.packedGroup 6 0x2cd447e856681472bbc4b0859703ca05bc0b989410c2a099c4b4826f059e07ac25c84bf09e618642878279116a00940518567105e229c4ef40a3966a3ac40518ec5065207c473083eb065d028e2f283290146219c105805f041102860af80a082e307d43b98b2c80ef0f5c56c405b82c62cac02d85ed05421a3c1778b37085e2cbc0b18b3b03be10d422084430a222ce402c806d053e0a742ba84e7016220ac59589cf0e5e016c02b82a31b2e3d7c7768cbf1662192c66a81090c9202fc6d1864d0b961ff46d689c3066e0d1c25881e50c2a186445a817103620bdc20a80d115ba3e2c26e8f3f1e5a0a6c128800500ee23f42b34077966a3ac42ac8077015e3b140f884cd065e2cb42728e6105fe13ac56b41b18e5e357c02b8b390aea139c0588dad15ba3e2c5fb84b116561b6c66a89610b2e1f1c0b7825904a209bc0f58e75000a09e435e8aa31d020c846a4865b1d2e16447358e7d153a3b141dc417182c62cec0ef82ef166e10d459c882b14ba27ea02dcb3b03be10d459c8059053e0a742ba8ae315aa1a3c1778b37085e058c5988b2b1056220c18589fb0a821fe45448af70f850166036868f053a0a841778b37085e058c0ef8b3b086a11042218511166212c466a81090b960a8c14f829b04c236b44e1817100b2016c17b882b05d5016e59c88a51656273c46c890d155217ec0db836d103a216c385872680b310d459c88a51b2e192c66a81090c9202fc6d1864d197e2cac36d87fd066e0d1c6d68eed166e137479f8443085e3cb41348a5f093a17ec0b7872302e6357c0f282f705f207a406a8d730c2a009c02c83eb0c32143c02d88b504be01844b4815f13be14ac28e8ec50ace3e2c12a8eb1012a05742c881b11a9505c659d81df05420bbc59b842f165e10d459c82a30a020c1452f849d106205c2182cb2f167614040b181df04c21a3c14e82a105de2cdc2178435053e20ac175c88313f6027400288b102de03541f44171967605c40b9834d136e133427282ea8603091c26386f885db3b641f98eda84c30a841778b37085e058c0ef8b3b086a110422185111656098440e885b10a61aec35b8057167222942f682ed114a1c2c36387eb02a225aa130c16316562cec0ef89cf086a2ce421782ef166e0a8414e868f0e5e22942f686c70bf217ec0b780d084b3015c0b7885c815f00a405787cf00c2098412c41df95fa2cf20b1cb3b0192031c2878afd16790026283800881b70e7c0b140d7966a023c2ac836881a3015c17b82f8815316d45f285c080db20bc03640a78a02201a044c50f05e901b64188b3b05ea110c22088ad1656081c4e7843516720c0441f842f05de2cdc15182a1053a1a3c0ef816f16760c0421782ef166e0a8c150829f053a1a3c14d84350886110459c88ad1656022434c89b3135a269c4da830516621c5c3918b2f00da2cd459d8443085e2cdc17b80d701a2009c1c5406d867e214c42d80db090612e445285fb0aea2b54133896904de2d24287806d004e009405381e30afa29f4054433f9656273c3978afb06f50c1604489b3136a1a6459d8443088222b45958207139e10d40b78301107e0bbc59b82a305420a7c14e868f10562bec4cc8305085e0bdc25c833f0a022cba19fcb311656273c3978b39067e229427a85ef0bf6258448c824715aa16b438387c3125e0e1a182c4cd0ffe1a6c174805705f1077e459882b15ee2bec39781df05ee13d42cb41df9656273c3978b3916762cdc26684e5060a091c4d887ff165a174438f86c70e1e16e42e085971592077c43e87c304a20ba402b82c0860b2cec26689b10ffe173459642f595fa2cf2054c0a90459036e0b782f50dde02d2044cb3b088611044568b2b040e273c21a8b3902de0c0421782ef05460a8414e868f01122cec21a8b390e460bbc59b8717088611044568b2b1662144441f868f0e42273c0b78301085e0a8c150829f053a20ac57b8afb06f60bdc5218a29099a034427280570b821f2428f4089870a0bdc51484cd05f2015c013850f166201a403089690a3a15b42b4882b09ca0bdc5958b3705d22bdc57d83050e1e2f9456485c10f860c640ef83e507c60bac06d80d301110e1659d844308821a3c4568435167205bc21782ef166e0a741c78057004e143c4b48575070a22942fd438f88861104288883f0d1e22b45958721139e10d459c82ef166e0a741c788a516710e3e1c786c710ba29021c7c443088222b459589cf086a10bc15182a1053a0a6c2fd857512d2143c1298247119610c21c2ca5f14ba20ac28f40d7966e2cec21a8b39165e1c5c0b7842f05ee28a426680d103d2139406b802703de16fc2e0850f0a6a0c64030896907ca0f8c2b6856901a6036c5a3437b965e2cac59c88a509ea27ec2fd8961000a15d456a85ad08a2099c13787c300ae01b40f186bd01522cb453e822c8663185c2588618863716fc5648b4886171ccc5954305966e2b3c4ed86890a790c0659d8301086a2bf459e4301967600a418080c70a1e2562180cb2b167600a459c842f12b2143c467868f053a0a7c15082ef097e01a41a688a500c2018c2b38b35139e2cdc1518afd10562bdc57d872f09ea0c040b782f900ae2364174833f02c225a41388a430f86147440a89290e010c0659c872f09ea2cec24e85750f9d0bd6030806300d207a406a896904e2147405480730ca2) (ReplayFast.packedGroup 6 0x2cdc44289cc8cd32ad44cb85ad0cb312c42fc4657891202c477046499656335436d85928c6b2a7c3e881088c5f16543e8855e8c3f19044814619932a185627d8a4c87632cbc16d83b083532cb454181a88c270c6414f41e1833621040f0460780520ac2157c2af165918162be87fc8b9f0a1c4c4898504a106a62e781a88bf336ac2ca45f7919e0d344e580948bd31f3436545e7966236b42588db513fd17967308b130bc61fcc73e801f138a39a453d8878821304245058d5f163111262968a7b089235221c7c64b071d0bee2bd857d0c9a1ff417d40518a0e01422f1ce991419177e74c8b068bb73a642ed45d39d2e2c1a177c8b505dd172e45a8e828b8f213c17745c1909e3a0a19bcdcd066d16b66e68a60863f0c7c6d14583863e3692005c31f001502fe05f8da28afb02fc6d2457b817e002a2bbc7e10c25157e3f086148a5b1f846d04297852e17da19ec2970c91042608485f685130a241234331867a0cc207bc0f7166d0b9621782e485d703b417540bd93be02f21ffc33d0bc50d3e1ff8b2e82c7058c59d427784ee2cc20cbc197167500d61a780348a3b039c449404581920d4c0d3804486f70dec59e405993de016212ec25d16710e9e46083a686e70dcc1f14513918e1be20d4cb2d107a06a2285caff035d0e3e326838e85f72a8417d438f871e0bea277c4ef1abe0c7a279cb311b5a12c432744ef89e62cc427784591bb22bf459e8b3b09ea2cba283c1090c9113d60ce82b90b1600a437444f39bae11642774261966236b4258826089db13b46e744ef9b5a2cc400584b10c9d13b66d68db8884f0c7c6cb800b1b461932207c8a50b090ea64ae8b2e85cb108417284268747004c1d142e582ee06f2161c8d111c6135a10fc26514a1054e04a876281af035c122414d811e15640a6400985ca103c004414d843e053201cc6b50586054c12783a90071131e44781270af6155a25ec04f05f112ce31d88ec894f211c302449d919e268223fc041007e16da23cc435167911ce5f0832a88d73ac431d8952812b025448544698bae0522233c19f0999117e7a78f5114ee129c0668b2d08931e2459744318d0e2a72212c86f1671079e59788fb0312079a20fc6910cfe0a9220dcafd15fe288459d4415953a285c4f8862e81e703cc59a44118e4a10cc433440d8c4e10921ffc05508c50fc63e286ac87cb08ac28743d7806223a41c58b3487a3031c57543cd8b1e043a1e4cced19d6223c37889948773139426d84e3166e2cb4426873e84fb09f459843b1965e015442e43af9ebe2cec59e8f8b0c0e1d2421443a5967a10d459d439f966a0e7c39b40f3880a035a01cc03901e50e7e18c8502871f1ff455043878cfe28c21c2c97b07950dee2978bc086d32cec0d78bc0867f027422643398f462914599432f93822cea0bdcb371376222436f85d302f60942186c76707d50c1e59685cd0fe90b4e1698ed8860b229442842ff966a0f1423442ef8cae19644f88e8085d7274c45089df12150ba614b857685a3213c32d8e81091629a2167cb37110a297405442bf9ace2a7a054c0a9166d0a8e1a988728543146c23f429f921e2cda14ec9cb113e259a14dc3ff081a048c1f8841e8513225443e860084db26b42ad42619b72373a05bc3f1016d096e348893884ab2b3c18340cd8ef60332105c4b9082908266cb84b10b21077e07781de840b0c3438141f5935a07ae31686b083cb23240138422836306c459d41df81e21efa0d7c1af167506c61a689b6835f14041a6887682c70d344d8415f885e0bdc23985fa82bb10bc0b784790bf1034619c8b2a815f0ba42c4809d104101e62f68078814704fc3fa40a19366124a04fc289165902560998914811b2ce44f58aa880ef15fc3c1406d8abe13b202dc31910350166391820480530bbc59b829f053a1a3c2178b3b02c62cac0ef843516722cc402c8bf715aa2b8c02d8a5f011a027c1518b3b00b215d40ef843516722b7403687cf004a00a4762829d05420bbc59b842f165e058c22084430a222cc421f855900b6365c3258cd50212192405f8da30c9a32fc59586db0b961ff46d689c3066e0d1c7c5829f09ce12c477684dd1e7e3d7c796829b0652398442780770a0222ec15f84cd13623ac42728b2d1a92206c3f083190c2a1e6c30c83cd155901de0368d9702c633540848649017e368c59d81df0882110c2888cbf16561b6c2e587fd0d1e0a7415082ef166e10bc597843516622ce402c8dad13860cdc151857515ba10fc1948e61109e1f3c01380291d8a1564046805b14be192c32683471f162fdc2588eed09ba3cfc796829f0536028417b8a430e1a12dc4d88d5f09ca05c45968d4900ee35cc38d82d10b223ac42ee809504fa3b641e8890481432ce452f89611056220a04fcb350ace20ac57b859b0616258454487c2811b2cec0ef843516720bbc59b805b14be01b46cb864b02c633540848649017e368c32684410886144459585cb0ffa1a3c14e82a1085e2cbc59880591b5a270c19b834715ba3e2c14f857509ce2fdc2588eed09ba3cfc7af8f2d0546015c05180571676077c21a8b3905de2cdc02d8a5f00da058c2218b2b053a0a845978b3100b22b7414f857509ce0a8c14d82f701a2290c20a815f0ab210fc05784cd011a1c6c4db8b2c811b05c42ee827d04b6241413681af011a027c050815c82bf)) (q (ReplayFast.packedGroup 6 0x242435447418c2e2b8237ec7b90b491b9e2d187528d833b641fd8eda8d771e442ab46099cd21822336cb311cc226fc347873f1cd1189653d82930a5918362f78a4e8a6f00a433641839602060a1e3cd5f0016160c32684590cb6122c33088ab166218142118aa116723cfc4df84dd078d07f676c8edb061a0fec1f981fc80eb2cd4744888d13360d644c780748a1329ec3a0418383062bf459e431d94f62ad217ac3f70641095676888ab1dca22fc1d741af8ab21f3c04382ff0ca215c418c88090985060e59d8183034206640d7838b0c4a2ce44528e611abe1b040ce8dd70312352458c87a3165a1c7c41f86c511ce3d7c776867f13962bec57e8f8b085e0bd426284410976143c0a28f2d04be1b9c3068b3113962ce445286c11abe141c6b38635045214dc2ba856f0efe0c1447a89090d760c747458e750a12219412a46e79662272c59c88a50ab21f3c04386510aea15c426183f707fa1ea41348809049e23f418c86e90059183652f8a09141e07343f3860d145a1d6c12341af8c4a2cec0c187a3166a2b3c41f86c50312239c5968145035e1f0450282ae8c4b2cec21a41af966a26b40d742858ac610520d7cb35035e18b4567817883b728940e641af961e2cd20c1c6fd1676015c36087a30f42076c3738eb1050a0bd4796842f167206bc4528e750f1239846af800b0a0e359c31a85830c9a20ac6eb845915fa3e2c57b8afb0cfe3bb47af8ec50596060c776862483072cc46d686050b3a2a842e389bf091614ec0c188f11d162c4c768866711561d2445f8ee51db23b6c05883eb131a03c40f88a7f0ecd060e2178b39114a272c37480950f5215d456a81828dfb2bf459e453b9d62398400585071ace18d42c1864d08b2171c2458f2d1ebe2cec7628d4b163229ec6da873f1cd2182476886bd0cce0fac55d4183967222944e58915012a2cc4221842f09c60b2c38f843f078a14c41c583bd006e072c208837f0ec214ec0c1831904ca19740b786fc850b1e8459c88a513961e8c596871f107e209c4738e611abe002c36085071ace18d42c1864d1056375c22c8afd1f162bdc57d86e71d6219fc7768f5f16763b1421782f51e5a1f647968b39114a272c6af86c11a922c645968e610016141c6b386350b06193422c8eb109ba3cfc7768ec5134e2cc46d686051542171c24587bf0f522b5444c8a7b1b6a1cfc73486091da2095c33388ab0e9222fc7728ed91db622442d2898d132a28e454e80a705091f664d088fd11e224043d48e8b1cea181432d8aa1091626fc5898ed10cce22ac3a488bf1dca3b6c2d2896500b21f123e6cb39114a3cb473a8f8b1d623bb47308ec5166236b43028aa10b8e26fc245843f0ade297c2d285e515811f1e3be845a8f8b1cd44ef47bf9e5a2ce476282cb00ae0bdc54488f51212105c05a80911d1639d44df8b131da2199c4558749117e3b9405882d314be05c40c185dc8f731dc416947a996721dfc56846259abe002c36085071ace18d42c1864d1cc2181432982cb00ae2cc42ce81af1cea3cb43d08b391d8a23d420b8e8b03e2196c1f5848b0cc222ac17e8ee51da22c4c4df8aa10c4a375a3d3c5ed16561544097448595aa1322097c12f09091e9609881210b751b9e3d08b390cfe2cec4d68acf03d610bc17a8145165a272c24e88770e6e0c644c98809077d051633f89ad03d62b3c3168b39107e1c7c3de88a504da23f447881810bea0efc0a2844c8783140445d41db967219fc59d883f166a18b44d68acf03d60f04373850d0e3a25e44ba87bd030605d457d8af7169210bc17a853d03b6165a360ccd70d8233523d1cb3716760bd2351c04302910c4e08383128c13172c347428b9cd239f454e825684ab2ce426e8f3f1abe002c2c1864d08b2196c6d686050c122a840c187d5137e370c53d895f1b6a265c7348e7d153a174c12a82579d62095a105c42f166e2cb441f85b7055e16fc05486a30d4a2b2418c828b0992082a04fc09f16591a563a48e69117e172c34a47a1967610d204fc71f013d07ae097812103d50f1e3378b13078d0c4e09083128ebb2404354ce8b1cea1aa2242c1210d5d10ee2428f5f0875102e3868bc08627102c189475b93de1b8a37ecb3704a21b1c40d875d0bb918960c282cb005219b217ec75b00cd045e31282fd072e027408b414f966a053c37e4783966213a43c041e19662006443540f98abe17647308a4d01f20d92071c0e301ce07823b3c429086a29bc59b4763966236b4258889a8caf195c799475b9dda22fa3a9c58116251d3e2588a34878f3b4443083c68e8336d439fc4b1132d12266cb866888d711ac244473381ce03ac407837f166e0c64366881e8e63214c598822b1655023e0478740861f0c3c59842f588520bd2380c88f0641170673485c083d720fc0f546f984560912378ce6b0ac51bbe4d384ca89670674599446b896611aa374c69913411b7e59d8bc108cd1b2e5988a4907d11b160d18b2e8d7b2cb40c484e30d891ade4af84a70bb51ad658c85948d6309e441146ad819a165234acee51da21a3e58985e3094f27c473e4035806a09120d3c7c310a6129a024c1a700911a2e4d9836e80572cbc0ce87d90056247214fcb370e3e2b34540829e82b71c7c0ad409f965a2a0c04f4297852e282c6af82e88d1314d455f852e8adf15d42b785fa8d0f15a42b687da8cef) (ReplayFast.packedGroup 6 0x22944e58ec51d6220fc02b88bd166e048408383c5004a10bc29985310a1e1ea47c58ae315aa00b43c787350776081c3638b2b05be2582016cdad085e3cb459b8b2d0e8a1b146a488051abe359c2bd89cb0cfe3bb47308b39107e1b944ef82890e0e1ba44d087fb09e62bdc4d3845911322a7c3028aa10b8e122c0168d49100a357c6b38b2d11322a7c7968e6109a612e425a84c90b76010c352879b197e017c174830d14f619846da88ab132e1a52016c467005a0a8c280830d197e39d433082e9115629ec3a48db5117e19b43b64025966a20fc33f8b3b13962ce44528b2d02b6003c03387450242041c1e288bd1e5a2cdc3628f5f1a9220146eb8ec51d623bb4730805705ee23d448488fd0dfe10bc1978e8b1cea2bf441686e90a1e3e2c04483bb040e1b1c5958cd701520b7c0848319078e009408285a4824322f459b86c5165a04cc09881210f4a0ee405386ff122a277c12f86210f4e143a083c8bd166e2cd459c88a51396041c33f8b2d117a019c59d89cb11fa1ba4056850f0426272c59680670cfe003c45e8b3716761b1417b842f166a23f4374882d15fa0cbc37f8f5f1a92375c7628eb1167202241dd82070ab21b1c66b852f015204242ba83190f920092083c42f0f5215d456e843e815b2ce459b825f0dca1c1c17f408993961d140888b3716761b14217867f11fa26844d38af70dfe2ce454588051abe359c4528ec50dca0a2438380ad153e009647a8e8b121239d473088050af615f432684590cb6122c57e8f8b16722cec02b84b71e5a2cdc7768183011218140128aa10f361aa402f81068113201473085c90d3e011c0218cbf061a0ee414b83c70ee60222083ced1061a0cea056c79103662262044c2df13f5019e59a8b3b00ce0d4c04483c50a1d022641f867f1676003c6eb81831abe114c033808911ce0d347af8d49100a2cd459c88a500ae2c0c0f18b3b107e003c0c1867f08a62c0c7968dd70656019c04488e7069a39d47c58f5f1a9220147628eb11dda398459c805711ea23a474583bd098a12dc05681070bde1c645958cd70b4a0b7c0b141e3885e12fc26281d102de0be416f8cd502122c6413d417396721b343d4416382120f1a056c78d0f1e277c4e5867f13721c1c37482fe81132cdc2144067907e003c33f818306561e343c789df15ee2bec5968b3b166a056c59c88a51396015c45e8b3711ce019c1e283c301ba1ba44d089a7082e094c4dc86cd0512082c3d48ad503f2009439984d3097212141574067907e060c33f800f165a22f459b88e706561e343c789df15ee2bec6af89cb166a2cec59c8057085e11042218067015a357c59d8b351396060c33f800f165a20fc229832b042a22f459b88e7085e2bec7c58f5f02b6375c59c88a500ae058c59b8b3909ba3cb46d68d49100a2cd45968eb11dda398479f88f512123a2c73a80890bde2cac66b822b02122c6465f860505f61894550865b1b6a1aa4245873f0515058e0e8816f02c6134c0b981070bde0c1c59582df04560c3c0f1856f0eee1b1c385814882c72cdc59c859f0f5102b606e824504a600944dc82890e0e1ba44d087330f36269c26984b9055e12d43c381fb0eee02b42648251090614d456a8162890b132425a41f9965a172434f8043134a16dc0fc8b49031e1dbc2f582508417229441f82f70e1a12dc19787ff0f0e1a6c4fd81db05be082a20bc3c50a1d019e59d8b35030619fc0078b2d107e114c45e8b3711ce110c220842f1ebe3524402815b1bae015c20b81830cfe003c41f832b117a2cdc03385ef0111105e06e82450b921a7c0218cbf0ffe16dc14b82e90e1a029c13dc2fb0f9905ce0b7878d0f1e277c10a8b2d167222944e5867f107e26e414487070dd21ea445b85750fea0c3c0b989fa83a317cc2ba843e836709440ed8ad51592058e40885ce81132ce43c6878f13be272c33f89b90e0e1ba417f4067966a2bac595400f9062003c0148b3b0b162114596400f85aa2cec2c58227033a00a41588b351672015c0b1800f0366167408081b903c6105c25a816f097e2ce445289cb117a072c217850f166e1c4c2cb825f14be277c321400f9676121425f883f1676162c45e8b3711ce121417b8d4905aa2cd40b18e751d623bb457e8f8b0a8a0f14217858b117a3cb459b82f7100a357c00582d5044e067401482b1167222944e58ec51cc2015c3d485751b5a022400785c9008e32fc4d28283061a0a5c174827b0c9e181416486530cb6122c33088ab00ce22fc7728ed1162626fc3dc8d7103a22b922a2c83f15fa2cdc473858b085e1efa0dacb37165627ec0da85450aea1a223dfcb37167222944e587a90aea10fa2cfcb370aea28b434485be890b0b5459d819d166a2ce402b859f05f205bc21784290e262cdc2428353077a0e2c59a867f0f7e17bc1e88b2a8f7f097c46789cb048e1ba438382fe890b162c2148b3705f205bc217871302b600a44e5867f107e133419787ff0fce010c2e4850f04be277c12386e90e0e0bfa12ccae30909058e0ce8b39114a272c33f805712122404280834d032e09640b18463065e2cdc2f9842f055e2b8c2cb87770e1626823dcca7b0bcd0b2659c8e8b13361fcc47a865d14be0b220c1c825030508e611c8a3a8f4736d439f47619d622c4a3aeca9d0bbd1c6638c8b2c830719fc05081828ea723c43ae46a991ea))))) (q (q (q (ReplayFast.packedGroup 6 0x170c34e81dc85fb1d1c46684f085c308e40ae41dd8a820cca0e2c16f165614c42948107038a02ba051cb2b040e001c45282f70146077436640a39656081c00389cb11b219fc38f883d114a0bdc384890d05d6277c37285c30e4611cc57b84b905c229f417e80a306d90b8623f813705c2219a183c4050d861c1c04740a38ba2028a17ec92304722aa2170c92706d9033e5988d49100a3cfc7af8e7515fa3e2c59e84dd1cc23bb41708b351d5e2b3c31689ad0afe033c2f0897d0b4222f479687850ef226546eb8ec500be2a7c6af8d6685c32cc457e8b3d00490b4609f85ba801315b400442cf921a2fe448842c98d8e02a2080c04f02010b0e3a3886885471ab42ec422380ae108a102ceaf04462a8c02f41e5845610141de8205048907464b481e4815b0cf46b381d10b2602b43d1428d966e2b3c4ed86c70d9d0a2e1e484fa8507091c372886884fb20cc21741b58f221dec0da427b8ba6129c2ef420b99da1bdc67541f99cea168c0f141f58086219a0f9ce6b1cfa10c20f8c8af0c6107b66e1827d1b81008e0118021133507ae07780f11545041608181051545006600c801b1335078e58988af0c110746469829683730cbc24b842f059d06d649b8320836718f430e8520835f03fc07785a4805b2cec1a6802c83170d647444173815a36d20b8cb2d107a05c440d82c30b75059e01486b882c7001c3d04153965a35243c886b4828b001c3d04133967a2b744ad4131882a3ae2090cd670c69045e79f8b390b4a12445464007800e19fc0504113844e003a088cdad0a122cc2083c4190ae21502056c52d0fa229ea044ccd502122cac36d82f100cf141c30287b90f12352429685e680bf181417d8aa105a100ce0af84cc805b0f0459d4007800e2bf459e400796022cec003867f135a07ac3168b39107e2294136811311fa23c44658afb15ee22f44dc8b37159e017c0198315005a0d0c07485430e9a062c2fa86c70e3e2cc43de811702ea17f202fc183107e059445e8b3708e610bc0a28b2d16620b5429b403396721a143068a4b0d9a2bbc2fa402d8cfe2ce441f86cd0dca059c189847b09be07d2003c007166100962a883e4801f0b5401482b0800f2c040168b3b166a00940038353119e2bf42148f2d166e3e2c1a68e7506a208a46af800b0312003c6eb8b39114a272c7628eb10cfe3bb473080570dd2019c00388cf0cfe272c59a86e9005a2cec012835315fa10a47968b371f160d3473a8d5f001606243c4800f1bae3b147588eed1cc22ce40c1805711ea12dc745850f03da07c41f580330c9a116432d848b0cc222ac17e8ee51da21aa455089e700be03c407d81df0bda155c1158cd7197e01442c98a9f14f5019e2fb842f088612fc28787a9071612d4019857503da07cc0f8864d00be14bc1f58459154215242a785c7137e122c33088ab05fa3b947688b13111a0b84164405f850613b2019c25f1abe160c16e86e50e0e0bfa016cb3916762cd4012800706a6233c57e84291f160d3473a8d5f0f12003c6eb88a513963b1433f8eed030620fc195878f1b5a1ba402f8b3b166a056c41f800f0cfe060c1958af715f600940038353119e2bf42148b37069a39d41a882291bae2ce445289cb1d8a3bb424e86e9134e00b42fb8915085e110c28787a9071607442ba8ad5006605bc53e830f16922cac0da8181093d017e0168d4b05ba17dc40286051542017c2ba87ce80bf2ce459b88a513963bb40b981530bde09a466b853a805b3d7c59a84291e5a2cdc7c58d5f03123ac4730818300ae23d425b8e8b0a1e07b40f883eb005a03c407d81df0bda155c16f822b19ae32fc283859300a2282c1e3402d966a23a41c5850f085e10a43d881ae800f060c59d8b35001e00940038111005a352c40282dd117a2cdc57e8f8b1e5a357c0c48dd713963b14758867f1dda398402b8f5f06d239d402f80f103be252c16f859d01620f1a02fce751ebe398400588050afa193422c8b39166e2bf47c5842f1e5a2cec27181890e1a22944e58ec51d6219fc77687a91b5a181455085c7137e122c02f88cb0ea626e4768866711561d2445f8ee51db616944b28aef0f89017e0338914805b2ce445e8b3715fa10bc27181890e1a22944e5867f107e056c3a287550eae0da4416802d012a1ea402f80370065017e3ab87550e8a056c59b84e3139619fc41f802d0dd21ccc1bf86e506320eec31440338886110459b8b3904520e2c2cf81d0805b277c4cc825f0c42081c28786a700662caa003cb39167622f401284e303121c346af800f1bae22944e58eb10cfe3bb47308183107e114c195878d0f1e3d7c1b48dad13be39d448a809501122cec59a89cb1672229401284e303121c340c1867f001e0da441f832b0f1a1e3c4ef80950886245443b821515ee2bec22988bd166e10bc3d486e90aea2b5402f84e30e0e1ccc529803703720ecc392838b051a001c016852e80bf26e412985ef0a1e0e2c595805f03a102266a582dd100a181417d8aa10b8e26fc24580679f162cdc2178f2d09c61e247628eb1166a39843d486e90aea14e418682830cc222ac3a488bf1dca3b443478e69132e36d453d8b1905d21f3c5178cd480bf05bc187402d8a92022a012cb0100ce00944678b3b0cfe272c59683530dd210a4056850e804b2cb40338745022219fc0078f5f16762cd40ad8dd71672) (q (ReplayFast.packedGroup 6 0x2cc4088807b1ae2007419081c9012f025c1f440859cc213bc6a48cd5021220142be87fd1542171c2458b31165a1c7c41e84410a1e08a40428ec5020e051c03a8609022215646b989290efa35c203acf2d165a3b4433388ab0e92045c45f81371dca29f4169405b95fa016c4758b3c80b703e459a805b165a138c01f818915fa2cf459880750aa21acc0f2407580b6352c4028cd5021215f43fe8b31015e3cfc07c8b35080a3ac459684e3007e06243c488a5139639d457e8f8b167a137473084ef1dda2c0457b8f5f028a028c38484cd11d2357c1a8835308522c641c582291e5a1ee40b385c71bae122c0888e690c1239f412b8193037e1f3c54e856d00e9028e595868d09c6062445289cb119e277c0e5870d085e191c4868883125e24ac05140af80b60b7407c8b2d1a96272c57e8b3d1dda2f845808af71ebe05141318b35167a2cc408688050afa1ff45988d5f04c63cfc59a84051d6200fc0c487891cea3e2c59e84dd1cc213bc66a8b190f72171c24580af06a20d4c1de842904523cb40b38dd7022239a43048e7d04ae0bfc0c58a9c815f27bc27188a503961c3451f8aef121a02bc49780a3036d03e657e8b3d086a2bf459e8be101f22cac2a8812515fa2cf402d8b2d166203e45958025057a375c6a58cd702122c045f08acf1cea3e2c0ac826c824b049413640f997c21a140ea8b31029e016c5968afd167a2c045f08acf1cea3e2c16e80f9057a375c0ac826c81f3016c598814f15fa2cf40a28be104da1c5c4f78af716022f845678b2d09c6062445289cb15fa2cf44678999117a21dc386839f0e6e2434577862b063203e20eac9df04d905664f78f5f1e7e15fc6a58805165a138c0c484dd1cc23bb44678999117a21dc3868f2d0e6e2bbc18c8ec50409053e342805b165a062457e8b3d1602051457b8be10d862b3c271803f114a272c202814f00b62cb457e8b3d04c6043438b89ef080a016c5968afd167a051457b8be1159e22944e581590e2e27bc57b8b0117c22b3c2718189114a272c57e8b3d119e266445e87030e1a0c644868aef098203e20acc4d71226268c4a6866b085217fa0a7ca4f13be094c26b89130852268c4a6893f11d2076421784410ae20e2c33582290bfe14bc1ee85c50f3504362a881e481f317fc2a3866a80b72bf459e858d00b5035e0f5830c80f72cd4202838b01ad016e57e805b08f1017e3c880f880b722944e58afd167a001c03d818900b61e343c789df16621c24474887706a60ef4217842900be009459a871080bf22944e5878d0f1e277c489871f15fa2cf4595868d00be2cac346878d0f1e277c38f89cb0d86293c416882502b21bac3af853c80bf2cd4202838b00be1d1c0ac875f0459017e57e8b3d060e26e202dcb3100f6138c01f8789000e3cfc7af871f107a22944e58afd1f162cf426e8e6100b601ec0c48afd167a1c442718189000e1c7c45289cb15fa2cf446788cd117a1c342178395121a017c2a882df03a9017e3618acf09c61c7c41e89cb16561a3457d8a4f15de06dc057885306060c6440c810d10aa24c40a7840680b72cd420281dd0e12244c485816111d221dc545835106a60ef42178429004a357c114838b04be3cb45958cd502ce1a342838d67153e016c595868d1bae3354283883d0e8a170c391832b05961cc402f405b84721d1c0ac832b0ebe2bdc39881e9125602bc02d837c84732bf459e8307048d08b63d8861305fd07a6335831a83bb138c01f8189000e22944e58afd167a233c45e870d085e219c40c8025121a24ac51f892f06322cac14f868d0146220c0db864715de277a0eccb3d00490756465842f0a1e097c4ef86e50b8605bc220850f0452026c04182670a5214520e2cb3d0049033e11c87d2815f2cac0ec85470c820cca051cb2b10a619ac11c85fa80f7001c38f883d019e2cac17e81d5040e1b340ee8007019e07545988f3f13962bf459e80a306a623a41c583bd015e01ec04e882b08a102be57e8b3d07162c0c7968b2b05fa075410386cd0e3e20f47c58e611bae0c1c372824708e6170c16581c481472cc457e8b3d09ea2bf459e883d0e3e001c59880cf1656081c05782fd0d9a22f4796867f1e7e3e2c7308dd7014606840cf86c905960c1c12385c30389028e0038afd167a19fc051878d0f1e277c16183071371028e00380cf15fa2cf445e8b2b0e3e272c10383070dca028c197842f0fce2cac33f883d040e101412386e50b861c8c23985b9026e05bc165836d0ab207a4002839513ba07ec11682f30151077659a8acf0c5a26b43618a4f071a1ef437285c30e4627442e889e283ab2cac33f878d0f1e277c1b788250625071659582fd048e1c8c3668d4919aa04244e588d9166220147af88a509ba1104114805f14b229f4544856f061d017e7628af715f62cc44e58e751dda041c169814705b22a8c758805e815f2cac17e86cd0cfe272c1e283c301ba02bc16a822703aa2cac17e86cd0cfe22944e582f70e12243417589df0dca170c39181c483ab0cbc294830f11960dbc4158312815f2cac57d89cb11b219fc45286cd015e272c595867f114a0bdc384890d05d6277c37285c30e4611cc16581c4815f0cbc298852903ba0bac4658a8912260dbc57b86a103aa1c2c18582e1015d0776372824711f211cc2e1869d05960772189c6a106150c3e372824711f2) (ReplayFast.packedGroup 6 0xafe2ab855e857b1b4c4f2429f88c222a20dbcf2f166e3ccc0b887990a4e04640db83cc851f20041da88910c6618da141c1591d620a040cf8eb90eda2a7400c830c85033b140ac8ecd02c6067a131c8bf06ee062c55381251eae064c1e642578b061ff20c3c5a3030d07563318eb903a908e608c83cc845b2cec26c84008453033415f41cb83960a5a113c11104f206d2102c2bf146908062ca87010c5d07f6058876c83f70a7c5a441f7803e266a0f4c57512d5061e4af86b7064e061a0f2c13905a107761f5876a83b70d241f783f5168d07667a08b391eae3d647a78f510f163d142548656804b0d9c0128b37167610a20ebc8910369075654c819e83971f4415f41a383fa000c0d141c781fa043a028c1090fa201420ccc681033106560928194838b054c2ec41bf8232043a0dbc2810d02059c2308f3e82cb3ccc0b241a99cea196c45785c683473b6476d83eb07f60fcc0fb419f915622fc33789e1033304947ab8195821e064e2938118831f1a5c7aa418b86b619e20b8c35b1e91059e42f867882cb217c7a441639da63b9a0acced10cc9053e325864e828f15ec326400b801619320a2c64b0c9904967c48692823f3e2432241199f12184208bcf8b0d2504367c5864481fb3e2c30840f995fa2cf207bc42f0ecd03d651381da81d703ac2f440e189b603da047c08f1669037e06f81a881b702141a240d18cf60b0a067c473166501261ab804881771f7459d40af88422cea051c0850aed027e37381f8810b0a5c296407b836a1b5a03ac19b050501460288a9e80b7122c331404183d62a7201ac5a50ede1bf2012cafd167a00d40208075004a0da402d8b2b139e2bf459e8be115ee230c209891b0cd601ea012cafd167a2cc459d803512762cd4012407b9676237c46b842f085202a203acafd167a23ac59c405b95fa2cf40b1404195fa2cf45f08b2d006a016c4e780af0a26010403a88270dca05144994075806a2cb441e809e808300d457e8b0100ea2cb459d8031166a2cc4057851300b6273c2808b3d107a1c7c54180550b6208ac1aa80410346038437284b5037210bc31c8085014501065968b3b00ea00c459a8afd167a2cc411585b106aa015401a8a830e3e20f42db804100f502be59e8b3b167210d202dcb2d167601d40188b350a022bf459e8b0115f600d4541871f107a2bdc5958055166216c4115835500b6144c06786e5034612d40dc850f010a02ec02085bb0efa1ddc3b98251139618f405740cf806a2cb441e871f16762bf459e807500622cd45958b31045616c41aa8055150616dc020807a815f116c20c405b9672046402d40a382e20942042cb2d0baa1ce203dc4410a1e037405d405b8456016a03acafd167a2bec5f08035165a20f438f8a8315ee272c461807b010a0e9c45280750dca209c32381450926104c36888db0b76063c2198ad512cd021657e83a5167101ee01a893b166a2bf459d8b2b1662071203acb2d107a027a01ac0351675016e59c843c806b00d457e8b3c806b00d459c88ea806b00d457e8b3d094900d602d8afd167a0da401a805b165a00c459a8afd167a2cc401240359a92335457e8b3d028a2cac34689cf1abe2c6403d8035104e0c2c26b86a0806b016c03a8b3115fa2cf45808145165a1404474834d065e065c21784410146352466a8d5f163201ec0188b35006a101438f883d1cc213bc23f8b2d107a1c7c280834d16020cbc6a48cd5085e065c57e8b3d028a2cac08488050afa1ff434680311d6239846eb8aa10b8e122c0428825061603f43d88704810b352466a8109100a15f43fe8dd715420d345968031166a036c41e850116020cbc38f81370b72357c58c8afd167a10bc0cb814515ee2cac57d89cf1dda11cc1658853010a1bf4057825300a6118c04882c109ae08043be824f019e09940eb82510666191c14440af9e5a2c047af80311d622cd47c58e611d8a19844558749117e3b94768860902221f3c0668575116100d6595868d005200d4113882b038e0652051cb2b0d1a2cb40188b35080a1c7c41e834d15fa2cf43a2878d093611fc2dc813701b60214441832b013a00a401a8227032902160b7834d0a020b2c05a80f507360e641c881fb0f360a3c18c8265059101ee03a805b0a0210bc57e8b3d028a2bdc5958afb0d1a273c47f807b119a232c4dc805b11fe2cb403a8b01085e2bf459e814515ee2cac57d88a516621a344e7883d1f163bb43a2849b00b2028c4158dd7032e14047af8b2b165a00c47588b350596214c05a805307ae0212051cb2b139e166c19580d105aa089c4b0407b93be097c31c86470a1e166c2c48053153602d42cb40759abe01ec02d8afd167a2cb4580800715ee2cac57d8031033e1a344e7883d1f163bb43c6805902ca0b2c4298075097501ee02d8afd167a2cb400380a30062067c0d0842f0a1e2cac12f8b35080a01ec18c82fe80f7229430084f080eb352466a8b19069a22f47af8eb11cc213bc0ce8dd7021220142be87fd1542171c2458b3103322cb40cf81a1166a101438f811f088208a403d8ec50c1201d4077810306d9028e0d0805b165a00c459a8afd167a06641c5819d1bae2cac0cf89cf19aa35247768afb119a232c48089b902ca2bdc6af82cb10a62c640518b3d160222f47af8b2d00623ac459a8f8b13de126c02c80848147277c12f850e80f7))) (q (q (ReplayFast.packedGroup 6 0x376465f833d19aa2cac36d80510afa01dc6a5808513ce2a840158e75090e39844df8b3b05d62cb45998b391ebe3bb40a3834703523ac42458f41165e357c1c88789166e3cb436b820b1cd22cc46d684fb003501de59c8077166e0e4203bcb2f1bb232fc66a8b2b0db6014419e80ab0c0a2a840158e75166212c46d68b3905d62ccc1968d49010a36d44cb85a305f606a40c38f5f167608344ea8f4105aa05b41c8819d0686088c796842f05823bb424385f11cc2232c4668e6900ee0a0413d8ec5033d01de59e8abd109a1c7c316807680bf017c0f840ab967202ac59b839081572cbc7af8b3b166212c4599820d16560bac59c82d502da0e440ce834304463cb477684871cc23ac46ec8cbf067a335459586db00a215f40a3845905d60b346a4808513ce2a842e3848b0056275473a8f41167236b41608ec51b6a265c1ab402b967200ac0578b3680572ce4599802b16760d6c598402b830a2cf41758b3316722cec1a687df165a2cac33989ad11ca2af42bf8d49197e0bc46ec833d052e181455082fb09ee10e40578f5f16623d04597891d005610bc16a816d033a148c1168053086e0c8c3eb80bb065e0e6410c861b00c625a427087ed072615cc23a84650156089c1778673135a23947768f2d16620fa411f8279000a02c46cb81b502f63abc3b18e610416122c735828503a906161758b39166a2ccc59d834d09ee10e45988b2f123a00ac16a816d033a08b4029843706461f5c05d82190c36018c27087ed12d20e4c055857308ea119427480b18622076a03bcaaf10c60e5c3c040419b2e2cbc65f833d1abe072c6cf8cd505a2098a00dc1851d8a3ac414285631d7201dc02081631d9a1e2c00d80b103250e7e44c898100750d6e597816d07610b067a78f510f160d6c53b82c0873717342b2405180a22cba173c2e7165d0406064810087333d3c7a8878b0fc629dc19d420b84161822173cb3b05ce087a0c3ce75030d0e4659d8420865b1f7c4d6832c8677174415042bf909a175c4d9833a84ff1f0c4e4827e84030afc0028200871b007c3c884c683b3076459c437d967a27ac341435d997e2cac66a86db0abd0b4e6af8b2f16561b6c169426389121e24131419f82b20d5c0cf857f0ed904ce59e846d081204ca0ebc76d03ae13ea0b8cb3d15ba27ac55e848c80833ac476280411e9e3d443c5895706ba09940b84357937e3ac4734860906ad0dbe31086ae82e32a8c0588a9d1d721db476688bf06ee05c21b3c84d0e3e0e5a1b2cb330cea19cc2d743638ce61e7c20f435b9e9e255c232865c86b32004376833686af39f402041ab837606ac25542bd8c4e0af21aac1eb0b490d4626e8b368693058c45f43458a9215a41bd43438cea19c43b2433b8c42113a14ac29516590a7e14f8f2c866f18ec4b1416395b6058a0c2cec502b105fe54283e702fe0f8a089c2b7030a044a199c02913550cae15b80290b4d0c8659589cf0e5d0c6e5978a2116610c562808b2e861f10bc1b841a58882110c0d28307966622b422542f3858e210446e4195832a2cf459b88bc85cb176417e8005057d06de28d8a67036d0b4e65f8cd505a218ba140cb31096236b46cb8cbf19aa0bc42af8b0b050106560ca8b3716761082140cd97153a10c4011810505e5065659c8315165e2cdc4e98673032a2bf44d68b3316760bac196819d09b61c34598841b058e0adc5968a47081e0b941df421f966622b43d941b794c6146a0caceb1197e0cf46cb82d3060e398457e8dd908b202fc59783150db60bac1878cd500a21ff455085c709162cdc1418e75137e367c18d8f5f1dda3cfc59c8f2f032a3b6476d8891131a3b144ca8499166236b4589807709622a4a0caceb1197e0cf46cb82d3060e398457e8dd908b202fc59783150db62cd4175830f19aa01443fe8aa10b8e122c6cf8b37050639d459d831b1ebe2ccc7768f3f16723cbc5988dad0962106c1068db5132e0adc73486091a9239f4178855f0bb210c475c8a99050206dc10f81950c750c6e59b88bc862b2bf45958b2f05d60c3e59d8b330f66031c1874307890e2bf418342fd9b2e2cc46d684b105f90c4e027886c860732fc1814307965e2cac1838b3a861f2ccc59b87b301921662183c9b31186272c17589a10cea1eca181c263111e365c65f8d49052e367c59686690606040c0da42bf9a9232fc0a982be8607365c65f8d49052e367c59682630d7619a217ec2010bb1025e5988097049d0bce066876284c7365c6a480a304c50a0e1758afd032e12cc59d4263932e1d2a06bc01901ad065600181948083098c020828285d7235442441099b2e335c08442e196122cca16ec143083104260848d9f1b6a265c0f642d3817e051a0cac0190329098e13d807782b2067c14080770ed9087e10f8262833332fc5958cd503310b4665f8648832b29346cb8553003a0652165ca2b04a10b2633f826c83c739d455089bf03c6265c0f642c393fe196419b41f383e63ae2160c00306d906de45f8f2f0cc620041a081b684c73d3c24c844704f20d8a0ecc9eb0f51066636d8364832b16543a585d882e320040b88aa71e5a0a7c0cc41719e6605c416081d90329082e2438e60824f049c105830c832722fc1bb8801154e098c3408461024a3cb41e681d9032504f609e86ae83b33d5c26e81d883e339d40f883648583059c34084dd1e81) (ReplayFast.packedGroup 6 0x2cb459785b1033a029c10f841f0b7e000426f83a6839b2cac5978673139e0dc40ce8501165a133419783d70e1e28740e684df11460eca141c283165d11b657e8b3c80e703fc039428385062cf2187c2830a160c3c596444b966e3cb43c5844a88cf10c45998025165d0e661738b130de20e64227c32502c6113a232c09f13e22c4a0d7c341035d118e2c384fd08e111862188b33004a2cba0c5c6090f2e1db453888bf1d9a062a229cb3b099a0d4c2874449863e36b473082570e76067c0f18448831720040c5444980b61db4227444786823b340d7c66f0b521122098ce610262058c76688bf06ee19bc08b81af021d062e1bb8aa70316111a227c8ab117e112e337844993c2111e08b84468877272c26b42e585ca10ec0874447864603f4087c2eb021d04365898a71064a058c08642a58b0229c20e6c1cd054a288a1a2c345167910f62148b3a86ab1db41aa8356886f26fc3cb8432877317441dc44339d8a1d741ab8325086d10c62188b2e88372cf459d8428838f046c41b8300835f03f41918aa7100206bc0e3412f96761d741ab812e86933b141f9432d967a156410d893486032cec59c8f3f09ba0cb2113c6f107320c9411340df81be0c02113c3490865030e3ae80c3044d0fce2e3841a85030a043ae83f2887329c40618398886f22fc219cb3b1156047a218cb31167600942c7820d129d0e7e378822684ff09fc1cf437d86fa2cf2102cd49100a2cb43b683571db23b6c4488797131a06d410242299a92201459681f91626265c011810504521cea1becabf06f910ae2c2801a841737644cb4191841a2cec0c8820b02cd108e15b81910c0e0b320e8c325084505b65988b3b003605b423b81d0884722ac5388349023d108600d8b3d00ba2afc50a837d0f26197a20ecb3d0f2a16ca20dc11b0c120fca20ac3990de210521b7cb2d0ba21ce20f2c84d1396006c45285d1026e07942dd8745122604ec1b789de8833196c2e38023020a03343dc44179cea07cc53a841582c604be192832c812b272c00d88a5012a04bc31089de8813137408f439b80362cf4015c05d158600ac1be4133966a2cf400d856700ba232c4318132872b1c7c59d839482cf2ccc15b819111b9047e4f08167023d0e3673a85a3078d0c3e3398b3716762af44d688e50b1e0c3c2918a468547008c082829105450d4666b8d5f197e35241748b2d071a2cba0dfc2a9018e03242cc416582ca06fa11cc9ad0735047e191811f047106fe14f81bf1e7e11841a84407967610aa0dfc18b037d0a7e5538681024a043c08c822586460cac14f8224837f049419181be831f3d4c14f818e88032cec27181890e190fee42085d10aaa133c37243f5920e24044d0437185aa0b340148844861f006c59b8b3b033a029c18740eb966e2b3c00d80eb085e0dc21f9c76d06590fbe4f0832287af17441eb43e58e160fc2086c8ab117e043214fc29f1e5d002e00583e38396160a086c9e102ce04321eec2ed0d8222e21ebc6d50d5d0f4618e83758e7e17e42d642918046006414842199d8a08621abc76d02c615fc1ab42198432058c7668374827b032c31b801d0ef60c3432a407381de11f2035c06b00e609c209cc67f0c421482056cdad015a2cc2097c12f121a04e409e42a58efe1f2a117cb33045e031c1524293997e357c0e580a305260c721cdc67d073508066af8cbf1a920ba41008b2e879b39d465f833d052e15f40d4865b15420f2404243c79cea0a0414283c3915e1e5a1adce7514ea0d6a1e0c33d00a215f413187d101090eee59b871f109a006c2df87050d8e17441f843b590161c2a1d9c84d08da14fc1d3c8e1048d0bd6160811b0c123b6476d889105ea04421ccc6f102610e366d68b31197e072c088838d01590476339811c84f715fc13d40eb935a03ac3af8564851732fc0f9828b14e107ce73a81f2851f203453385dc838f39d414740c380460414061410d864604340e3401b80362ce459d843486cb2134523435b8eba22bc11343579d6229c201ec4e9075a00f20b9c05102e50cb645f83770cde045c16283cc864b3b14165407b867a01442be8147010a194c55085c702360b0476c8edb112218244c6807a858b278419180fc84ff25fc44c424387fe0f6473583248483090c120827e80db100c162806c83970cf40e58b2e82432cbc283812086573d6436e411f9eae047a086cf5702190c8e7ab86dc85f73cd47a242e79cd6172a08bcf5f022d04967af812485cb3d7c31f415992be0562165c5db02b10b062458158850b257c33042818bb6198213dc5db0cc5021604289e684c729ec4f34227882a177a111c4151d75086654e8eba815702ac597420b841a0caa0edc1db04c503b61138b3080cf014403340eb8cfe0d92073c0ed01d5037e07380de83b7014422440a380a2357c2c9844901462cba0eac3470351067e550838f0351028e55a87d10145066e65f829705d229ec6da8b13013e0f243a04193878a0f420c3cb35135a19fc0c2c135094505ee1658b3481c72cd45678768817b066c55240b1966a18b428180e31435006e59e8afd003501d64ef8074815f32fc6a482e91b5a365c17240ab9662083416a816d0155017e73a805e815700141f48783013a107200dcb3905d6006c59d8077886e0b9a015cab10f2a1e4c43188810179006e1758b3316722cac03b8b2d065a)) (q (ReplayFast.packedGroup 6 0xcf46a482970afa051c6eb840d1cc2116407780ff0b4a036c00d84dd005a3ac47968d5f05d22bec57b87fd1542171c7628eed023622ac3378117021e03f419189e1117e1db43048351022219046b887d50f8e123a076cb35005a2cba02ac9a7029100d608180ff0a362c5a004cb3101b62cec03384e5165e0004596815b109a0b7c004813706de1b141a7400980020bac0548b3315fa2cbc06a8f3f01b6002402a8b3b00ce1364270802d1d6222f47968b37197e35246af82e90a022bec57b8dd7165a3b1477680350d8a20b43a28747085e12d406f81a31cc204ea01ac01b1e7e2cec27284dd00022cb40ad8dd716660a541578e61006a03b209dccbf067a352414b857d028e116400d84dd1abe0ba459687fd1542171c08d88ab0cde045c08780fd0646278445f876d0c120d4408882070076277c14440ed997e0cf46a482970afa051c22c8b3b1d8a084c27084e5165a1ff455085c7023622ac3378117021e03f419189e1117e1db430481111ae206d40f7826b0a321a1c14d40df965a006c15f80de81b72cbc0548b3317c22bf459589cf1662035406d800700e5036e65f8d491abe0ba45978b2b0db633541e0833d052e15f40a380a91bae2a841a38b3b00ce139400d82eb000222f459b84dd166600b47588f2d165a056c57d8af717c22bf4426858101aa3cfc0038dad01b602b436382ef01da209c4168745085e0c2c10380df0e1e1b647308ac9113213ec776839881db2cec0548b3315fa2cb44268be10002056c03384e5165e0bac06a800701b63b1465f8d491abe0ba459586db19aa0f0419e82970afa051c6eb8aa1068e02b4177801b117a2cdc79f84dd005a3ac47968afb15ee0a541578e61006a182417a876d068219bc08b810f01fa0c8c4f08eed117d036e07880fb026e209c28f40d5967611e203dc0fb0675019e0548b33165e0bac0008adf000e2bec57b8be115fa375c033807b16622cbc0008b3b069a14043138b2d117a2cdc36f8295109a2cec1a68b2f0a02133422080dd01360b7c13281a1152e398456f8f3f197e0cf46a482970afa1ff413b8aa10712035443386d31071035665f8d491abe0ba459d8b2f03421564016887f0716037404386511d8a3ac414b833d0afa051c22c85c705ea36b42588eed003622f459b84dd1e5a2cb42c08cd706a203541cc8edb024e17644c5827f0c2d01ee59589cf00e5019e0548b3317c22bdc57d8001165a2cec0ad82eb165e22f459b8501069a1b7c57e84cd03421f3c2ba8559005a21fc1c5844101ba021c328813b1d8a0a547308adf1e7e006c26e8eb11e5a32fc6a48d5f05d2375c2c0806716622cec1a68b2f0a021334000844101ba026c16f8eed03422ccc0168ec5152e22f459b8b2d0dbe0a547588f2d197e35246af82e902b6375c19e82970afa21343fe8aa11cc232fc19e8d49052e15f40a384590b8e2cec1a68501099a2cb417a827711560ebc45f80db0eda182408880ed1ae2072413840679656335436d8067015a2cc46d68eed0c1232fc19e8d49052e15f40a384590b8e2cb403d88ab07320ebc27d88bf1ae600d43b6413b965a213400d85d1026e1fd453e813b0eea1bec35783f10f761ed44d3870b050e132a06dcb2d16760d344488035071207d430140d59d8a00b47588eed0c120952054cb2d109a0bac0008b3b0036086c21781cd165e10a40ce8363014e061459d800105d60d345978441033a140426684291e5a2cb40e680a704360d8c43f8d5f05061c7c00d84dd109a35241a58b2b19aa1b6c054855d026e1dec1b28e6110622cc46d68eb101b502a65988cbf1a92357c1748b2f165a21341418b3b069a0bac000887f033a1404266844106962cac36d8cd50782273c3d08f3f08523cb40e680a704360d8c00d84dd085e0cf414b857d028e12c416a8ec5015215d456a8ae317ee1f3c6d680891dda094c0298173068e12d442e816f03720c843208721057a187c415896f136a3984758827f01b502a659d8b2f165a21341a682eb000221fc0ce8501099a11041a58b2b003602a4320830481532cec1418b2f05aa35246af8b2d109a0d34175800110fe067428084cd08820d2c59586db19aa1e842148f2d039a029c10d83630e3e006c26e842f0d8e0a3438780a91d622b3456487bb01aa094401d81bb0bae39841058b2b165a20c44158afb055e001c2a6830a8417036c6d641bb965a16ec35784550ee2109411a87c2830b2cd43168acf135a04b40c241b9899a3cb438f8b3b00361b1c146870f01523ac43d887b7040e141400d84dd1676169412881b910fa398412383f30dc6082a06dccbf05d20f0425880db13fe0cc430485c1067a0a5c2be8147068e171c59d87a11e7e376427d8eed0829035600d8005113a06ec0ae896b01aa027419a434b96762cbc00082eb115a087c41887ff00860d2c0c98b30874f2cec2144283965a073438f842f0002086c42682eb16760d3400d8aab15662bf457c8af5165e10a443f819d0a020d8c05384cd0882215c10f8a5b16560a0c00d854b076a1c82141c87507761bbc1dc41cd80022cec59b842882cf3cfc21b400185d62cf41418b37157e006c4f5846d16662b7459d834d06fa2be457a82150f261ebc3d587ad1662073400d8283166e2cc42368b3306fa1eb43d587af167a1e4c10a8af515f20bac56e89eb157e107459d816705ae) (ReplayFast.packedGroup 6 0x272c04f89ad093a18b4596884d026a1ca473085bd1abe022400d88a512f6050c2264089965a2cdc1ca80011cea376465f833d1a920a5c3028aa1137e15f40a3845905d210646d68b3b088615fc0ad819d00362294363803b0222022456e89eb12aa00ca044c0011cea1e5c7968b371bb22cec0448ec514aa3bb41e380c30eda036a05bc5970ade248204fcb31016e01ac5978035197e35246af8297167606742218eed01fe040c2ab80ef0b4a1e847588f2d166e376465f833d0afa051c0008e75003618145508ec510b2075408d8089060233543b680ad013d02de598806b165e00d46af8b3b14423bb411f82d51d62272c00d80b708ba02741d040b79676110c3d08dd9033a02247628cbf067a352414b857d028e18140008aa103aa36b479f801b166e13747968b2d1cea2cec5958cd50db602b40fc85a30582105c0eb830081130c1c220403585d6060c59d842900d62cbc59680f5166201ac10d802916762cbc0ce89cb165a006c59b8817056208fc0ad88a5006a01ac59d8b2d003600043d0800702b6067442689cb114a17440f284d30112233c20582cf012a04fc3a287f481132cb42e880fb01e22cec0ce801b114a104c384813f08a61fd40c9882913f500d63638035135a1c44567849d026e15d42b880331286038201ac0011cea32fc6a48297165a2cdc01a8e61067a18146af82e90afa051c32984191d6201ac00d8afd1d8a086c0148b3b165e06743d08817056208fc12582bb05663cb4363810d119e08b477681370ad215b41db8b4707ba046c180876d162626fc04487b9036a048c04c80b681eb006c42689cb01ea16f44bd82dc81eb006c59b80ef01fe086c0148b3b033a272c40b82b1047e229407a81370aea1dfa07ac01b00021e8400389cb114a242c07a810c826f233446589b9003609bc44b816f013a1d6c09c8246821b2cec10d8029033a006c59b87a1000e205c158844315fa156411f824b109a2294068810d167606744e5801b114a1e840038709043600a440b82b1047e0f14294838b10560ef4229889710621ffc04e804306261142086c37b0ca215d40ae8271013a04e414e896b0dca26e412380590985037655185a50315021659d842880d70bac5968b2f166621344e5801b114a2cec0c1815b00d618b411c89ad0b7a1fa445e8b37159e0e5436189b916620d9c3de821302aa0634363825102f205d4147875b017a027444b85710bfa250c4ba8a8b151207ea035c06b167610a2035cb3116662cdc01a8e6100362bf426e8f2d026e3ac46eb8cbf067a352414b857d000239d459d806b19ae11e47628f3f01ba03fc0778265020616942ab8085154226fc09d40dd96662cdc57e806b006a398479681371bae000459d821308f23cfc7628d49197e0cf414b857d028e116466b83cd003613747588d5f05d22cbc5968e751b5a18141a88aa10b46027c3cb82f502e610fc2ba80dd14be2974551855706aa00ec53884fb1d9a293407640dd9676084c23c8f3f165e0b7c00d88a502be057406e809b04e23bb413c89950219060e57e8b3c8277352465f833d052e15f40a38e6108b2335c1e6811b1abe0ba473a8dad06a217943cb876d035e3b3414581f714e103762208b2f0a1e037425e406b9bae32fc19e8d49052e15f40a38b33166e00d4730845900362bf426e8f2d1d62357c1748b2d000239d459d84791d8a3cfc03580ff01de16946d6860508322a8417a89bf0bca1db41a0866f022e043c07e832313c23bb445f406b96662cb459d815b166e2cbc57e8479000e060c00d8b33166e2bf40008b2d197e352414b8dd7165e357c1748eb1026e3cb426e80351cc2084c59d84791e7e39d419e857d028e11643028419154226fc0b980011cea2ccc59b80351cc2375c65f833d1a920a5c3028aa1137e2cb42be814708b2357c1748419167610bc00d8afd042611e479f8559165e04dc16f84dd1e5a3ac4452843f0aea15bc0ae8a89019e20cc18c806b036a26540888eed0275060e00d800115f62cb44268a5f14b2297452d86c70ba20f5c0f282a10f6a2a044d3870b0996069a0b9ce750a523bb413581b5132a044409dc79700cd033e5998afb109a2b3456487bb0f621edc3e186ab0d5e269c5a48853034e1d440674137826e2cec2144137997e0cf46a482970afa051c66a8b2b0db602140008dd7154207545998b2f01aa3ac46af8b2d1cea2cec00d8b371e5a137457e80351cc22cc46d680ad0b8218243cb832508f23b1479f810502c63b3407681af112206d430c4105800239d43cb8d49165a29c421c8023020a033452a40ed868206bc3378891022e265408782190589037e599858b0349036e23c830081ab040c07780ff0cfe0c840c180a99656273c1b64067962629c422740558eda111a01acb2d052a1d1406f40099656273c46c867f0036297c52e86c70a3e146c2e8885b07c90006004800106d22cba004c2eb01522ccc0768b31165a02a45998009081a398459780db05d600b47588afb15ee2f8457e8dd701aa001c0338827139600d465f833d1a920a5c2be814708b2357c1748b2f01fe040c2ab8cd707822a842e38001165a2134776801b114a272c06a8f3f117a2cdc26e8f2d0b0236b41a883990efe13ec56a8d7311321d4402a406781522ccc1758001165e22f459b8009165a2cec03384e5055e2bf406a8f3f197e)))) (q (q (ReplayFast.packedGroup 6 0x357c3fe80591bb22a8473a821b1676162c4a782d116561b6c65f81db0b463b1423c83711a922cb403584b1033e3bb445e8f2d014236b40578e6100be29d41ad82230596058c18040dd9cea168c2c58479167213742ac8ec51e7e0aec10d8eed0a5e0d142b683b707ba0a1409783010f2e1db473081f904b63ac202ccb311d8a20ac41788311656274c014868d1abe00946cb8cd50a0e02fc3fe814704362cec2c58e751dda12c44d5837108f20ae45968d4916723cfc65f82d10526025426e86db0652077c39781d51b5a398416989bf15c21e5c06e88a509ba3b1459589d31dda106c796812f1d162a8c47788f100b224cc0be40dd85923ac406a82c1026203743c88208801f067400787ec81ab1824589829115c1034659b812d062a201a067c445167610a4217821b00ea006c45289d50c3e2cc416a8343092a291c363825d019a00d407b8181025a041c53e8a8105b2214c24f40cd919e0bdc477832f0569030e077804a817b03c403d40b1873e089a056cb130bc627c41e1409f8ffa067a012c025000102564ff874a810b0d340fc407580020652039c2fb0656063c1724025886200945994055966a13ac1bc837280972cd44d68001032a03fc081817a806b00045988213032a006c36382510af202da015c001032a006c2fa84a304a2151c4928742801332fc19e80011b2e02fc130814515420d1c59884b11b5a335459586db00a21cec4cb82ef1d8a35241ae85d905ce11941608b2d0036065426e88ab075e22fc0b1876d03e63b6476d88910b0226340da824300cd001e59589d500e500060008035165d00060048b351676000459e839b05d62bf459b8b3316622cbc16a819d026606fc595400180561e8459d8b2f00022ccc0ce858d000e182c16a8b30800f00040048b350c5a26b4286897b1396163424e801b165a213409a86c7166200245978b3b1666067410d8b35159e288416a823f000e10ba015c8bd166d001e00d88a516761c3c20580b68003002459a862d135a14344bd8acf01c60c2459789cb0b1a127400d88a5107e061c09a871d14be22f4598802b042608e405880eb0f7a0e5c0ba875b0002205c05e809d12ca09c40ae400180122cd44d68b2f061200ac45e8f2d1bae12840008e7500121cb47308cbf1abe072c59a8acf0c5a095c55089bf001607546a489ad016214344bd8977007636b459881ed00362bf426e8b2f0afe3abc79f80070096081c5958cd706a2066c3cb8ec500b60a2c02a404b80122cd4567883f0c5a061c07189ad00361b9403a80b100b100ae59680e510ed00260048035165d0026175802b16762cbc042802b16762cbc0048095056e012c10d87ed1661025657e8b3280132cbc0158b3b00120adc10d804b0fda2cc2004c009166102160c18b33056e2884598404b8056044c5984009803600045978b331676084c0428b37107e00ac0c484e3114a0024074825f036604e4323845316560bdc16f809501ee1b1c217809e801332fc6af800b067a072c30280011bae2a840ea801b165e2ccc59d821308f2001c7628085166e3cb401581890f12138c4e588a51cea00246a582e90222168c05682df0096233c46189df081610bc7308aef0f2e3bb4044875d06ae05641a088bf075d02b66eb8cbf067a357c0e586051542000473a802b165e1e240048d4b05d204442d1800b03aa36b400d8b33167611e479f8ec50962021459b84dd1e5a062427180d514aa176453a835b064a02b446788c313be102c2178e6115de2a8c1aa8a4d04463b3407640ad9dda02841368eb10261027e2b78540811307ac3f987a90aea139a004cb2f16662cec1098479000e021459b883f0056062427180011396006c452800905be012c46788cb119a277c205842f13721b8c57782cf1332041c39381ad04a2189c0ab86aa8013006c0008b33167611e40038085166e00ac0c484e31396229406a800911b22bec04488cf081610bc01982cf0ade2b5457b87cf006e1042044cb33166e03540048b2b003600042ac802b1676062427189cb114a0344374870902c21b3422980cf078a021c13683ed1065012e59782df0036156459d818909c6272c45286e912161c2420088e908a6012c26a8353078a09b43e7872b038615c2015c02b006a2cba035c67f166619cc5958b3b0326037a01ac67f0ce62cac33a8b3b05d61eca015c2eb006a2cec0358b2f033a2cb442689cb003622940448b3d15ba00ac26d83170ac22cc451082d5013e09244d685bd0736115c57c8af5093a06fc0198b2b14d606da04fceb100d600ac2b083171676136c04480351bb22cbc0ce8d5f14420b54106842d13220924125809f1676136c00d8b3d00ba2b744e588a506fa218c3ca88cb0a3a10843748813006601a41de409f9e5e06fc22b8b2b090e3bb47308b2b0db633541c88f3f197e352419e82970afa051c59680011cea2cec00d8dad0c0a2a840ea80ad0b4607e43cb8105064a058c45588bf023e0a7c7a8833714d629b425684af019a1fcc30a402b8002006c0448b3d00ba2b7401a8dd9197e35246af82e9165e01ac19e82970afa051c59689cb114a39d459d8b371e5a13741be802b13d608544318b310c0a039c46587070de6288416a8aa11cc21ba4125823f049a07541f0877f060a145c1fe8eed007602744ca81110726059a044cb3b08522cc40358035165e) (q (ReplayFast.packedGroup 6 0x36340807280173cb459b8b391e7e1022002c0051675002659a838b01e500165978b31000a0ae41758050800b006c59d8009000a2b7400f800b16560ec4006400b818a2cb4005803b0036001456e800916762cbc0ce82eb0356008410e819701c100860628b2d001600ec00d889d000a2b74255898512fe35c46b987770efa1dec03a801d01b62d2411a80ab03b1002e0628b2d000a35c46b987770efa002a00fc01b000a03145968d711ae61ddc3be877b00ea1b1c005c01b15ea2be44e5845b081d001659d80c5165a2cbc0ce8cbf1abe3524174877b0002365c1f187fd00ea117c00e801f07d6002c00d82eb167a086c2148eed1e5a0d8c3d08f3f00422cac66a8293012a0d1c0028af7046608c46ec830300561b1c23488e51cc23ac41a4402b818a008466a8001197e357c6a482e9167a001457b8dd9060608c4119821d1b2e0f8c3fe800b165a0a4c04a834716562cec597819d05d61e8479f800908523cb47768075014e006c217879108be007400f83eb1ae616fc2da87590542221c33b8eb11cc20d22002c0c5165a2cec0048b3d165e0bac10d819d06c600840158b2b139e35c46b987770efa1e443bd80750036007c00e802f167a2cec02b81d3039e014c054850f000a025a017c02f0d8e0c84320823708b625ba017c0c5165a2cf4597802b0f4210bc3c8877b003a00bc0818033005e03145968b3b00122cbc010802b165635c46b9877d003623dc40b885d02ba033c56a89a712fe0902019c045006900be0108b3b018a2cb4597819d167a0bac3d0821b06c60024280842f0f221dec01d80a9064202d448485968057229400d402196762cf40628b2d165e0bac004844110fe067410d836300360b6c1d8821f115a2bdc0188b35004203145968b2f16760bac59e844110fe087c57d8af7033a086c17983631ae235cc3bb877d0ef601d400d86c714b61c2c26f845b079e1aac0a088a512dd008600682f3167615d406787cf03c2269c01786a303690036452815c80132cbc00482d51661002600d88a5167603145968b2f033a35c46b987770efa1e443bd807505d6003400d800910b2031459687910012040c2ab877b009600046cb8d5f197e0f8c3fe80291bb2067c5508b3b165e06746b98d7103fe080c03a82eb167a086c02183c508520ab41178f2d00820374598400d85522bdc57d8afd167a010c01081b5001a2cd44d6802a801b01fc0068b3d0ab20f141d187cf125202740f44021801a2cf44e5801b1676012c1d187cf013a0e72004c0c5165a1dec03a801b0d8e00ec34889cb16762cbc217819d1ae235cc3bb877d0f220bac00489ad0bea221c24e89230042229456e884309b600ca010cb3d074e1e84107825d0e85002675880c50052376459d8b2f033a01d41758d5f00120314596803b1396006c4528add15ea2be407380c5165a006c3bd80750d8e229456e815d036a008400e809d01c9039e4b9898504fd002659e83a70f42010c7968eed1e7e08bc00440e5966208341f440c58f122cba047c0c5011d036e6b980db1ae1038659b89eb1399036e4e389d90991033e00d8d7304b235c2060c0c1008502260ce858b10fe11041534051841a003a027c011002a013c59e850e809f0bac57e8b33056e2cbc5108b30808b0b5459840439676010c1a9850e80873b1473a80e10002365c65f833d017e098459884b11b5a014459d858b0322352414b873b13fe2cbc0ce821b06c6028473089bf01ca051c0ea82db1396006c77680e70f4222f479680eb009e01142e48043085e033c59888a51d12008c1b584e9081602dc52f8088819f03a4217858b1662064400d87b3117a3cb43d08f3f033a08b476280011b2e32fc19e80bf04c212c46d68d49052e1cec4ff821b06c6028473089bf001e0b1c16d88a509ba3bb4097879715c2033c2c58b3103222cb400d88bd1e5a086c00782c7033a0d8c16d8eed0ada13fc13584e7065e093c1f58005050a036c3b68b131d6226b4361812d02920fec12840cf87ba033c142810b01b60cfc3b68b131d6225241c340cf8b16064459687b30f423b1410d800f057635240ce80011b2e32fc776812907ba157c1428cd701b61db45898eb1019e0b22075cb3b0a1d03a659a8eaf0afe071a073cb3b00a2032428740e59676014407280c90a1d03960288b2f1676162c57e87b281c32cec0288779165d0146597805104362cec2c5808d166101ee59d807b00a1023615c8333129d01ee59782b90436162c0078b3080a32cec2c58b2f00a21e840ce821b165619cc4e984290a4a14cc295850f00b2023407880030bda1b5440b85891662139c04e8371001e0e8459682c7047601ec34c806e811b162c0ce87a100362b7445289eb1656274c3d4801b10b2006c56e88a50d8e057404682d51661023617b82f9004e2bf4154406b80362b7445289eb0be602342fd81770d8e04740a883ca80b3086c00d8add114a27ac595867315fa26b42b3838515f22bd407182e1055a2cb41638a470dea03340de405199aa141c5958b3b0b163bb402c8b351d5e2cbc0128d97043602fc0a3806b09ba10d4220844308523cfc79680e1197e19cc36d89ad00a215fc24987fd1cc2194c5988dad09620dc439d8d4913fe0d745708ec507e5038e16a8b3081c3162c15c851113562cc2035cb390f4101665978b31004a365c66a8507017e) (ReplayFast.packedGroup 6 0x1e7410a817107f201044528b3b00ae1b0c4d68033006a091c38a816b006e01645974037855a0b1c03d89550e1a295a016c0750036001c175879d042a05c459d802d0cea0ea2016cb3b003601d4003804100221c6c52f895505d6009c38680bb00a5009e467826c802301d400d800705d605c45998b3b165a0adc18d4007967600e40088b330436001c59682cd01c62cba003cb2f000e00445998b2f167600e410d819d06c61e8479f89ad117a3cb46ec808f0002365c65f8d5f03960e3c49c8e610ffa2a842e38075004e0014776807f0afe39d402189bf0026005410f8b2b05a2239418e837515461e5c76280da800f2cec01c80111666086c0ce8363135a156c0138075003623cc43f83f5102e1104156821f058e2cac00380bd0be9009e0088b33043626b403a801b0d862cec01c80f101fe2cbc0ce83630ab6233421788bd0f4203340688aef133e010a008cb2f167610d44d68b3b007200b473a843b117a2bec57b893b1cc219fc4e580011b2e024465f857f166236b401384b1007a194c01b8b2d1a92210414b807b0e7627fc2e389bf002201142b88943128e09f2022c00116763b146cb8cbf052e1cec10984b11e7e233c45e8f2d1dda006c452807f00ea012c053842f0342011c0218dd7132e0f1c455866f00c60c8c4f088bf0eda02b41ad8e8b00460a8c47784e905e20b7c0444011927639840488001197e26b459d8039005a009c3298b31096236b46cb80371a920a5c39d89ff0b8e2cb433f8af715f6210403d807500361b0c008803d04263cfc21d88bd1e5a22942bf80c300b6375c0ce89ab085e010c16a80cd0b2e15bc044816f04ce08f4032805e806f24ec7308091000232fc4d68b3b007200b40138653166236b479f843b119e22f47968d970afe10bc20081131bae2a842e3803700b61cec6af81ca806f2bec4d6843b119e19fc49d89cb167600e400d88a500ea00dc2ba85710ade1ea44ba8949107604d201ec001135a2cec01c802d1662084c65f80271b5a3cfc21d88cf117a3cb449d8e611b2e02442bf80291bae116455085c700fa138c43b84ff007a26b421d88cf167600e403e8401003610bc048893b1cc200a46eb8459000232fc01680271542171c5988dad1e7e22f47968afb15ee19fc6cb88a50afe210403d856f006e016c39d8d5f039500f66a58737052e1cec02d855900da0f7c1888ba9007a2a1201bcb3b09c6012c022803707a60f541bf407d9276398459d8039005a39d40148dd7000232fc0138aa1137e024422c85c7166212c46d68f3f117a3cb47768d9700fe15fc5968d49052e1cec4cb8ec5078e22ac33780630646278445f876d015a0d6c1518d5f05d1016e65f80271dda01fc75781e300b622ac33780630646278445f8ec50ed900e62c58b011665009621480250ab2088402f8087150a00547588d4b166e3cb403e8cbf0ca21af406580b91d8a00946cb8805017e0a5c3fe84dd01b205140c487891dda100c06983691abe00e41748f3f063a0b0c0ea82eb0256375c1ba81f9058222ac33780630646278445f876d1db60a6405980a4817305fc598407d804a1014010403989f212042b581e68043088403e80b9010e15640108038816f19bc1f78062815b1d7405687971d6200c473a40679626019c0e84089816e2cc203dc01b0dea01d200bcb3b04360222008cb2d07f601d2004c011002e0022031c07b00c60492066c0cd166d036e59d8003050102be00080ae819f05b459740cb8b562cd2062c02505f9002e0058b3a801f0834007408d841a023205ac2e308c502ae001832c8153000408440a7878a000c35f409d854a07ca03dc07b021d025e6af8b2f004a109a04acd5f165e00946cb831e812711840004091811e32fc19e8146811f00046cb8cbf067a02fa03fc01b09ba01d203dc119000603f2039c0030895019e001806680df000c224406b80060e62034c42b1679018e001811680c3000c23c405f80060dea02ec0030749016619c8b3c80af017459e4053837a2cf2028c0031189012e00187ce808b000c21f404193d62cf201dcbef167900d657c8b3c80672bd459e402f900a02fc1304027867a098459780bf004a365a001cb3b00062cc2010c08f07cd003659785b10aa21be2001c00315fa2cca001c00316560b5c2c6800d033a2cba006cafd045e037a001c7a1167216340178b2f033a000c16a8075061e2bf4021843d045e0162001cb3510b200bc10d858d165e003c16383711a922cb416a819d1abe1e8459c8075096215640198afd1bb22644006830f00421e8401780750436163459783711a92357c0198b2d09620b5457e8dd9033a2644006830f0ab201a403180610ca20b5459c8add04360c1428b827707fa0fdc127852b00060e0a010c021165a2cbc0ce85010ce6086c00180bd07ae1a64049852b0a66143c013809100dd00863638b2f05aa1e8459c8add0a1e009c42e88a502b9003636d802b1b2e32fc0028cd507fe072c174831d067a02fc3fe8095151e0b9c0a3834705de3b1459c8add00ea3bb410d8f3f1cea01ec1ad84870a2e29d403182cb1b5a398413b805f0446058c76688bf06b20ddc553800d0042032c75884d11d1607ac2b388ef00d500ce57e819301bd00be15c858d005e26ac597402f843600a44b68b2e8057119c00040218c6e195409e801907d5007e01180190d95))) (q (q (ReplayFast.packedGroup 6 0x2cbc16f8f3f00be13740038ec504263ac40448f2d1abe365c776803305de0074009801916762cc42d88007166a08ac00f80090489007665f83691a920ba400e8b0100050076010809b04ee0074001868d01410076730806b0c12021c3b188ab003a0774020402385de0082006c007166a2cec004800c80432cbc0018b3b069a02d428082df000e2cd47628eb101123cb47768021034208b41a7845309c2068c08d88ab008222fc3b6860906523982010cb3b00a1007e59d8551165d00660098b31000e000c015809504c23ac40448f2d1b2e3bb473a80151bae00640098d5f039632fc00b80030d1a028200cc09f154200cc0fc80351156010445f80710f2e398419440179662001c59a822b002a375c59d802b1d8a084c2ac8089165e3bb4730840500121544010801e802b001c59a805f0326010a009cb31167600ac258809504c236b404b8d5f165e365c66a81210e7627fc1a3801305d600541758013012e00ac04a8261166212c46d68d971abe3354090873b13fe0d1c79f805f09ba001c59d8ec51d6202247968b2f1dda222c1b48b2d1a922c6401682ef002e000c34680a0802f39840358609010e22ac02088bf0eda3b6476d8891130e26340da86e10ec616446eb808d197d00560d48015132e2b846eb808d05a5005673a89cb1d8a001c75880891e5a3bb40fc80351156010445f83550eda1e5c2d28e61118601e2009ccd5002a0bac009401599aa017c26e82eb005602541308b31096236b46cb8d5f02421cec4ff8097068e0bbc00a888b165e2cec0788f3f000e3b1475880891e5a3bb400b802b012a098459884b11b5a365c6af81210e7627fc04b834705de2cbc0018b3b0a0203c40038b351d8a15647588087023600e41608e61061a0b9c042836911d21af40a980190bb1005e4558041117e005c015809504c22cc42588dad1b2e357c090873b13fe001c0018eb10c12398419440178eda0c3400e804d1a92054c00b80030d1a39840504017802e01aa00ccdd70052067402484cd0716015200ac097005602541308b31096236b46cb8d5f02421cec4ff83471e7e001c75880891e5a3bb417581a9002607e4011802b012a098459884b11b5a365c6af81210e7627fc0038eb1002607e473a85a301e22cd40018b3b1d8a2cbc00a826901e200ac04a8261166212c46d68d971abe048439d89ff000e2cd476282130ab23ac400c832713360c3473086b10eda26fc0a980d4802b00dc01e876d0f2e0bb4360830d1cc2007435e84eb002a35240a98016804700d445f88ab00e5005e2ec8dd7011a32fc1ed40158056084c0038b350ab22cec597818909c62a14036827501161334229836106be0bfa009cdad0056365c6af81210e76000c59884b1165e265c5708dd70226054a003c0031676022479680951abe2cbc02f802b1b2e3bb42bf80151cea001c49d8e6100262cac66a81210ffa005c59c8f3f09ba2cc42588213008a3b145258dd71b5a00cc037809f1542168c3cb838d1d5e22ac2ac8041117e015c01e835b1546008c0e24017967610d2009c013119e000c02c4013967610d400b8b31002a3524003800316762cbc3bc8dd71276154473084ef1cea15fc0448f2d0056365c776821305be3b14017850f1542020c115809b0a2a171c4df8eaf0a52014c08d82731336004a00bc0031676001c49d8115165e0624271803f1662084c175804b05be0844266822d013614a427f8897021609d41d68064802b000c5978b3b00620da459640139626011a001cb2f002e000c0038b3480072ccc0028dd9012a357c597802b1b2e000c2c08b3b0b1614040098cbf03961ff41c78aa103621e8443f8d490882087c1748b2b19aa0f4436d82ef151e001c5958f3f00fe02247968eed1d6201ac73088c30d15004e59d8b2f1666086c4b68b3080072cec02f8b3300860f140158015002639d40028dd901123cb404a8d5f165e365c776858b00d2087c0558cbf00fe001c5958cd505a23cfc0e58eb10db6028c13183d1013e0b0c0fc85a30ec6000c20b4089967610a2034cb2f00be2ccc10d858b00d1005e00b8b32810f171c2e0803880e33b14038407d84f600d2016cd97166236b4258802c805337640148dd680f7084c2c582d7084501c61ab80d70ed9018e5538681044a018a034c0c10381019639e838080bf2cdc59d842880b72ccc10682eb0fda2cea02cc9ad0875015e2bf8aec80733b1401c40238046006403840539396084c003827901321e144be8571112e2cba025c5510a1d011e455876d117e0102022c58b0119007e7968e750126365c6a48805017e098455089bf096236b40a781d51d622cbc6af82df0aa208a4122803502d2052c455801f0082081445f40419e7e2ce459b8f2d09ba02da01ec75d06ad00e614281590afe1d8201bce7506b629d41ab40359d623b141604033966236b43a7402d8e7600b2010cb35029a0e2c0108244805b265c5708dd7000a1652013c5930189004600d8075000e05c45998b3b002206745974011802201d400d800705d61e7410a8171166600b42e8803305e62cc416b841f1462188c0134033802200b42e880fb01e201d400d800705d61e7410a8171165617b436a80330cea147c49682aa8067006c03a800702e21e7410a82eb133a2cba016c9cb005a0efc00d8007114a01a2013c027002201d400d800705d6) (ReplayFast.packedGroup 5 0x3524174876305ce05141a382ef1b5a1b6c009835b002201f4758809d02c63bb445f860f00062cc4597800b001a2ccc16a8b3b033a08543b280ce80073cfc0018063085a101c235821f19aa07c2009c00f0002023c1308007166212c44ff800b137a265c6cb800d1666001465f8d5f16762cbc10a87ed056e3524174876305ce05141a382ef033a1d940cb801f1e5a3bb479f8581166601fc00c400f801626f40008d97001a2ccc0028cbf1abe2cec597821516621fb415b8d4905d21d8c2588007132e0084378400b80122cbc59d80171662002c106819d00ea006c0098eb10eca065c00f8f2d1dda3cfc000808f04c2001c59884b113fe32fc6af81cb165e2cec00782b71a920ba40168d97000a37643b182e7028a0d1c177807f003a00862438e60802f000465f8d5f0396002c5978b3b1662003c15b8d4905d200b40478261000e12c44ff80750036004c75881f91b2e00140048dd90ec607cc0b18145068e0bbc01a8dad0db6005c1c8842d080e3cfc10f8cd51dda07c445f846b0c1e018a00bc001197e357c0e5800b165e2cec598800f056e3524174802d011e098400384b113fe01d400d80131d6207e46cb8005001237643b181f302c605141a382ef006a36b479683411dda121c45f8e61002e000c23580770331007e5988b2f05aa2cec0ce80ce8017002459940038006002a00ec003016100660018432802f000c0b2401580060eaa009c0030f390036001803a8013000c07c40078002365c65f8d5f03961cec6d640039676001c02e8002800f2ce40304003800e00ac59884b1012a09846d68eb101123cb404b8d5f1b2e3bb40048b2b19ae048439d89ff068e003400a81a91bae00cc0fc80351156004c004800d1656000c00b8328802732fc009802b012a098459884b11b5a365c6af81210e7627fc0038eb1002a375c01981f9166a3b14597876d02c63b6476d812703e60fdc0134013917e0102006cb3100122cac00680030032222c0048b2b00062cec59885b1012e00ac04a8261096236b46cb8d5f19ae048439d89ff068e2cbc16f8f3f00be13740038b351d8a084c75880891e5a3bb412f81930136375c13b803305de004c4208369015e0b9c03584650072398445585131506175c02086e5117e11bc0fe4019960200245958cd7012e00ac04a8261166212c46d68d971abe048439d89ff068e2cbc1b4820115c2008a009c007166a0f1459d8b2f004a2cb2004c02b166212c404a82611b5a001c59a8b3b012e357c6cb8013003200240068cbe8013072c39d800913fe375c1a3858b00f6064c6a482e9005a008a004c097005602541308aa1068e006444580131662)) (q (ReplayFast.packedGroup 3 0x410f8b051e5a003c04083b08003002459d82eb00062cac2038f2d0f6619d400080a11cc100060048dd90002365c0478cbf001a35243fe8aa1000e17041c782ef166600140058f3f1dda01fc0088eb1003a1d8c6af82e8801f00046cb808f0012376465f838f000e1ff455082ef166600140058f3f1dda000c66b807f167639d400880a10b463ac4730801d0f2e019c1e48d5f07b100360048b3300062cac16d8b3b02020bac10b804e800f000c003899713f202a2005c00316562cec00482eb00ed000e175800f0002023c1308007166212c44ff800b137a265c6cb800d1666001465f8d5f16762cbc10a87ed056e) (ReplayFast.packedGroup 1 0x1662000400a8b330572016c5974001965e000c595800916662cec17587b3018e032433a800d1a92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800040008848000004040002000000000000008044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800040008848000004040002000000000000008044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800040008848000004040002000000000000008044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 99, 157, 174, 182, 207, 210, 215, 219, 234, 251] 0x800040008848000004040002000000000000008044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

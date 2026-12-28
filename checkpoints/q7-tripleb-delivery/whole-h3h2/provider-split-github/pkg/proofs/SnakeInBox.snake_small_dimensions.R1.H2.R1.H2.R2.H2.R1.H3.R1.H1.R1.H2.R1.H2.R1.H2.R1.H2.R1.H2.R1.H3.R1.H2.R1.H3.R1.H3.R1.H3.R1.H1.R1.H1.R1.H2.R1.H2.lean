import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b617c2d84b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x131832))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1d434865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca31461845)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c437869) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21a433865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11620c05803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc357f2fc)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023045f8b9)) (.fork (leaf 0xc21742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x12223c46889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb215c2a853)) (.fork (leaf 0x16629451883) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x4e01c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xbbd702de)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd619431843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba354668c5)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c4784f)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10c145) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea39471865)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcad8e240)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc21742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae35469893)) (.fork (leaf 0xda1ac3284d) (leaf 0x132834))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3346588d)) (.fork (leaf 0x1ca1b432825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d81b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43a869) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb6d66234)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ae324638c3)) (.fork (leaf 0x1021842c851) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc31833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x17e2ec4f89b)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc758723e)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x73066)) (.fork (leaf 0x13a2544681d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbfd782ee)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b234464889)) (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1722644a889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x13783e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1b235c6a8d3)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc35863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e891) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2444688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x10f18d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e899) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a23346588d)) (.fork (leaf 0xea1b432825) (leaf 0x12a824))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f636c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4d62234)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f85d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3545a895)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21a433849) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12222408809)) (.fork (leaf 0x14227c4781f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f80e)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x202304588a1)) (.fork (leaf 0x1ba1742a81d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1b23542c855)) (.fork (leaf 0x1c62ac51883) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5a034)) (.fork (leaf 0x1422744a88d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b232463889)) (.fork (leaf 0x1c61cc32863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422644b889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c64859)) (.fork (leaf 0xf21d439855) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee39c6b8c7)) (leaf 0x1622b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1b43584b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x121892)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba16c2681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x11218f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x10e1a1) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1a23346288d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e42c839) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb8d6a236)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c32863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x10e195) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394568a5)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21a432829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c51863)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x120810)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12681c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x13625c49883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021f43d85d) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11e80c)) (leaf 0x1822e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b23544c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xf61ac2582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3a473867)) (.fork (leaf 0x15a2744888d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1b617c2d81b) (leaf 0x123816))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x105603262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f821) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ca1a432825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x110a1f)) (.fork (leaf 0x1762744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11a804)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436869) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d452825) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be344678c7)) (.fork (leaf 0xd219c32829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14620c11803)) (.fork (leaf 0x14227c4b88f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4581300)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8a1)) (.fork (leaf 0xba1542681d) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c54869)) (.fork (leaf 0x16224447889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee1cc2b853)) (.fork (leaf 0x15629c51883) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3446684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5602c)) (.fork (leaf 0x1422744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19231c62889)) (.fork (leaf 0xe619431843) (leaf 0x128820))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10d197) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23646b859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3946a8c5)) (leaf 0x10f1ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b435863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3a472865)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcbd9031e)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d855) (leaf 0x124818))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10d18f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b6354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe15c27847)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e478881)) (.fork (leaf 0x1b627c4d893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43a839) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb7d68236)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4768b1)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61cc29833) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f636c5d89b)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21c434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ce394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10114b) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc0d7a2f2)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x1722844c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235464859)) (.fork (leaf 0xf21d432855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be36c6b8d3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f89d) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43582d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744c821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xda19422825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10813d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb5d64234)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1181ef)) (.fork (leaf 0x1aa2744c895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c69857)) (.fork (leaf 0xee1d439863) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x14227c4e89b)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x15222414809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x116a2b)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc658523e)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2d84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x1a224446889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xd219c32863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19a3144684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b232462889)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439855) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1161bf)) (.fork (leaf 0xc21742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c72869)) (.fork (leaf 0x11518f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1141a1) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374688cd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7)) (.fork (leaf 0x17627c4d81b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb9d6c236)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xce19431823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2ec568ab)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x13a2540e815)) (.fork (leaf 0x17e27c4781f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da39471865)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc9d8c240)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3945686d)) (.fork (leaf 0x1a625c49883) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021f43685d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc2d7e23c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1b434865) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13e2744d88b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x109147) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2b44888d) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227c48821) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219422825) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d81b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb355f2bc)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c63857)) (.fork (leaf 0x1021c437831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2b452825) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xd219c32849) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4d897) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc3d802fe)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b1)) (.fork (leaf 0xfa1742a84d) (leaf 0x12581a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x14224447889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc35867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1c629451883) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1a433847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x4f01e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbc5712e0)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ce33c63847)) (.fork (leaf 0x1c61ac32863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da394668c5)) (leaf 0x3543a8570ac1562884502a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de33c4784f)) (.fork (leaf 0x107169) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcb58f240)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xba16c2a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xea1942a845)) (.fork (leaf 0x14227448821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1d432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x17627c4d893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e43a859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11b806)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a815) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1be36c4f89b)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21a432849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc758730c)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a22c448889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x79072)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746689d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d234464889)) (.fork (leaf 0xe619c31843) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f7)) (.fork (leaf 0x1b22644a889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ea1d439855) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3184b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f89d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744688b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2d45683d)) (.fork (leaf 0x1b616c2581b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e2444788b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1a233448851)) (.fork (leaf 0xe21b43584d) (leaf 0x106605262))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba334658c5)) (.fork (leaf 0x1ca1d436865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10313d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62744d88b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb5563234)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f821) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1be35c4f897)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433849) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11f88e)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xc217c2d857) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x16224446889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x20238440861)) (.fork (leaf 0x1c62cc51883) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5d03a)) (.fork (leaf 0x1ba2844e895) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746689d)) (.fork (leaf 0x1f61ec3986b) (leaf 0x13b846))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1722644b889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d439865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1a233c668cb)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac3184b) (leaf 0x130830))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcd593242)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742d81d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c728a9)) (.fork (leaf 0x11318f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1101a1) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a23346284d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x85)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a844))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb956b236)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xce19431843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3945a8a5)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da394718a5)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x120890)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1da3946686d)) (.fork (leaf 0x16625c49883) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11e88c)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e3346588b)) (.fork (leaf 0x1ca19431825) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be3746d8d3)) (.fork (leaf 0x10c175) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x107147) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f899) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2744888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45a89d)) (.fork (leaf 0x1b616c2984b) (leaf 0x123896))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c53867)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f821) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668cb)) (.fork (leaf 0xea1b432845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62744d893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb4561234)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32462845)) (.fork (leaf 0x10aa13) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1aa2744a893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c436831) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x18620c21803)) (.fork (leaf 0x17e2844f88f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021fc3783f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc4d82302)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045c8a1)) (.fork (leaf 0xfa1742a81d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1662ac51883) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a23344684d)) (.fork (leaf 0x1ce19c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5702e)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a232463889)) (.fork (leaf 0xe619431823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3945a875)) (.fork (leaf 0x13225c4a889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d439865) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de39c678c7)) (leaf 0x1161ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d2394628a5)) (.fork (leaf 0x15623445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121812)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xba16c2a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11018f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xee19c2b847)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20238460881)) (.fork (leaf 0x17627c4d88b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e434839) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb8569236)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd619c32863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe618c29833) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x17a2d4568a5)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ce39471863)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc8589310)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625449883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc157b2f4)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e334658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1b22844c889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e2344678cd)) (.fork (leaf 0xd618c2582b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122894)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2d44e83d)) (.fork (leaf 0xc21742d855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x107607262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20230440841)) (.fork (leaf 0x1822844e891) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da374668cb)) (.fork (leaf 0x1ca1b432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb6565234)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e821) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf61d439833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ba36c4e89b)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13422843) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x202384688a1)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16228448889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x72064)) (.fork (leaf 0x1ba2744a88d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d232462889)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc32855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1be36c678cb)) (leaf 0x1da2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2582b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x118a2f)) (.fork (leaf 0xc21742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x11718f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235469855)) (.fork (leaf 0xda1942682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15629451883) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ba3446688d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x87)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba56d236)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe61ac32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x102145) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea394718c5)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xca58d240)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235c69857)) (.fork (leaf 0x108a0f) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f42e83d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc357f23c)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x138840))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10c147) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844f891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb02150cab3054200dc5508033004a009c2d585a7134a21e414f8aa315be04ca150c2b5006e2a841508ab285530aa478c42c185523c5a150c5a70b560a8215fca17142a2afa15eca0f15610aee16c884f155d0ae62b7855c856b2b8455142b387522c4c1d542b1954e14d40fb42af9d82131c76142ad92d62afa154cf1302a23c52153c9a5053d0a864d28879053d07f60fe8aa6853f1a0414dc9c113210a6647a88f7157d0a564318ab0852334dc1278d38851f063429681fe851b239c5b588e484ff2a84401827e851712dc58b84b8851305442cd42818aba2aca13fcaa1134a1a3435b427d86360c540864279824209b442a88ec84ef2a9c0c6852d033d0996190826484eb0634258427387b60f5c08941f783ee2a9a138c7b504d909be4748b6711d909b647c88f3024109ae35d8aa084d31afc5504265863a0432131c13d027e044a130c389070e043212fc5730f5109761be837b0219096e79a8f448347068c6cc424b8346365a11dc1a31b2908d60d18d92845f068c6c8416382c632ca116c1631961088e0b18cae8443058c656421f82c632aa0bdc17b194908760bd8ca2843705ec650421982f6327a109c17b193905f60be8c8683e705f464241f182fa320a0f6c17d190107ae0be8c7e83d3002c63b41e7832e307a0f2c1971839076e0cb8c1a83b3065c60c41d782f22ff20c2c18517d907560c28bea832306445ef419b83222f720b5cbcf033605ac5e041d383362ef20e2ca9f0c25070e4c78b6f132506f637f8701157d06de5578845143227ba0d8c1270c92245c31f41af82662a8a0d3cdab10c636b20d1cd8d0002363a0d0cc890e86322a0cfc1f3154d00b6551812f005a04d20ccc08b010d064e5fa8bf7031f194c554417d98f604a463e417b9932326c0bbc18f154d05a66448af71915059e65a8cb702cb06f45534163994e04ec65440e38d1e038c555411f98ce319461c8af118750336627811f18a1002e0058c61189e3144091800b032a065c63080cd181e307c618800b032e05e463080cd18c6311c6248c39187630b460e819f1819048e6118aef184903366288c4f180a2b8c603400b834203340cb8c21032a304c0c98c03030a2fcc091816502ce05a40bb816300163d0c7a08b828017002c5c8416382c62e7a0bbc17b175105a60bb8bb682cf05a45e3416582ca2f5a091c17d17c903360cb819502f206140c88c35186e308c6128c1f181e30446028c0717fe2fb45ef812302d6059c5df8bc117762ebc0668bac82472f3c5e48bcb024606620d0c197032a05e46258c4d187230ec0ce8c31183e30440cfcbfd17ea2b745fb419d987630e46118aeb1849066e0cd8bab024a2eb20cdc167175d06663668aa2832f30540968c16832b05e40c98c0082f306540cb817902d6059c5e88bd317962efc5e08bbb175e031c5d6419783222f820cac18517dd064e0c9819102fa2f8a0c9c18517e106465ec800317b506165f3812717d105f60b2817917a905960b48165178905a60bb8169176905de0bd8177174d05ee0bd817d1e823cfc5c0417d80162e3a0bdc163173905e60b2816b178505960b48165176505a60bb8169174905de0bb81791e7e3cf45bf417980162e320bbc163173505ae0b28167176105960b48165174505a60b4816b1e7a3cec5be416b80162e2a0b4c1631731059e0b28ba102ce05a479c8f3716f105a60058b8682cf058c5ca416582ca059c79d8f3916f5059e0058b8882cb2e5c0b1ca9d1725002e54c8b848013002459d800a82c3002459c800a82a3002459b800a829f002459a800a828f0024595800a800f0024587800a800b00145678006827700145668006825b00145658006800700145648006800300045638002825300045628002824f00045618002824b0004560800282432a7c54d8aba82272a7454c8ab8821f2a6c54f8ab6821b2a6454e8ab482172a34005410994a6002a083ca51001504164198002820720c40014101905a000a07fc829001503f6411800a81f71c9400140f78cee001a079c675000d03b6338800681d719bc00340e78cd2001a072c63d0005038631d800281bf18e400140dd8c6e000a06dc631000d0366316800681af189c00340d58c4a001a069c623000d03463108006819f17ac00140cd8bca000a063c5e3000502fe00385e1000902f600385df000902ee00385dd000902e600385d9000902de00185d1000102d600185cf000102ce00185cd000102c600185cb000102be2cc8008815b165c004409b8a8e002204cc44f0011025e1888004812b0c3c002409386160012046c309000902261838004810b0c140024083857e0002040c2bb000101fe15c800080fb068c002407b8342001203bc19f000901d60ce800480e706640024071832e0012037c193000901b605f800480d702f4002406981760012033c0b90009019605b800480c702cc002405381620012027c0af0009010e0568004807b020c000403b8102000201cc077000900ce0378004806301b4002402f80d60012016c069000900ae0178000805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8861b28dc084370d7c6e742198432086c0d38db084370d946df421986be37320d1c1a304320aac6be421986d2362a0f6c24b03da0aac6bd41ed86d236220ecc23b03b20aac6bc41d986d2361a0eac23503aa0aac6bb41d586d236120e9c1d30446048c648821a83a7059c65e419b8336088410c81ed191d066e0b38cba8327076419f819303aa066c0e9836a88571d1455444239dca075c77344219396110c551416d825206e40c3816c866b0004440885d10690c1e0008334814704a40b8816c810f049c06180a3010d00de01b8ab285bf04a416f4305942a285c1838304883b065c40d441b879a2c5c1e741b18d421e5c0d8441987a22b841e54415931e2d4c4cb441395521ec45a487ae826704cc09b40c1825a0302208c4b11561103e3d88aa8800f001c415440d8efe2a92205c001106910264f68aae880f284c558440582a229ea201ca091561045e08b8aa088031adc55043ff8d722a821fec7ef15550fee3f58aaa858b000416243f9892e2aba1f5c12902d90f8e0a3845487bb04ec3ad411182222a8208dc11b1541045608a8aa0823304645504035824a00d20fcc1f9154d0c4e0028312878b127c55743c189322aba1dfc4b91561053e0a7854883eb07d455341e383c62a920eec1dd154901e6001807883bf077c55241e183c22a921dec1290e590ade00382b6877327bc55743b793e22aba1dac77515490ece3be8aa487631ddc55243a193e62aba0b0c161150d00260048a90873f1fc4555439d8f522aa21cdc9e9155d04c60988aa2825f04bc55143998dce2a8a1cbc1270c7d0e4e3708aa287231ba4551438f8fe62aaa1c6c6e515450e2e3f68aaa86df1fa455541f18992132c55e4191955e28e418a8308809b01343028aa4824707c40918c6f18e2319c632811f06de048c637811f18ca319c63886f71546314462a8c3f0322308c0718c2486df2a840a28aa3189e315461f819103b7308c34f8c2482470dbc0ed8c51189e048c0ed8c4f071a0dbc1c581911882309c0ec833f032607540cd836b03a62ee45698bba871b076c627836f154230ec61f838b0321048e61c8c3f024606421c5cc230196309217ece4d05fa393a1c2c9a10d1a070a1c1c325065604320becab10b1a2ac40c6817c87032a9c0dc8187033d0dfe4c68b6d13250a3e5538181040207f201cc9c110f223b2018c03900620a3a09ac13515450de658e850086d70dac5e641db83b6316218fc31f1e110dd618f8f0686df076c62d419383262fe219fc33f18110db605482a304790d8e72689611c9d0c5e0028112855735cc0cb8d70853b351c6928d2c83f737f447d8dfe83d31fec3f541d7948a14bc55841b5831a12e2030c0610c222a8a0d7c1fb154d06762c6823c832f065c0ce82ab154d067640c8aa2832f0a745554195955e144424b417d8a720c5a0bdc1250bd905e655487b116b61eb20b4c7390f51058e48b8915021d04e655181af15c204e208ec3d907aa2af2074cdfd06c637fa066c99116e62632005c16906da058c0bd8185192e05f40eb81b5001605e40ca819718ee319463c8c23033a03346128c2318ce31945fa8bf701d21a9455040cd97fa30440668c251846319c6328c05180e04743618aa2819b307c6068c1d1866311c0668c5c836b06d461681e9023e310a0ebc1e9023e075c6238c5f001631e21b6c167198105a666a8cd306da330c0b48cc486db0614649821d045a07ce0b38cbe830b07cc1b681db18be06140eb8c4886db31d40ed8c59189e31446398c6715e631920edc185188a310c0ce819182d630a20c2c16b036a30ba0b5c1db06da0dbc0c2819106d605aa1b7c19317f50db619f8c0a86d70dac5518bc90c222f2a1b5cbc900c22f2a1b4cd7f000e36021b2cdb9000a36ea1afcdc7110a37221aec35d154639f42218e7a86bb39ec4e58e7c86b70d6c5578edd14763b6a1adcedb0a2a3b7218fcab31e0a0c7c78141e79e4a058479341e59e5a002479741d7836a30cc0f3833f032a303a0dac1e5036a064c0eb41b5867e30320c9cbf517ee064c0488aa082cf32d40da8cb502ce2aac3b08cb6836b2a940da8cb6834f36b40d38ab105ee36aa1acc7410f510d4e0c1820103f50d06553820500aa07da19fcc050156301a19ec371059a0eb219cc87f134a17d445b433585de0c9416243338f5e2aa2198cec109aa3b0a197c3290f6e0a62196c7a715510ca63dd87bf04d90c9e0508112864734dc69c87c315510c7e2b88315155d0c6e1e3808507990c5e17a84b082cb05943b08aaa862b299c55443118d7a2a82187c18b047901860308aa6861b130c2628112861724244858120815f001405780ad0625039e55186e501ce1b82184c9eb155d0c1e3878711157d0c1650d8a17142a286409087090e162afa167cec1143a3b0a15cc99516aa265a150c32d0a01096655882ed098612ec57d84b4806f0dcc15c4033936e26fc55f40279a6e096469c4025806e00941828ab2804b00cc0128027154e0a841674305954216ac2d389a50d02270443c8990860721f408743019e16163c78642ff90061faa17ec96f12d2048217dcaf903f10be66788d06826f04dc55142e1941a2d9c50842df8e6e1cb216eceef029e3bc216dc87913290b6672683dd1c9d0b3e55182a302710b2e09c8aa282672a8c56f81328587388471b42c19d0e051c74442b59e1e)) (q (ReplayFast.packedGroup 6 0x15160c583ea8a870bcc1e34245831a091217bc29d1a22346215ec7c10f7a048214acab10242124c42b82bc82330bdc14a411782322b4408b454183ea2c0c0fe453f98ce1bdc632416b9c4e0b640b5453d8b1a063411f453b9d8e3b241678eb31d6914de40483b08a63064c0d08cd9043d14be28d81ab0a0114ae0c681ae89fb108c75d84fd08d20b74125852585520dd415a852888072ac41708861057e290c20144f790ee21ec08744d1943a1344558422d8ff62aa2005c1a1045a13dc66b81e70a4a002a27bc1d30015079e2778cc2834332240f38c89191613dc0d08aa889ef05d455241e7955e10ac6454193832613dc550860303cd138e7388e6f09c626d455045299e460792292c1850245148e55882f50a561042290ca2d14560482278c41f084e2af2258c4f10962044a28ec421137a0f4228cc2ed07ae10620a2cc67028a319228ac05913822a8a287c6950d32043a02dc05b007f00fc01a450b8732034c1c9418f831e19441d5405195421bc42fd805109732d141ff405189722a82012c02500a200d2284ca3b0a0f1454557450585e20b12281c411077e0bb427fc07b0225135626a88be86c30d8408944fd9d8e3b241578eb11d6913ee675821719d90a2e5588183098a0a2a144ccd906d1066e2ba828882d738bc7208e52823f05ac08f819a89ef079c026819289e733ac3c28cec89e3023c1ed82b289df33ac1048cec87db39341f68e4e89d72a940898475008a078a274c09d0181139e02a81f489cb366c15d8d9c89c739bc2148e7089c334dc3de8d3889b71cbc1de44d5968222f2266cc6718ca05540ad8112898f09b4090885511dd13067548eb91d8d0fd61fa8112897f12fc55843978c920e5a25fc4bf0a520efa25dc645072d036642588b701b222fa25cc5fb0de20c4225bc5ff147222da25ac58d031a0db2259c39d01da0cca24ccaaf0926126224fc26f093d09061208af90485078e55281dd15ea078a258c2d507ae0eb20aec15f02ba2af2256c36f16ba0ff2255c815102e0afa254c0e7071a036c24942e185c22ac2253c75f0eba043a252c5f702f5127e558818d0b1a05f447688e905ee14ec208449d827609ca24dc69b15421ff4377864b134a09aa16fc75d05bd126655783a1076e211439f8120892f266c4d182be892b274c4ea810e866b274c19a42118416084413944939432286c0904491837606ac552816505fd123e553829304ed12360c78aa08917065c14b83fc848f0914572824685f72a9c17d81f6866b20fc19a429385260a9455e448988f211d404782b2890f0b341624485844a0fea240c22b0452043223fc2d1058911f60cb829706dd11ee40a87f707f911e6100820504e509ee13d828707f911de0c383ea88eb0804102811288e70c542bb8aae80932a94024820503bd11c602081bf006911be72b82d8822b2a8408d8adb022908be1178e4288db38ac721446b9c5638f2221ce031c31069e0d38dec887b37646f6435f9bb237ca155c2ab06bd10ee69e8d50887334f46ab44359a2a34a2219cd151a5d087e10f8d0682cf059c671442d9992338a1b5c16719b90da66648cdc86cb08bc2218e3e845f08bc21e8e2c845f086421d8e1a843307541b48e0483ab069c1b28dee834f069c0ea8219045e368a0d3c1a71bb507561b581d5087235a21b5c35b086a354a1adc33f086634fa19fc33f085a34aa19fc33f06d6345a19fc21f06b6342210fc213043e33ca109c1670426337a0ccc127002609740cc416783d6059c66541e983762aac0d581c103d22a9218fc81f0c3d096e4e6861c843b2a1438d416b82d608720cdc16b18aa066c19f8c6c83d705ac0f5825b18ad0b7616e831e86bb0d7418f44699d7e3b32233cebf1d95119675e8eca88c73a7475744619d3a3ab222fce6b047511767258e5c88b7392472e44599c96396a22bce491cb511567108e3888a737e470744519bf6383a227cdfb1c2111361118de4834735740d1444b9abe068a224cd351a91111e6878d208017002c67f422d801633f210ecc5503d505ae10e816b185508766138c4083cb3c740f241f39e3a3c82091c12319cd074e0918ce48017048c0058ce8830b074c6664123888e07cc116821d0246061464a444783a63342222c1d3199d079678f81e485533c44154431f9dfe0c7a1bacefb06e90b7676c82dc86bb3b5c16e424b9da6092a11dce79047508d673b8234858339d4160835d1d010b061608e8c888738a421ece17087738041b4cdeb06cb069c6eb42239b52088a110cda70441086e6d2821a86bf368410c41a7845e0d7c1b28d9f034e36ba1b2c3651b790d7e1af8dca834735bc0d141ed9ada07b20eccd6b03b10aae6b381d4845f10e411783691aca0aac6ba436986d2360a21ccd4f086b34ec219cd27085b344c1b5cd0506b733bc10fccdb0427059c66341eb98d6066a0b3c33f02ce087c1098c8d18d207aa0b3c16719710cfe629825b984e30f20c9cbbb0325079e5dc819283cb096c0f281e71e5507960f28f3284b7096c19f81e71e510cfe0f28f3085bb0b74776835b1dc50b7616e8ef68497092c775835b1dc1092e16e8ef4847708ec1ae8e8484770b047484235846a0d74741423585823a3a111c223046a069c6db423586ca3712111c35f1ba508861108223034e36d2111c3651b8508861af8dd08437086c11081a71b65) (ReplayFast.packedGroup 6 0x9a61358b3f04d118460b884768c1734041138d0285ef349469882f68983395c26046098b3e3ae2303c8811106043a01bcab30b1200da1a3c425068d065655782d7032910ee21d82aa8c0b2abc16b856f0789180e34589a510fe26421a3c047068d0f3e1e78ae507a118064de894f072517f669b82531a71154e0b981de8a8f032c5518c51028a084a0f5c58906d9076e06581eb0aa5032e6118c2503b6032c551440d9a3634b42064227844e151c5554415933e058c20a45f98a9237d2260c5c3098117ce3ca8797021d07ae0f5811f0a7e31422f8c14102ba0e322afc58d0abd158617a858d0ac117be1ed809f083517b605483c88bd707646a08d548bd301dc089418b86e6062a1e4c3c716420f222f3c16b0b79062e1398519079a027c0894067874a019c1d640a38316028a0ecc5d303b10aae2e982aa83db174c0f6444b8ba6112a0d1c5d3034507562e981d4834f174c0d342198ba60862169c11304e60b4c1d545e58d0226944cc42bd8b1a02841e54247857a091a2f1c3710bc30b9416245df879a0f2c210811911dd15b62b4856d09c9177655585a88bb70984140403d8a26140201dc03b007a08f22ecc18d0979175e15e8aa88a4333ac3c68cec89c3138455444d19bfa24146ff440d9a86344421a439b8a1214441cd436189a2148215cc99f10f20ae2074cdfd1bfe03a41b043b3881a2d041d9417582ea2aa2290c5950a4101d603a83c48b332ac40c685988b7f02742df430b9bfa0c2c6ff45d5956214e40d945d39ac60a1c6b041238246336467043779c2a384c1bb45d1955e1d0442585cf87360c265bb83088b9b1bf4381812085cf025c04983aa84eb0b9c16241b39562161c13a405b8366016a006c5a100190ede557840916c60eda2d5caa70356067a2a3c799155113961038203157912ae662842d154a33d467b84ef19ae0da2235c1630b550d8e7298e5506c638ec23542ad92c60ab2254c83d096d0856106821504e5127652d8404889311246928d3089330e2c2d78ab2862b171c1fd40db81b6035c1c841b789322abc249831516b629941dc81b7109e048424e83ac88c72a8c25584a888c32abc15f8abf14b61022222c44508c508ee11d8462843708ec23041d983b2086a0e9c1d319f1048e0918cfa88c7151c23142c18a8e3aaa111c2c11ca23992110c22109ca088c6f345cb8442378a2a4c2211bc10b061608548846b39a411a45c981961a7c55142878b922aa4407828715411726552880b1551171e065869d1545140e2818ab089d3008427445c5935a17120d0c1a11555016e062805a88f711ec5554471864211c20dac2f308fd06665588587036900360068198864b0c94282403f80b200fa2adc31d0ab50c1e1b882d1060d15062a08aa6895b12b45554335922a0cd2216c35b08591716328884b14ca24e22e1ce670469170602e803481c71ce41de40cb8196038c5504137954604d456a813683531114230403f818a06a401f45bf954604d456b82ca863f0c7c52645bd8a92398c160414982921bdc551453b8042007c6338c65099a0524550853f154514a65578e9f1d4a3aec234835d055214a415a83750a76092a2ddcdfd11f637fa2dccdfd163e37fa2bbc577060721fc18145af8b5e2a0455545b7954627041c94117822e2a822dacd2d1a8114de55285ff0a6d154e5508c3b0aa51306125854709810d4e1a98aa68523009c1488abc89d3098c27443bf882202241df45b19236247408745ad954220242d6417b8be605ea2d6caa1134a17fc1ff45ab9342263a2d2cd37057a34e20bac1750e862a922d0c0c3018a04322cfc5471d51166e054858282c31ffc51a81608b332ac429684108b2f2ac429683be8b2b133c50e8ab08b271a8c350810e8b230b541d3412f825e2b9c098458f934e267c1d4458b95561a8c2be4583879a2c541e543a7875a2b6c1d342ff9556129c17f457d816a02c42be8aaa8b0302a41e6448d81522a8a048c091091914862908003022515f63fd84a707f515ce2b98aa68af70154089440b90be102a2bccaa703f22b540d745778d1a26944c7457582ca14022b9c0550ae30a8c0cf456b8d362a8a13fcaa10bfe09fa2b3c3fd032e07f22b1c7fb10020772215c0a9026105d60ba842b155d00b62b1802d0636044a065c0cb0d3e2a8a2b2c1fb1c0d158e551813d013e04d22b0c43f0abf02a41e3455d90f226944c841418282050c55e455b86e20bcc2434559812e044a2abc417085221e415c4553823e07ac0a28c4e8aa31a5c3af860f09490646557883d0321138e1d18b210749117e4e0869b13190e3e5538183040207e20d0c39f16aa0e3a0c2c1a119b22a9c5528cc509de06146708cf4888b138c22f42c189c60b021adc1a108890aae27282aa8437139410d41938342064c1ad8d5684431394110444d89ca11320e9c1a103a515360d0818482cf064c0d081668247068409141d5834213940c981d4834f064c0d084e5034d0cfe0d08193067d0d960c984e503420d9210cc1930342139410c8e1886d7064c0d0836a888f064c0d0835b1aa1087e0d08193043d084e0d08193042507ae0d0819303d5047e0d08193023d108e0058446845f06842728193045d0d76211835c85bb108c16e424b8846092a231ce9308c511867498460846b138c11a423b89c639b411d45499d263a622a3ce931d35))) (q (q (ReplayFast.packedGroup 6 0x80e1018aa48b732ac417985b8899f133c1db455f85e6157a343cec705bb092c16e46858bfe28e43c04683954e06bc1df847489f734942064447888e3b020efc1df15490e6e5518c51028a0daa0f9cdd503e50b7616e8a8080fb33ac6768aa709f60e6a038c07d00e208fa340c18106d901de13983a680df01bc03b823e8cfb10841bf4657840a015c17d4553954a09cc23c8552889721844e388e481db070c4cb88810b2503ae759844b1561001e07580ed000d0e5e1cb8aae8c5328e432b45e58b0e0a021fcc3030bc906760c6819c80eb01d41fc4619921a18a2062c8030c3100d606280348cc70604331467b814e19820afc15f07c514c653685308cf3060408941ff835611d40ff467780b6043233ac90d0cd91746324835889330a8c1c0439794ca2abc51c85d0837b0e5c559414d871a039c0de4149954605240a644158372043402e82768737083c089403d835600f21cbc3971552110c33543978b52169c5408aa90d360e6c3af875d02c610541bf83030f2e0e5c36a84ac87371a6c2d485a715022aa43fd839f09321e543cb8303019a105436d84a486130c241cd46739382181c0664671854609da337c1ab007919b64de869b06fd19ae550865104fd06e60df81b880f701c403d85788cd30a8c3304667851219960f3863c88872a8c02f82a30885165e0c185968cc7083c2a044b7860612da0acc15900f1148e55885850a4506f650a8a17037919862c3818d0479197e2c385d8848b161c122465d8ff617cc1fd45b59a3216d43164289885a0a2430a45db8b12176a2dfcaa3027a16fa26dc74709b5196e0df810c88872a8c21f8442837306e4086439f87f62d441cf431584ce0c5230cc68d07f517ee6a081ec8a8f152430c414d829a044a27ecaa1135a13f21ffc5fb07fd13ae5508c3b0a8d006e00d8019003a13aa32cce0b08a90a7e08f81db18a20a7c61d4657909622da27ec4fd02c507ce6f481fb06ed07960f981e4814708a40514655945e28541d046538b9637d2074c0e90615021e11580868673142428d83388c9f1ce41db45818b121602319c589045218ca1dec7330779173663385cd18c905a655487950ffa05a2326c11f06d118666fa84d19c16185a21ec63b0c32134421e85a50875191e6ea84c08c5326ec15c46258c8218a2309ce471cad04de054813689830d7c0fd863a889b391c26043619d8e3b041b08ec288970b041808eb9055e3b1c234862480271cfc1ee400d8026005400640b7816202da110c44b0441068e0d182208553068c22641f3855207ca22ac61308a919063098e348c2f184c71941d383a6185a091c1230c2d07b66ad81ec8c2b33dc30a46018c022a8a2efc5830bbd18862d48ab2890b089c24244fd89fa2a822dcc5b9156113a600f84e884d309a455045e38592178a2a8c87b0aa106d61b881b482ff01b40bf42ab808a04fc102805500f107860f082aa8ba7135c26c82628a53319c63285d30999111e2948ec285c70b8c162440d888e0aaa10cc6211d810526551814904310766692840c8327064c0ec45f5819e043a219cd371a720c8c2fa42f985f210ca0f0cd11088d077e0f08ad103bd06160c28614895712ac30a46199c121862313c641052107565538cd909de07522e2cb290b89187e633814d18c9029621f80a488d7187c55740b7816e11aa30fc3c515ea0f02074c13b01d1174e00285cc825f04bc55144438c3e2a8a194cd371a72094e12985d2834b0694194412f81520a8c09742579a6e34e42d2825704a60c5a141ceb9088611a47528ea1059e189a101c2030505071603081c4867f2a9c66c84ef067d18de6628aa5154e336427786368acb159430c46439be218ea320cc6702be319231fcd5903d9150e2c2810d04c2150a31eccf50c2902961c480a48c77381c30c4639933e164c0e141bd837a124a31bc36905f118d6029806d0b0511ae343846a814b02941e34633830e0db2310c6211d8518c617c8d1a8c5f0be421a432784e60ba61e883cd05d20c9a316cd5503b118ae17783c68c53391422e846f0352170c232859f1d72189e763862584960b72311c2ef0589188626e84df022518467188e4105b2394a141c28303b911c602c80c508e10ca6114861084e30ca4138440794d6101a30fc0a9025d18763fd8aa886ef10f41bb461b825e2a8a1accaa914ca0d62305cd3704ae34e22fac7b9157d05a63288a6502d1174e12b811287cf0fb40898e4d07ce393a298c9c9001104860968120834f069c1bb4529943e288455f44fd8d1617d4200437591d62d0c47742b586ea0ad2180c3010a51110e18084fc8197182c065853086ef0ddc22141938196182c0c9445586ee1152161c3770585059e0658166834f032c30581a6867f032c305833e86cb0ddc30580cb0ba60d921b5c0cb06d5111e065860b088d087e065860b043d084e0658212823f032c08f42f98c160be2211c60b0845002e305800b1a1e348a117c3770c16032c2e9822e85530c0415442b586020ad230cc3771c39185e3058d0c8c2b182c685461386ee387a292c9c7065f183c4724271865e09c414c4219813a04c20eac60b06ee032c0ea844304d6086216ec30105ba14922dcc58d0b3110e630580cb06d60be40f3821e853b10e40ec417f812e01f4089416f82fe05bc1f5426b8b7237a210acd330539084610882150239) (ReplayFast.packedGroup 6 0x178621286d28baf2a9c02f85390ae1175655882f10ba9152e41e810e87e70c0454043ef87e60fbc27242db93820b6a25ccaa10c9609fa158c05f05610c4625c8310816b2a9405a80b1147217dc3604531954e2ac42968088817f02fc2eb44bd83ea067a255ca43102e29fc29842438b3e1c02036ceb90d0d019603380650a96090a032c06d00ca0eaa187c587061d114617b863e86af01841ab828c889f10844e0861a85e714b417984bc864f18742c48373064d106630e8aa685fb0bf41f64089954e2ac40cc81b301120912205c40b1c990b96227845104d637d20c5c585031507661728c51023e12ac31b81d885cb0b9461d81db095618dc0ec42ef821a098431542e593820894555867f0c85004621f80a905de0042046c2e50bc2023420c436983b60da238fc18d0e3d1c8e11385af16160ff220fc08f07e2107c1d547098a361402375c68d13761572321c5af0b4e15722b8caa7031a15c22e7caaf108a28641d045b59a4a08946888d4b0b69058e0b186c28a07058c15c43a187422aba0ecc1d90c5a08946a54023863a0b12010c02f0a0606ba00ec02100460074557856f01e910f62e78aae885f2acc2d343cd86be0f321f5cde903f6190a1e6c7090879014e029806d07990f3e21783d5079d0a5639f82948243148409043d187d62a9a1aac35507a105360a68aa28c3b0604100861c87d706240d781c707d517a630686ea848b063401782450cc2014c2f4472180c209da38fc71f154d0a261448aa481af035c477471f8a72067a171c2c905c50ef63a383bc8e3b01840eb819e87430e845ad83b88e3726445ba898e8e331d043c04639934a18e238bcaa70c3a018c23a46bf8d7e038a205c40b1c9d1b3e2fe8528862f17f418b85a48a672a9c139802f00aa14cc10885408a6f2a942538a390e8214da200c6450801015e1088056853b2a943ae86ce853721e414d42898bfe0ec20c9c0cb1a2210d40ed828903b22aa414e81930c161694002807c8e272aa43fd85d08e23170c2de80eb847603aa387c0b10166181c4dd88e48e1b15bc25846c3811e1b0a385c7410d810a7e0ed829f134a30ea384c26b0c751c1e6928d2c8df3182c37c4705830208fa380ceb908ce1a1a083c8e5020e23b237fcaa7037e016433846fd8b5216bc555869b09591bee287863986062642064c0c90b8e2632314c1630c71039e551869b1382039a283c5f70c510c2628383088df3169400185fd02251bde058830307a51bd602c8aa68c3b2a9c0d78ad903f913ce55582270c3a0e7a027c04f00d208fa090c4f3024201f22e9c5d302810f2e17683d7079517a62f48183022514662c283730a311bce558852d05162a8c12c859704c61bc602a81388ddf1a3c3534031840a015409f8045006201e2376c5270a662af2375c8f904dd1ba623983b68dcf0b4435344a5956615bc2f243f585b2394a1e9c75f094904c617a843f07a503d65578113061a0fd2077c0ef01ea0e92035caa30b1202a4151831b026201ac08946e58d1a29fc4df855c8d832a9425383b08d3b01841c745cd9542098c34e81128a572a9c296852a83bf2a940b9820103bd02f6114822b070502ee05e80bb028a1734551468b8bfe200c360441584da09ba0e9c1d319d6048c2a68cc519862c1467641ad954e2a940d6876280af015c55341498dee052210fc415154d064e0c9821f0d151ac610f86b08bb7176c55946718ce22a9a32bc657154d16fe2df8aa28d2f1a5c553414393a6050a01ec52d0079198e3318aa6818b031455546558caa2aba35dc1d7148d1516114854486df0dbc555437d86fa1aea04fc08f013d0c565408314873f0e7c555405b8656016a1f6c3ed1c991b8e00e801900f91b86011801f00f91b661b7823d832e08f2208c083082104de09b8aa28ad70a8c2b5848a80670a64019826e8cbb197455542fd82760bf22f4c1af005e17a236acaab0beb129c32e42c7858e1782039c073022503ee07d85f480870194021823e80c701b4031823e87eb0b5423543ed9c9e0fb41fa46d3859a0e92368c0610b551b3e55287350a6d1b3615d84d48d930b2413a43c185a20f0202bc2fb035e015c33c46c780da018c124402f835e00bc0cf46c58d362704066436f87162d7c1b741f595fa07d2361c3db07511afe0bb819e8d7b0b1408646bb8116021a35cca8115551ade723845d035211941ae81e5056a092c7638eb90b3e170c35ac2d91cad17462e88aa886e30dc416683aa8023005c00882610b120f1a283ca3d0a0d128e21084371321102e4b2896d157d050e41e840a80a32a844d28050826b2a8c0a1843102690f1625183c48d631a2c31646af884226ec1e645979562044c18685968d5b181c22f46ab95561a6c1bf86df09591aa6048822d073916fe15185be8d4f2a8c2d0810d00b204e2352caa7035614b428c8341154e11d408981830af11a7e03088e48d3b023c08b4677870619da34bc2010d2d1a6629a83190a5d1a5e0c081ae8d2b14d433744e989d2093412a8abc8a1314242804693954e06ac29a86568d2314b429745e58bca2aca311cab30b5d1266553853500be126213ec2cd04fa188a0a9caa1011e107c0a9811080d701ac02783cc81832a84047858e81330ea404c80c08ccf0d6c5538cd919c2199a347c37105e6106204fc3db013e04f4060468b83b60d6c670863d03b1)) (q (ReplayFast.packedGroup 6 0x195c6968d11065218bc2f5843b1bba13041af85211c5e15dc0aace4708ba1ad40d485c30b3e0fcc2de894f0d9d051e0588aab1546143c0558319154e1a4455284a715562aa41b787fb032e12140ce40f78162181c19740f3956616a206dcaa514721a22060c52d154d026e21a82f680872acc2d44009954e063405880bd024a120417883030a0a0aec36482251556164c55485870c822a940fa81ab0e2e169c2d7854f154614040d7851d0df60ce40608474800b2acc2d385330b52274c4ea8aa30a1e270472f85a30b5e16742ac8ef9140227f4002888509f203341b9898d13222aa4688800915562a9c0c68c4f0e56048c16c89a71c4e161466c8aa30a1e27046a58ecf032e16dc28580610c1e07e42f985b104220a5c2b58e3b154a33140c2872f0ffa13bc1c782050c9a0bdc68c8aa105f2095c31f870d0bd63a7c17281fb0586115c0d48043110a228418c8374808737546ee852109a2391472b85c30b3e0fcc2de816b0c7637c46f4834d05d1002613b8061069e2392002cab306e62acc29985a915562a9c4e989d51546143c2d78aa9000a06ac0f48aa50aa217ca002cab313aa27fc2998aa313a6169c28785a915562a9c2c28043050215a42398aa9031a27042d185af0b3a156450089fd16ee140400280610c1e183413b81f9092a17cc0cb829708fa15ac04d847b0732002455281ad050e1ffc3fe848f039a1d94550814702a608740ae847510f21c54176860501e603dc1e78405053100162ac8501156627542998aa313a6169c28781b10b0a010c4e085af140227f41c9819704ee09141eb85e3000a21e41aa40058a662a8c55985a915562aa42d38aa70ab227044e989d50a1e0e4c0cb824505da197c002867b0b0a0a04239818d0b5e28044fe84950c0e04944c888f1021a269c06d847707a20b9c1238175154a0244116832c80872acc2d385330b522a9c55189d513a6143c554818d0b0a27042d185af0b3a156450089fd044e07a428083cb032e09dc295806104220e440218aa313822aa4553822703d209dc2c2887906a9010e24a8607024a15f44c88481154a269c3648643039a072423a8aa102aa010c08843cb956616bc2998aa30b522aac4ea89d30b4e143c55381b11552089c0f4854f031a16142ac85b70dfa0ff4030860f154a1ff413b81f9092a2a8411b8879053618144d383cb0ce50d56030860511ca0bd41aa46738d8611d20d8cab30b4e16a455585af0ce606c455445338a662acc55585a88a6714cc25a8aa687c32a9c2bc862b07be0f8423a468b8b4e16bc06646898bee1c2a333c4211376062a2d5caa7035e07dc0c1805504e514ce5598aa9154e0a8c0c686ff045208ac4e989d50b26156450089fd10f216ac43c8ab30dfe1204554822713a627542c985590b0e2a9c0c682f30546169c311859d0c0a07a4347807b0a6516ae24a8641154a16ac0fa806111ca1c3c21080a90a85190651c83d30bee1b443854605937624744c645598a5a2a9a21bc421086e0dfa228c52d03fd01d630280750ab1040e0818a80823f047c30a8cd90c99108e21184508c5b10b421a844905ee1cc2193c327154d185e4ea86be82cf1cac0b345cb9c1a185a2bbce0d0c81115670684548a93382c32042e58b960b92290c5cb1bed13ce2a482e483db350c0f644bb9a8618b20e9c1d31a39002e0e9800a8247048c68e44358246347a216c1230015032e065843486b7032c68d41db83b610b2184c1db06b5047e08f842c853f28e414f4245848a2a9a13ec309155d005600a827c82c718740b143bd8d122aaa158c2b1154d0e362d38ab282c329840b04389844a13ca059c0b30ded0d5e559858904560e24140431183ae0d5a095c061032e04ac1c641a386222a8205fc9d5077902e605c80be8207040c55985a88207040c61d81db0cce352c0818c3b03b60d6c09187291a3e068c17b863e8873352c0ed835b0246199c39481a30c7e10e429043f98b6219b2081c103156616a214fc7410926212c53289f4828721f448d814282071a3455981031a960a7c66c81d2853f1ca439941038e6e06143fe8667023e313c1fc868b0976040c3ca86df0b4e18e2081c38b094e040c2d3829e89771a2c3fe83fb07fa1d7436f85a70c710fe6333811f189e1ff41fc87970f2a15dc2d343f987fa0fe436b84ba87f31ff41fd83fd0e5a1d7436f83f88e6f314408f86668d171ff43cb80dd07fa1b2c4d2868a8d131a242be470b954a1fec385443999b22a9c5518c51028a10e2397ccd903a606143948d4b03461cbc31f445188921142399c1a30e5e18fa398c63f0345114622881a28e5f347c17b472d989e047c333472b823e0d6a290cd1f1a36085218bc60b0dc6148418b47298016347c2244727954631440a281668e4b129c3378aa48e0312d455146d39bd237c42b245d7934a1a3438d43b387662a9214cc299157e2904477453983be098a236c3d70b210d8e236836287830f045574297832e0a5c25644e7954e085c2734531954e0a5c11281bb0a6107d65538539031a175c151805f03e9139e55382a309cd01de1b980768d9f38ec0b5440d88761034343c4e10d9d0fd6713846d07e918960fd8de91baa15246fa8e0b08aa38ec6ee8df10c76189454085b31555035e06b88e48c93059413b46379566169a315caa709ca06ac2bc461d86e62aca30dc0910c92) (ReplayFast.packedGroup 6 0x188c1fe422d955e14dc4e98362831308b40d5818886c72a9429b874103210d6e03081770a810d560eb853511dd0cbe3fe84a9094e0cba14ec06104120bea14ac37d0ced09a64d28aa50a6e0a7441e84b681ab349406a41ed86b6079c31841498e56026c0a484ef154a330c1ad836283470d5421d414b88422a8c151806a829318c40f640d38296089c3ca87970f9e1f3406981490c721b6c38041499566169a069c38d02962acc1b987970f2a13dc3e687cf044e065c3fe80610c720a9c4d2842111be2a8c2c4803701be04bc1b6868105020b040a480d3034605dc2398269018e0a520facd2d03e90e7604b846a84cf171c13383fa83db3494696835503d90e6616b856f00cd0ba6212808b061d07d62f58317024d05c66ee81f481ef0b5c2b7832d00ce03da06ac63105d1034606a80d1076901265528171065a0124139439584a61c120fac52103e90e1e5578a390e820ef417f8495107a0ee21c0c5ff08021b521b1cd251a5a17ec0f6831706ab3444317414b90f22acc346814b0db62a042d389a513210a261ce864505fe07f608082888297052c540418983122a920fbc253047d052e551868d032e01840f489a50946169c38d806b81be168c2ce8aa306e616041ec83d5042207dc0fe86ed0302052c03541898e8206221a6c5850d490ce62968500865f1d0434240d381a60ffa14acaaf1562192c3228493092a0a541db432d85ae15bc1d640e393aa038a18dc9d505bd0c3e16b856f07490b2e551809d027a0b2a01dcaa70702067c01d865a85e31cac66c8ce085d334b409342439c8a116472b81a90b86090a11ac61d0949088e10d824281d739647298223046a03aa162cd4b154e2a9427781850c621c1c09341df954a144c0ef42c1884227044dd848d06350a5e2f380e485132abc4e9840885070df4319810c84d72a9428981df0e1905b655386ff0149003e007848102d9094602c8480848f0d8c1fa423d8a5a1762116c1c1154d087632c81db08a9083e17a858d087e17b20fac4d10b96076e1358df08363094426c819a835b089401b419582ea1d04557856f032906265528a39051105760b2857082b32a8c09f86f082ab076c30a8cd906d1051e23a8159022504c625e8aa6824f344425d8d250c5d03de1f7847480af015c55340f38c7a079c08f40e585820a0c180405787b60f5c02b40cb8c5e079c06540e188ea044c10783b281bf2a8c151842a818311d41ef83e509c900165598131154e00140798009085e0384553852d000a03cc07280df024e0304004842f01562acc3fe87fb15422a9401f859d0b5e168c43c837f06e61814210841b0a860f541ec81890c55038607280df01c202ac55985af10f214b40f4837f06e6181421085a90b3a168c20d83fd042203da098caab0b5103de0cb85aa81e72acc0798387000a002424a8125156602ac0528aa681e703cc3108aab13a627542c989fd14022acc24a800d0012181c00280ab02621c3c07b8aa68263157c2108aa701ee2392079c4950012001405580f281ef19a403082270ce216bc0f440c189f22acc0608373110a00340048005015628044fe80f7000a039455980c106e6274c4ea842f00862aac2c98587110a002405584f50b3a16bc2d1898d086e1abc1e384af012903de24a80f30abe108434f867081e7049455980a5154d03060608ab30b5d0306500800d13fa22144dd88e500c2274c4ea80431556164c004800501562acc5548aa70ce219a411381e8816315e41f083e908e902962408668812b2a9c1088578801b2acc2d785a9001a2aa404a8495044e162c00481f5154900360068095092a049455980050156275400489d30b522aac2c980a5032e030408682f10162161c12e85e5058a0e5409840a5956616bc2d480a5044e2acc0558669154d029625681f515490036559809513aa10bc0048005015608ac0068ab3014a16a455585af01e50036550800c81e70c0c2eb40a58b0a0bd405240c184520c3a058c197070602f41874095800a03944e989d5085e2acc2d48aab0b2616bc055837f0842254c2c282f5079100265518009092a10bc00289d313aa143c4e08ab301ca0dfc2d74009954628044ea89fd01ee2a8c0798aab154e2acc2d185af0b3a10bc06080b11a96313c395842d13a627542878e5f000a3b3c77c89c110fe0dfc30186fb019a0dcc55089a71c4e051c6ea80090ebe033c0e08aa5198a061466c84ef0c9a10d43188449042a0aa431f84f3058605540d68cd90c9a02ac0ae82eb0b0e02f40c6865f0cc208f404b84c9012a132c2f88293069a0f8a0aec4ef02b905564e989d5156600142178aa301e603042d78aab154e143c05889c110fe0dcc0668009028e0dfc72f81550e4a1b246ea8e271a962aac627872b085a3b3c77c875f03822a94662818519b213bc32684350c62112410a82a90c7e13cc161815c82ab274c4ea8ab3000a10bc55180f30b5e03042878aab0162270443f80cd028e3754713860318762a841bf81251a96313c395842d1cbe3b3c77c81b10ebe1c945528cc5030a336474f84ef0c9a10d43188449042a0aa431f84f3058634946968d110c5e12ec20685bb1bba13042908e2f0a9205520d8c0ab1556161c240818d0db22aa207bc9c101ed06b655980bd0949002628780ab0b0e0634554836f032e002411e415d9d3e389c6a58aab1a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x194c0c58ddf087618bc66c864c804f014455985af036e344455281ab0a26012c101859d0b463b3c0ef84431bd2352c662854d18a2047c04d863f154602a4151862d1a4a034c72f81451d622ac42778ef91c7607ec0cf84530b8e1a340ac8135187613ac1f380d50ca6196422b8cd909f6377c17780a10b8608ec07285bd0c22069c01382910652139437684d306ce053a0dbcecf154a06ac02881df1566110c6f48d4b198a1534628811f013618fc55182a30c5a34940698e5f028a3ac455884ef1df238ec6ea81fb09e617e432c819f0b8e1a340ac8c3b09d60f9c06a84571bba0fac05085c3047603942de861103e633640f0419f90f2267c55180a90546162431980cd06e6128c22782c10d5e0f1c01680550b42044c041806303de19ba0c7cddf031707ec1f58e3b0cb215240508e450b86116c1114189890200da080cd11024d034e55985a681670c2467083a506d607b40fa406b9df2389c16c8169048501465408ab31542067c0288ab1031e2acc0288ab100d6156c038406b98720c242168aa10d1a1ff466c8ce1074a10d422480b31d9e0ff40cb858b09222acc02883731562161477c852d1d66352c71d8dd501a619ac4d285ad10f20e041548aaf1d42389c25186cb055e0a2c17b825905b201ac0c585ef18a218fc31b807d1986070c30f8e5f0aba040435881890485067e55189c10d1a169c2ae418f844e12d20c4c8cd09a902ce540805115622a8455988790312089c25a85a7016506265598aa100a221e434687fd07fa065c0c48aa3054e169a0c4caa503562ac429683531542269434683410946062a059c2a7154501ae55985a7054e157455184210682062a028cab30b5e014403580b282f71a3436a84a7110605ea059caaf0e822a84346827f0b5a058432285a70dca0c141c387a1076e052c059849481a72a8434687fd04fe269443c864509521b5425383d301a60e2a035c5a700a22a84346827f10f20a9c2ae86451546108401b82a3044e124417f806b000209420adc9150da9029e029811280e302a40b640518b5e21e45508189187233646628369154a13bc1848ce1074a18c41628071155e0b3c74f8ef906e60b6402888791542269421a8215085a11246a5863f04421a3471d84a3054616040538eb11d9e056c71382431cbe169a0c4caa3054e169a0b4cd11024d056e55087fd0ca205a427e85c480e321e455080710b4e0a9a038caa510f22a844d2868d1546128c2c48aa301520f241b98581054606ac2b78513006e01ac02a805904e6120403f8070818b127401940a786e617bc1a6405195662a843fe815b155e06242d78aa106e616240ad80510d32029c1138797045a0a02053c05106322a8405383730a6a1ff4062856b0aea168c28b8057031e2a82060c58906e614d4151859b0b46015a028c15b155e029c29a8aa10d1a067c13f84b9134a1a4c32280c100a2124c1c38795036e0c0c14e832e831f09fc1a18345031d06de550868d04fe269405986450a9612da0cfcaa104fe28e4322826882b70c1c1b9853515421a343fe8589006e188c2d1859d044e12040f480e98ad6017402b819f0472160a053cab318720c2466c8ce1074a10d455284ef198a0da43188215085a11246a5863f04422a8434686991baa26942798d2501aa3774290821d0796029c77c8aa50d262a84346869903562abc060805104ae126c29f82cf1d3e16244d28dd51d9e30e466c8cc506d213bc3fe837304aa03a4688862f0876191c050821b0b4e397c0ed865102d213f416d40c1954610fc1518326814f16240d585350b4e144c34a81a505420cac1c185af0b4616741308991014e10842c183c703c603041a482fa8177319c63280bb0e06056c0db42419372266c4c841db9d3e38ec2e1859f07e6119c2de82dd02d63b1c31d8eb906be3ac40f08561189d028671d81da80a70284029824083b711bc0ed8e44879738ec22b82d885cb084c06541db8a92076c2bb424385ca0ea4161824286c3389c61d81551a323acc5508de91c760da409382e507520b0c72284571cae06a42e187110b3e05ac75c82ef08d213ec16e853b01760d820b9c0cd0d46140a038c0a905461624038817309410ef6210844f00b2150a1d4cde90ca60ea212ac0a107b6160a126caa305462a840ac80a9022600b41de809f049a095422084f0877b2a8455181590b990bbe6ef8df10ac9078e050863505de08ac12040b99a7202e469b40ef89c603bc07881e287733a7c61d8309085a10d422482a908a6389c1618e3b08ae06a41b48631042a18fc2fc84d11c8a395c2e1859f07e616f4367863b1be203546ee43a983f613420d1c1a31bbd0a7e53287fb0e821c4c259829e874b19940aa429389ca15b423a808f07ee0ea211bc237047204c20b0c9a302c109261b984250096147c196801b0aa508961128d4b18760c24670863d154216d406a85fd09c214a41b541838c5e0fd421d81f281d73be407541399546146409c813d04c6060c22841dd8c6233641b5415398760da4550862f081901a655081dd040e11d4047815301420444149806904910a7e24a829e871b1fec51c84a70e310db6327810e857f125c0b082be85f31a8430241ad88760f320a5cab30d1a169c3fe81ad155e0624030887915021bac2ae82a70295049e17c812686c70df413241ad81a61ff401b81ad044e) (ReplayFast.packedGroup 6 0xc0c239843d107a17cc25383d301b617dc0d5829d0f01029655983730a6a16742d185af0b1215bc183803706ae06240dc822701d101ae1b9856f08da1b8c370806b084e1c32051ca3901b2141c14f406b90f20dcc67586e30dc2048403e821100ee23cc047858f0d9900b634680b702b60e12008cddd07d500366a58cc50a9a2acc0168373002234440918051001a01ac2d18aa50d22063c627811f05ee18fc2ad83210902179429685a7110a06ac540869b0d3227044c88ecf0b3a028c74f8aaf05b2397c025810309de3be419d8337054e228445588af093e018434e82fb19b215b423c8361083e051c00282ed062616541d040a3884a156c1b98aa50356028c07b82e90ade062416b826b01de0994012402d80d62acc5528011001a169c540802c80d700440068aa315662a94296805108e202a4151818d0b0a168c2ce84b5014a14f42aa855f05e610c4056862a805b1a4444286c48037314466c864c801b2acc77c85af0b4e397c00d802d001a21e403582a705b2352c6ea8cc51bd207ec61d8155154a13bc66c8ecf077102f6557800508c602c205dc06104ed02c644b889d074101ae00d8e9f1566169c72f802d05b238ec7138d4b1baa33142a6842d1a22048c22482a9001a37a40fd84530586115c0d48aa509de3be4628811f05ee346431f85f909a2391472b85c30b3e01ac34684eb02d237741f5816b0b7a3b3c1f9406b80363a7c55985a71cbe00b416c8e3b001a07ec7138dd51bd2352c662854d002234440918c51023e0bdc31f85f909a2391472b85c30b3e34640288aa306fa02a4151842d08920aa422982c308ae06a42d78aa509de3be403583bd0aba13ac7678169060237742de83eb02d501ae3198ab2801b352c6ea8cc50a9a10b4559802d06e60044688812308920aa416c8e2700363a7c55785a71cbe16742d185af0a5a2a940d584ef00a238ec17a817d0886083c1e7800d0d36313c08f82f71a3218fc27982c308ae06a443c80bd054e0a6c2848c3b134e173c05d821302d237740b88e451cae170c2cf806b189e331419f8aa480d706ac77c8ecf06720c0428685bd052206b40b540179566005c007822902ea1ba42f2402d9566169c2ce85a30b5e0044552805101a62a8c0168aa30546171c0ac818d0b0a14b40d5837d0a3204e402c806b10f204a4114816f0cce05ca035c10d01621a3a016c0a910f206342c2852d03560dcc06682c101621aba00dcab30b4e16bc0088aa503560144051801b154a06ac0088ab3014601440ef85130b4e16bc0698aa3054602a401685c702b22a8c1518aa5014616141be851904e614e4377401b8ade0d5c024869b006e089c1b9856f08da2a940d5829b134e006c24482870ad614aa024caa3054603e2016caa3133e21e42c28373019a128c1de80c30059006e55281ab003609aa013ca7d02c10046559814f1562012455782cf1d3e009c7588cc50a9a2a940d584ef00a2352c71d85a71cbe0044081804b0a36080c688812303163b3c08e8ecf15662ac40a785a70022062c662854d154a014468881230206397c0248aaf059e3a7c75884ef1a9638ec0c78c4f023e0bdc68c863f00d63364326411d833e169c34d85af023a0a6a0cfcc4f023e0bdc68c863f00d63364326418f8c660d8a08ec8a10239062e5528699002338ec6628eb1004e012474f8ab1155e0b3c0a78dd51a2200446a5854d085a048c22482a91566169c34d8e5f0b5e0b647138ef91bd227040fd855d08a630ec161815508ae0bdc0d4863f08ca17e42688e451cae170c2cf8eb91d8e3b3c16e40119a963754662854d085a053c5598051154a13bc5588eb1004e0124688812308920aa42d3869b1cbe16742d185af05b2389c55782cf1d3e06ac77c8e3b0a6a34940088c4f023e026c68c863f1a5a13cc1618457035211944e0855d187602f4767850105ba14347638eb90b3e170c72b8e4502e205a42f58627042502f629a8ab30b12168c1b981ab017a0d3c1a58281079e15b417d40118c66004414a414f804e034c5594049954a06ac55980510a26077c0a783730316012c12482e9084a080c142832d00920f541ec82650dda1c220c5cdd51566053c16c8e27004e3ac45588cc50a9a3be46a58e3b0b5e169c72f818b1566053c1b980510ade11b455281ab0a6a0c1c2c4818904aa017423a82fa831737a40fd8879054e30ec0aa84351a220bdc211863f08a617e416184d108ae391472b85c3047600dc0ec8ddd07d63b3c14b414f9566009c069c5af0b4e21e43624027956201445598aa30c660a8c013837d01f22abc1678e9f198a314408f8d111a32110c6a5854d013618fc31680d31cbe3ac455284ef1c763b3c0358cd90c99047643c8373015216240d585a30b3a1c240eb8527023a177a07cc37315462a940d5851303be15bc23685390d4e0b4403b801b040a056407c80ee804f3b3c0138aaf1d3e01442218d4b198a2a8c55985890c66034c55284ef1df216bc0c5847104c2053a0c5cab1059e1534628811f013618fc3168e5f1d623754279862501aa3364326414f9a2201442218ab1059e37a46a58cc50a9a314408f809b0c7e18b46928e5f154605147588aa509de07ec229814f0d1a30ec2758cd901aa13ec329818e829f21e4662811f1a2234646968de901520a8c72f8051154a13bc6a580cd089e0b0402a83290bd6)) (q (ReplayFast.packedGroup 6 0xe00d800d156601442d7802d0d36000c3cb8023002a00042a886d480472acc006802d0b122ac40118aaf0b5e169c02983730006089c14084730f2e1e54688805105b2389c66c8d250d36397c16787411d3e040c7588ef91a9638ec627872b19c203cc04d8d190c7e34b401d8ab306e6162429a80ac8077270435686071d9e264412185eb017217f429480b31876052c0bd899d1352127c23181fc802b11c41414003956600340168ab100462abc2d785a700a6014400d842506e60b647138cd90d36397c1678e9f02063ac477c8d4b1c763b3c0368c4f0e560bc4079809b0c7e000c2a78229045600ec3618265002a0b1c121807d13821574112403b956600340168d251562008c55785af0b4e16240298d1100da313c17880f31a3234b46a5872b013618fc3fd869b1d9e07a42b5805100360dcc16c8e2719b2397c2ce85a3059e3a7c0818eb11df238ec114822b0902099402089c10076090c2f583170aba0892001cab3001a00b46928ab100462abc2d785a70b12014c688806d189e0bc40798d191a5a352c395809b0c7e1fec34d8ecf073e1d740f4856b00a2006c212837305b2389c66c8e5f0b3a168c16787411d3e040c7588ef91c760a04239825f0d5212cc4e08057048617ac05c85fd0c1614a416980b3000630ec24986b3051203b202bc5350632015c28083ab057609f201dc53500ae01742e08583047200ea036cab30b5e00343fd802d0b4e0e7c028801b00462abc3a084710c660df40868001094e01b412f80dd0d5501b6559800d1562008c55785af0b4e00b40298373003601440c7837d08e218cc086848702321fec1cf8001094e1a6c0f4859d01821bf436e88170e82178430d86a902f22984032c2710071014e34d87fb066a1b1444185f30ba21b52016cab30b5e00340118aaf0e82006c5588051154611c42c482a3015218cc130805315662a8c028801b08e218cc13080a9054616242d78023155e00b45584053884a0df40c7810d0bc6000424382cd00a6089c3ca87970bb61a0403285930c0e11cc0898055147204bc21e88ab0945014e1668425154602a415185890e821fec03684730a9e1aa4340806506e2098c08983af00a501b62128aa301520a8c2f0833d01220ebc0bc812f00aa0e54139405380aa037a016c33500a6089c3ca87970d02181c2c9868b08420b04016405380362acc0288aa3001a2ac419a874108e218cc13080a9054616243fd858b06b2174420986d50122125408785c7010e0b7c0ac8265021a05dc04681f6805b014c227402595460514628839b0195008e00d8511156600343fd80510b5e169c2d1859d005a21e4011869b01a627041b9829b05d2269c45082d70ade00dc196830f093e089c114838907b20f5410880610ad607a413285750ace0d5437681810466046425886bd02ae009407882b680a7014c2bd40239566014400d8aa308e202a4151800d0b121fec1b9842505ae06542b780370312008c1138001063a0234036800d156616bc2d38037044e162c55180a9054616243fd8051082618a43ae831502b2094c11f809f0cf101b619e830f075e0244097840f00aa12c41298181047d00b6288853508860c642ba8389006d006e6ea8eb11562003477c8ab300a2352c71d85af0b4e397c05b8de903f621e400d86c5054e389c66c8d2518760b641848d1119c2048c1d2842305ee3464229863f1a5a0b0c2fc845709a2391472b85c3047600b42d385af0d360a6c4d1837310f21b1412089c11cbe3ac455887fb1a9615bc01b846d044e1c8c23d88171d9e03942de816b07d637742f583230df2215c14c402d955e3a7c167859f08ca3b3c036401b816e07ec6f48ab30b4e397c6ea8eb11562003477c8d4b1c763144395842d014231443958ab30b460034028802d00d6006c31e8cd919c1006e692802d05b238ec71380b703f637a46a58dd518a21cac2168ab31a22048c22482a908a60b0c22b800d156216bc2d380371d9e0dcc028856f08da168c0358aa301520a8c43c8e5f1d623be417b8d190c7e34b42fc84d11c8a395c2e1823b01ca16f40b583eb1bba17ac0b48d370c160ca437c801b046601544798857198607fc227835481432abc74f8397059e389c76782d91a22048c22482a908a60b0c22b81a908ca0b747638eb90b3e170c72b8e4509a217e431f82f701e63364670402d954602a41518ab30b4e21e42d7858900a200b411387950d0205cc3198421089e145402a82610582029a016cd2500a231440068ab30b5e169c43c858b005a30ec55181451a96028466c80b2814302dc0fd8de900a22acc2d7800d0b4e21e42c5802d187610e42298dd51a9631443958727074a026c31f85f90cb238ec16c84571cbe2ac44cf80a31d4206a46888aa306fa0dcc3198d250ff63b3c15181450b3a168c2c48eb11df2377431283eb1d823b0c19880a109ba137c51185d30b861be435380e5000216f431486110eba07cc18a843b049a330c17240b79566169c72f859d0b5e16246ea8eb1156200343fd8ef900a2352c71d8535037a110c713869b05b20dcc66c8d110016074c22482a9014a2abc74f82cf1a4a02b40f48ecf0182313c4e0872b05e215740798c3b0136346431f8d2d09e60b0c22b81a908ca0b747638eb90b3e170c72b8e4502e217ac34380b2815b2abc51c87410ff6089c3ca87970502) (ReplayFast.packedGroup 6 0x21844dd8ef9059e06ac1518e5f0e360dcc4d3807101aa0ea401a81d706220d5406b828f11f623cc15585a500be068c03d4035804a000c0268ab30b52352c54086eb18760c242778cd919c218f404d863f0c32389c0a1887905f201c406a83a90e36269c4cd837306fa001c7588de903f618b422982c31a4a3b3c43089bb1df20b3c0d582a3004e397c34b8341006a018402f828d020e38bc521843303460faa01ac003004a06ac151869706820fb443c8a810e36269c4cd804d15660dcc1be80071d6218647138de903f616a46a586eb18760c242778cd919c218f431684530586026c31f8d2502860be4767886113763be41678145004e397c17d8131041205dc03e85a30b3a018c2f9860f018e31441cd838d01aa33141d481e108b200d2031ceb11c4e37a40fd8d4b061213bc670863d0c5a114c161809b0c7e349400181431d9e218443c89bb1df22acc167802700c633141b480d50752116401a81e118a212ac23d860f05320afc24a806c80fb389c6f481fb18760c24670863d0c5a114c161809b0c7e349476782cf04de0a3408388a1113e290c2198009071a33141b480d503460fac717805e80f70fac717407186d20e6c662806f894e154432e406d94d60b8201ace271bbe0fac7178e470d6a1adc2e18e9f088a039407b80350b79018e2c585f480bf1adc3868e9e800f000c430814310f218644dd8ab303560a8c0138005031a1bfc296852b0ce215cc104806104de0a3408388f5148627e4503827100ae1a8c2c985f30e72038c1ee87c70fa600cc199840f14b6001c55f405790f21c6c1b989a70162069401e856f021a020c040865f00ce0c32026c025156214b40d586ff05462acc04485b9090100b643c8ab10a5a06340d5871b156618744d38587036600b4341807f011e018c1d5403583e60fd2019c9bb10f21052012cab3154a2a043fd8741016a000c01a814300da2a0455287fb0e8202d40018035028600943ae85b10b2626ec1bf4025954a00941be84990706017c54087fb0e8202d40018035028617cc2b58a3907660ec41338663009a00cc12e810d05c6098c02b83f90b62164c33e813280db2a8c34d866d123a1b542d4405780be198c133853501c6185c0bb81bb09ce0e7c2df8112806b2a940128a810ff61d0405a800300da2a8c1fc85310eba1e541cf403380be06fc1958034804b2acc540800310f20be455287fb0e8202d401281430be6129c2d4839f154a1fec3a08a81000621e417c80250286129c1d980b50be628e437586c1021e038c2d481a101fa352c2b589bb10c201c405f8cc3187605542a6843505ee34940948ef9059e33641b4842d0892186471381fb1bd23b3c0138e5f154631440a2837d0292088422982c3006605dc00188610e821fec2968a070dfe139c47284c704ba0434390835b025a13e436480e080673ac405983a90066290c47288ef098e0d6c453812d042e03846ea861d1bba0fac71786b71d3e15bc236403390c221e44dd841d103a096c0e288ed020e239413c803304e227dc50182ad09390096001887915022a943fd8741016a00940218050804b2a940018879156214b40c68587077e066454082f9154600940e084a700ae000404e816c804b2ac455180030c320df4151814518a22a943fd8741147226ec43c852d03660464038818d0b0e0efc6618a810dd630ec66c836902aa389c0fd8de91d9e02d41d983b109ce0ca417e8d250a6205246a584391a22064c229802507520b0c21d84591bbe1b4c7178e4700de07ec6618aa511e6229c0908dd5045e0d94075406f91da23bc0378721021606e40d080010be501be47688ef038a0c7c037407191f20344476406f82121aea036cab10dfe12641be85d50219015e2b9807b0225014e38f824500ba1202011cd2509de091c688802280a30be434d845f0093246c36a403b80762aca020c6eb150100ee00185a7137a19fc2ae8a80805b1204044402399b207540f08d371a7202e41bb87c10615000e00185a915650086168847f075e0eb200dcaa301521bcc09a813707b6023c1dd82b3084e13a200ac9a7082e0a6a006caa5154606941be8048801337546f481fb0a8d000e0118ab30b4e16bc1b98003001a006c55787410012089c3ca87970bca1544356803b0be50026006801b155e1d0455985af00461fec2d3869b0b3a168c00a8373000606342c2852d00a20e7c2b581e90c9200bc2958211005a00242a783a700420b2403f82f3057a13fa010c22b0452018455780270d360dcc0c685850a5a120410f851510f20a6c120849f134e02f4361802080132abc559824501121794176800908e6133c32f403b820a0642016c5850d1e01c200dc00d156616bc01187fb0b4e1a6c2ce85a3002a0dcc001818d0b0a14b4028856f094a029411383890036162c2b581e913821d7443c829b017600bc295898d134e127c10881630e1a23ec18681b100de0834105823d01560f0c55e815f0721008e028800315662a8c05482a3031a1614296800d0ff607ac11f822700461a3c179817f00aa05640ae8314804701c4551401b8b3a168c2c286ff090206d434784f90129005600a8ab301a5005655985a70b3a168c2d78aa301520a8c0068003031a161429687fb00a221e40ce8633047e089c115858b077a140c34587350b8e104c0ac8135049e094c17681f10cbd))) (q (q (ReplayFast.packedGroup 6 0xad2012c5a71565008e1ce8590802f0b44240401582ce18f2002c0050b4e2aca009c1af032e0e4c03082fa801709bc38e88ee800f06ac1518030800b21e40018a81000e2a8c33a8025156616a4336891b123a1a6c00a819706de129c00986991a96313c2778cd9198a19347678023059e1a4c30e8ef91cbe175c38d89a70016000c0038aa30d362a0438d89a70046004c29a86750cda247430e891b1566001401382eb0cbe287426182e70126025c00b808b064a0eb40868473024a0db2013c003004a001c5518ab30b522a04336891b123a1a6c00a819706de187433a80130046001438d89a704820a9429a86930356009c01480250026000c0038aa315021a6c00a81970cda14d40d5838f00c21802014c113011e00a403080cf05f616742f9810f052611ec39c841f07e20aec2c782b308e61954255846080532a8c34d860080173ac4005853503562a8c34d820105f601843004015800600940098693035614d434b8023059e001c5518ab30b52352c54086750cda247430e891b1df21a6c6278cd909de397c375801518763b3c34c807100562a0400180071546008c33a869b002a004c29a80250356187455980050a5609dc02e834f06a2142401e85010cbe071c50e854507420aec19286bd0052014a015ceb100de3314005ce2700161cac670863d086a11246ea82a90c62085431f84f30586349406a81711bba017c71786471a22054a014c08b05cd008e5598013156206342914013800e2a8c34d8a8110f20904001866d123a246c55989bd004a009c0118861095616a400981d70a5a14942f9849508f60a6415f84068027000c5408007154619d401284ef19b219b448d891d0d361bac61d8ab30b52008c0d5887904820a6c30e8ef91cbe00ac0cb836f005e00a40158af9004a2a0400380230356000c551866d005a065c55184ab10c221e434d89bd004e01840958107089601940a685b70026281449e80ff018900b60fc820500062a040038aa30cea0094336891b123a1a6c55985a90056065c30e81ab004600bc00284ab10c221e41208015137a009c10480130c1e17cc087847b0e720a6415f8a5b076e15bc25840298052081417d80610c0100a67588e271bd207ec627872b19c218f421a8aa30d3601c43188215001611246a5863f0442114c1618ecf059e00b407d8028802721e455189bd0bd212ac430869b004e112c032814d01ce281c0098278805f04ec10082fb00c2039c019402b80062a040038aa30cea389c6f481fb189e1cac01284ef19b2338431e84350cda246c48e869b0dd630ec55985a900e218c410a800b0892352c31f822108a60b0c0118ecf095621840d5887904820a6c30e8ef9137a009c72f8697006a000c55181ab0d3621e4120829b0cea187455989bd004e00140c680bb04ee00bc1378463017a00f4252802b0456015a01aceb1006a081417d806104de041c69280d5114210cc1d48dd51bba0fac7178e470d6a11742e1844501ca16f46888182806b3ac47138de903f6313c3958cd919c218f421a8aa30d3601c43188215001611246a5863f0442114c1618ecf059e00b4014817700c204c2016ceb11d9e2a8c2558861059e21e40fd8de90016313c3958ce10c7a10d42248e270d3626f40138d4b00e218c410a863f0442114c16180290c1e17cc24a847b080629ac14c4029989e1cac21a8631042a18fc551869b002a21e471389bd04de035445083a91baa017c6ee807a804706ac00186eb18762a8c33a869b002a0a6c0fd8de9189e1cac2778cd919c218f421a8e270cda247430e891b1df22acc4de8e5f1562063429685870b320efc0218d110232352c03882f71a32108c093863f08a60ea41618023032e0dbc2538ecf198a00a443c813b0d3a23b4073826c8053133427d8ddf07d638bc72386b508ba1c441fa81f3009614bc28d83211142167420880390902183c2f285f30ad209ec034402395462acc55885870a5a06340d586750d36005437582770d06023c027802d0052045a003c02503560a8c540800315660df40038693083214d402d849905620e0c33b825d05c6044c131808f0dd621e428081cd0392044408d842900c5001e0128003009a2acc2d48d4b06fa3be40a182cf03560a8c5408cd909de397c6f481fb0dd626ec30c887910c230ec7138ecf0612338431e8d25013618b431f84530586001c75880350d36171c2c9839b025203541d4802303ae0c441aa80d7051e0b2c47d88f30b4a13d415581a3007e044c1f5825d021a0b2471786bd0d6e021474f856f074d008e0128003009a2acc2d48d4b09de336454086eb18760c24670863d006a1a6c1cd80d50286164c094887905f21a8c24a85f318a2171c1be80071d621864713886113763be416781ab0546051472f869706820fb40118cc51472129c26d831b0c2e05dc03086f50af209bc1468033021a082410381d1039e072c47d89f7025a0e34280811508ea226404080830b4616740a083a107de15fc26b80af0335008e6f481fb061213bc66c8ce10c7a18b422982c3013618fc1d484591a4a3b3c0f08ddf07d638bc72386b50d6e170c74f844501ca19bc2de82651baa008a031c5c90e3500d60128a81009a000c559837d000e3ac430c8e271bd207ec2d48d4b0dd630ec18484ef19b2338431e862d08a60b0c04d863f1a4a050c43c82f91d9e) (ReplayFast.packedGroup 5 0x10d42778cd90ade00944dd869b06e600ec61d83690c62085431f802b0586168c38d89a708be246c72f859d095606ac0ef8ecf10c23a8412089a300221a6c0018005155e00045528879004a1c6c4d1800b0482389c55985a90e5e352c662854d030a10d42778cd9007630ec1b48631042a18fc01582c31cbe12ac7678ea111ee22846ea8009001e00045528ab30006001455788790d36009438d89a713760dcc22f81ab0a5a00740c6826b129e12240038012801f3ac400788150fee1c8c01b401184de0dd41aa80610c1e290417d85f3040a03dc23d8dd500120a6400781511d62139425280bb01ea0fc411b8231011e0262007c40b088e11640d4846500520794013824b1d8e18242e186131c5e05a4008400d80020014557800d1565002e005869b156200045528005155e003c02282050a5a06ac2898a810ac6063430e84a5044e122c0d7400f80022a940028ab115662abc001800b0d3614b40d5851315020de428088850c3a1c6c4d3826a80172acc5588001154a06ac0028aaf0a2614b400e8aa30a0206342c380070822165c0058234800321e400085510006009455986230b520142000c44315660dcc000400b95460a8c11484810b420164165400195460a8c559837d000a2abc2b780010032007c09e803700ee08a43734001801637547138de903f62acc0028aaf0b52188c0018025008230ec21c8453058631445518145002a21e417c8d4b0b460a8c0008eb11376397c75082d9006e01ac1138d11001e162c68c863f002e3364767800902b20e6c22c8219020206a42328ddd00520fac0f28e2f089a009a007c72b086a077410a400b90f200145578ab30ade2a8c151837d000626ec00788610ff610940ca851105ae0cb41cc8075027e015400584f90372008406f400b808e0b5c288802d030e069400588fb114a229c00d402d84ca14041a388fb06a9006e03c82170769005e2e480490191000630e8ab30b0e2a8c1be8005155e010c00780250ade1294113822900022abc0dc84f909da005a000c6230b16063415180031376218443c82f900161bfc338801b021a01840968001051a09b4253810f13fa136a00dc18d054614b455785730dfe14ac186810d047a0f0404182d104ea01ca00bc2d1078a11fa007caa315660014557856f00062ac4296801b0eba1d7c0b285b1054606342c381990ae61bfc18689bb0aae023c00b837b04ba120400786c709060e8a00bcab30ade129400b806680372acc1b98ab3000a2abc5588aa3094a089c3fd83150a5a06cc2c3818d097e0a8c0cc84c5077e098c2d1801a802b047c0f38014805737a40fd845280533be41ae40279df2)) (q (ReplayFast.packedGroup 2 0x448682b90b4d00060008aa5000a2abc001800700161a6c0d585130a6a2a041508ab30b4e0dcc004871b0032269c135400980022a940d58007000a2abc0ef856f06e6002434981128017110c0034009955e0b5401140079c4e00145578001154a21e40058003001a2acc2d486230e5e352c662854d030a) (q (ReplayFast.packedGroup 1 0x1c55540039566169c0028003154226ec2ae4001954e000455940078b522aca001cab3154e2aa40018aab0b5100162d986b88003177455980031376) (ReplayFast.packedGroup 0 0x1552000455080030d1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a00000404000000000000800080400a000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a00000404000000000000800080400a000000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a00000404000000000000800080400a000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 85, 87, 98, 107, 123, 174, 182, 205, 207, 219, 234, 242] 0x404000800a00000404000000000000800080400a000000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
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
    exact (j5.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j10.mp hpred)

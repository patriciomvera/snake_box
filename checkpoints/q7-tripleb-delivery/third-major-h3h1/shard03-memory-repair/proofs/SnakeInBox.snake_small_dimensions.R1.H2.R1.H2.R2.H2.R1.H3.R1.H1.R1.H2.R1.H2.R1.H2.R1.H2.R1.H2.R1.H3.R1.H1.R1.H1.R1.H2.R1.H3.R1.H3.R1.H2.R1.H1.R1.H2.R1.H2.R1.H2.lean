import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a631c61883)) (.fork (leaf 0x1b21842c857) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16625c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x105603262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x420740c815)) (.fork (leaf 0x1d22e454889) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c64851)) (.fork (leaf 0xd619c31823) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x112a23)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f636c6985b)) (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xde1ac33863)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x10ca17) (leaf 0x85)) (.fork (leaf 0x1141a1) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11e88c)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023c4768b1)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x1da2b45582d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1b635469893)) (.fork (leaf 0xf21a433849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x108139) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x17a2ec5a8b3)) (leaf 0x1722d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b452825) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11318f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x120890)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x1b21642a849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b45588d) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1101d1)) (.fork (leaf 0x1ce1a433863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb5563234)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0xc217c2b81f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434839) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2d44e895)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11f88e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce33c63847)) (.fork (leaf 0xba16c2a81d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63746d85b)) (.fork (leaf 0x10c175) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c69893)) (.fork (leaf 0xf61ac3184b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1962ac45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1021842f821) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4b81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee35c69897)) (.fork (leaf 0xf61d439833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae12423843) (leaf 0x15222414809)) (.fork (leaf 0x1622a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcd593242)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca324628c3)) (.fork (leaf 0x1b21642b819) (leaf 0x123816))) (.fork (.fork (leaf 0x820c417811) (leaf 0x10e1ed)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x106e06262))) (.fork (.fork (leaf 0x109147) (leaf 0xbe15c0f817)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234467851)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb355f2bc)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1a233c658c7)) (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f44087d)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba35462855)) (.fork (leaf 0xda1ac2682d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x4f01e)) (.fork (leaf 0x1662ac51883) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ee3a473867)) (.fork (leaf 0x11318d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae2644b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x20230440841)) (.fork (leaf 0x1da2f45682d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61b43584b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15623445883) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbc5712e0)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de37c6784f)) (.fork (leaf 0x10815f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x10f1dd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1de39c678c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14620c11803)) (.fork (leaf 0x10d1a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcb58f240)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1131c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x124818))) (.fork (.fork (leaf 0x104131) (leaf 0x2023c4778d1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c1081f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10213d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce39471863)) (.fork (leaf 0x18628c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11b806)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17a2d4568a5)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee39c63867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc758730c)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b232462889)) (.fork (leaf 0xc21742a84d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13225c4a889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb215c2a853)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10d1d3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x340380600a113826048020) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021842c821) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x104a07) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439833) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a452889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xcf597242)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c634c61883)) (.fork (leaf 0x1b21642b849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da3945686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61ec39863) (leaf 0x105e04406))) (.fork (.fork (leaf 0x101147) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234467851)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e27c4781f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742681d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22644a889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c440871)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1b43584d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x87)) (.fork (leaf 0x15629451883) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x10e18d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c4688b1)) (.fork (leaf 0x10f195) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15a2944682d) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1b435863) (leaf 0x12c828))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1822844f821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1922a444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba56d236)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf61cc3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c437851) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xca58d240)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x10e1c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646a859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x1622b45582d) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x14227c4e891) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ce394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb6565234)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe17c2d857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3545a895)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc611421803) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc6d8623e)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232463889)) (.fork (leaf 0xba16c2681d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f63dc79873)) (.fork (leaf 0x110197) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844e821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021842e851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4781f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1c237c6789f)) (.fork (leaf 0x102a03) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xce595242)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca31461845)) (.fork (leaf 0x1b21842c855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1131ed)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23646b899)) (.fork (leaf 0xe618c29833) (leaf 0x132834))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee15c1b817)) (.fork (leaf 0x10f1ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x2023846e8a1)) (.fork (leaf 0x2022043e861) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4561234)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c6388f)) (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43a859) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17a2b44e88d)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x5702e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1de39c71867)) (.fork (leaf 0x11718d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xc21742d84d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x108133) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63746d8cb)) (.fork (leaf 0x103175) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3184b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x15623c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbd5732e4)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1181dd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be36c678cb)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1d439863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10c145) (leaf 0x12222408809)) (.fork (leaf 0x1171a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x121812)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1181c5)) (.fork (leaf 0x1b617c2d853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b45588d) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14227c4c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb8569236)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x102139) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3945a8a5)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3582f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ce31c53867)) (.fork (leaf 0x11018f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc8589310)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b234464889)) (.fork (leaf 0xfa1742a84d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc33857) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822c456891) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x20238460881)) (.fork (leaf 0x10e1a1) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe61ac33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c54869)) (.fork (leaf 0x16625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x122894)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a632c61883)) (.fork (leaf 0xf21642b849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625c49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xba1540e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c234467891)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1181f7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf61cc35863)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x7)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3a473867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1b61ec2d853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4748d1)) (.fork (leaf 0x10e195) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c45682d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0x1d21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb9d6c236)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1be33c6388f)) (.fork (leaf 0x1be17c2b81f) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b235c63857)) (.fork (leaf 0x108a0f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d452825) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11518f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc9d8c240)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1b21e42c855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2744c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1151d1)) (.fork (leaf 0xd219c23827) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4e899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5d64234)) (leaf 0x17e2f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de3446784f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc658523e)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19231c62889)) (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10d197) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7e881)) (.fork (leaf 0x14227448821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1021842e859) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x19222424809)) (.fork (leaf 0x1722a453889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d239c728a9)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcdd94242)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354628c3)) (.fork (leaf 0xc21642a849) (leaf 0x123896))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x10f1ed)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39833) (leaf 0x107607262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d1ab) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1c61cc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023846e8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11a804)) (leaf 0x3703e0600b916c2a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c6588f)) (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc4087f)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x5602c)) (.fork (leaf 0x1c62cc51883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c638a7)) (.fork (leaf 0x11518d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4581300)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba15426845)) (.fork (leaf 0x1da2b44682d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61bc35863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c22844e899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d2394628a5)) (.fork (leaf 0x19623445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbcd722e2)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x10aa13) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1141dd)) (.fork (leaf 0x1f61ec3983b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x18620c21803)) (.fork (leaf 0x1101a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1151c5)) (.fork (leaf 0x1b61742d81b) (leaf 0x124898))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4778b1)) (.fork (leaf 0x16a2744a815) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23646a859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd216424809) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac5282d) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x10313d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb7d68236)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6588f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2544681d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1da394568a5)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee39c53867)) (.fork (leaf 0x10d18f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d232462889)) (.fork (leaf 0xc21742681d) (leaf 0x12689c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213425845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b454831) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b2354698c5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c460881)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744888d) (leaf 0x13c848))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021f43a86d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x12e25449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1b21e42c857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x13a2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf61cc29833) (leaf 0x106605262))) (.fork (.fork (leaf 0x107147) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762b45588b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e234467891)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1ba1742681d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e634c59873)) (.fork (leaf 0x1722844c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee19c2b837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e440879)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba35462895)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1b616c2581b) (leaf 0x12589a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2644b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1ea1d439855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1da2b45282d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xf61bc3686b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844f821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbbd702de)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6788f)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x10e1dd)) (.fork (leaf 0xf61cc3583b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021c436831) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12620c09803)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x10f1c5)) (.fork (leaf 0x1b61742d853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12b826))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ce394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6d66234)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x19e32c6388f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1be35c4f897)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc758723e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1a232462889)) (.fork (leaf 0x1ba1742d81d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x114197) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf21dc2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10317b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f63cc6d8d3)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61d439863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xced96242)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21642a849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1161ed)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61cc31853) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1161ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10e1d1)) (.fork (leaf 0x101163) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x202384688a1)) (.fork (leaf 0x12622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb4d62234)) (leaf 0x1161b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3446788f)) (.fork (leaf 0xc217c2b84f) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a839) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be33c4f88f)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1da1b42682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5a034)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f80e)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xba16c2a84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1f63d479873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x108175) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844e891) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1da394628a5)) (.fork (leaf 0x19623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4b88f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ba36c6a8d3)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121892)) (leaf 0x1121bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19e324638c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde19c17827)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639471863)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1de33c6584f)) (.fork (leaf 0xbe15c2781f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746a89d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17a2ec568ab)) (leaf 0x10f1b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c69857)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11218f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x120810)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d234464889)) (.fork (leaf 0xba1542681d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1cc33837) (leaf 0x110619430))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x20238440861)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e82c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x5)) (.fork (leaf 0x1101a1) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e2344678c9)) (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1111f7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021f43685d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22c454889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239454869)) (.fork (leaf 0x1a625449883) (leaf 0x140850))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd0d9a244)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x94469c427b84f62b4a184c2d5043109de13b8ad2860f05dc0cc43039166066213fcad3056209fa17ec27f15a50be604a861d15a90bde56681a909aa078a167c32d059d0bce0d687530da61b32177c75305db298c52542eb87f20fd40cd42e383de2b3216eca5914e20b5a16dc7d50fba2b8a16cc87316d221da16bca5116ee293216ac9a113460662169c667158d0b463358ac6859f0c9c0cb409181221dba166c48b14da0b12165c15302aa066a164cad10a820b1e059823e858b203c4f889b485870e6c1cc819685832b54469817d11ad0af6293876e85770e441c78196855f3cb479e41e583ca366a156c1e51b310a960f28d96854707946ca429f83ca364a0dec1bd19610a760de8cae853706f46564299837a32aa14bc1bd195107160e28ca2852b07146504293838a327a148c1c519390a3e0e28c9a839b07346424269839a320a131c1cd190109860e68c7e84bf073463e424f801631d20ecc1d9184508ee0ec8c208473076460f423783b230720e4c1c9180507460e88bf2846b07445f841d383a62f920e1c1d317c506fe5ea81bf03862f1a119c1bf178508c65608620845f2b142ec422d95860c0a115c94716da252a10cca77105e277a10bc0b5042b117c0a24213915625dc4a2421195361eea105cac7008204920fbc397032d07b600387d50efe1fea0f4cdad106236ba0f2cd8f000236420f1c1eb159900a60a280290295077e047808883bb0d2401e835083b70e141fa82f107dd07565fd8bfd039f186c56740b7816e2b420e6cc79035a31ea0e2cc97193206ae56681ab15a107066438b1b191106f665281b1194d06ee6328c6318722c5c61d400b984e002c0eb81d918be06ec6098c231866002c0ec81c918be06ec6308c47189230e461d8c2f1842076c60841bb98a230245858c0a801707740ef81d9184a075c60b81d5180e07445fc81cf037a07040e281cd0376002c79d8f391711002e0058b96837706ec5d241cd839a2eba0e2c1c5177907060e08bcc837b06f45ee41cf839e2faa0efcc27186d07760ec81d70392312c6268c391876309c6198c23182a076e6018bfb160a2ff20dfc1bf176206845d941bf837e2ed20eccc19035e306a0ebc1c903aa30120e4c1d703b207240e181bf17ae2f645e88bc5178e2f045da80ef176507660e98be683af07445fa41d583aa074c0e78be883ab07445fb41d397be000c5f041d197da06945f741cf837a07245ed41bd838206f45e541c1838a07045dd41c5839a07145d641cd839a073c79c8f37170d073e0058b94839b06ec5d141c9837a070c5e441bd838206f45dc41c1838a07045d541c5838a072479b8f35170907260058b92838b06ec5d041c3837a06fc5db41bd838206f45d441c18382070c79a8f331705070e0058b90838306ec5cf41bf837a2e9c0df81c11e623cbc5bf41c180162e320dfc1bb173506f60de81bf1e663cc45c041bf80162e3a0decb9d03772b0c5cc400b957e2e2a004c0091696002a0dcc0091692002a0dbc009168e002a0dac009168a002a0d9c009167e002a003c0091652002a002c00515e6001a0d8c00515e2001a0d7c00515de001a001c00515da001a000c00115d6000a0d6c00115d2000a0d2c00115ce000a0d0c00115ca000a0cecac515822b7a0cdcac3157e2b720cccac1158a2b6a0cbcabf15862b620cac00b157200220c9c00b156e00220c8c00b156a00220c7c00b156600220c6caad0015062e555800a83132a1c0054187950a002a0c2c98b0015060641f800682ff20ec003417d9072001a0bdc837000d05e641a800682ef200c00141758ffa000a0b9c7f7001505c63fa800a82df1c04003416d8dfe001a0b5c6fd000d05a637d800682cf1be400341658de6001a0a1c6ef000d0506365800282731b1c00141378d8a000a09ac64b000d04c63248006824f191c00341218c8a001a08fc643000d047631d8006823718e400341198bfe000a08bc5fd0005044e2fd8002822317dc003410b8bea001a084c5f3000d041e2f88006820b17bc00341038bda001a080c5eb000d03fe2f4800681fb179c00340f98bca001a07bc5b1000503d62d7800281e716b400140f18b52000a077c5a70005037600385a50009036600385a30009032e00385a100090326003859f0009031e003859d00090316003859b0009030e0018599000103060018597000102fe0018593000102f60018591000102ee001858f000102e62c48008814f161c00440a58afa0022050c54f0011027e2a68008813b0c64002409b862a001204cc3130009025e187800481170b74000408785b60002042c2d90001020e16a800081030b4c000407f859a002203ec2c5001101ee0de800480f306e40024077836a001203ac1b3000901ce0c0800080e305fc000406f82ee0002036c0cb000901ae064800480d3031c002406781860012032c0bd0009018e05d800480c302e4002405f810a0002026c0830001012e03f8000808f01e4002404580ee0012021c075000900f60398004807301c4002403180de0012015c06b000900a60348004804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x10b473a42a386b23a0214dc29b054607a46dc42a3886e371a14dc4331ba90a6614c829b03d236da14dc4371b890a662198dd285270a4c14c81e91b690a6621b8dc2852710cc6e8429185220a4c0f48db2852710dc6e042918866373a0f2c1e5052211946bf429188763632130c2ad04c211946be42618876362a11bc2a5046e11946bd42378876362211ac2a3046a11946bc42358876361a119c2330536074c6478292846732cc65c41d583aa0a641488261191907566598cb6838708dc20b81d5046a070c119844289c71b8c56740418b7a010456344e19db6285476e44df933a1b5c3a9848a867f399c732833f1cca1104733433f92b62b5201bc033006e0cfa0c1c1ad0346060a26ec001108620ac40344d7834a033c057808887cb06941f24369835a0da21d9c1a5016602221d8c9ed13de0ecc1d8433d80120cf2197c329065e084a269c24f0fd5133e530899b1495131e021802b029d130e1f88b0907d512f6563866516a60b42258cacf0eee2d543ba435d86ba0532066c1af019912be3b98ace89531ddc56743c5878a2b52253c001100d128e0db8a8c837306e42c0412982522b1a250c663158d127e3328ac6893b1ed456944998f622b4a16fc00105bd125605b8ac50c5d124e46b8ad48923000c2fc41b383662642247c1ad03050f0e1e18ad4878f0f1c56a43c987922b521e6c3cd15a90f2e1e58ad4891b0694044412382462b1a092c125158d04ae0958ac6805b068401641f183e22b32245c1ad0d99090e1218ad0848b0914568424184822b42123c24715a112160dc8aa889071dbc567427d84fa2b4a131c1a50c0908e6004858a83a7098c11c8c6d18ca318c241823918da06ec6318c6518de1a6c6288c55187e309c0e94483958e056a11cc2390906121411c8c2703a631046148237082e075411a81c3088608cc5df8af91781121611c8c3b187e309c0e94483987230fc61381d288f70aac140447987da0bac1fb83f304120834570433592b208aa198c331066a065a23bc0e701c6065a23acacd0346078a239cacd033e07e40fa4471856e01540a2446f8012158c2c5444388862f4a211c4231e0111b62118efe847308e462d41d583aa2ffa20bc417181911ae56880b5056e08fa1b9cdff06e63802234c24f08c61a1c0a34099869202641a54467800a066a232cd75049e35ca22dcd471a4634aa22ccac7024a2c3c091434d86a22bdc1a6444f8902113626a8446889725bc4a241f383e62b32224ca5d14b22b8a223c4bb166212ca096cac7025a2bdc09444458a8e08fa15fc4db097d093e15f8acc844f08a4113819683af06842d941cd959e1ddc5ae877283932b3c53081c58dae1dba0a4c1491612053a0e0c3f707e62b820dec94916de2512005c1c1088a06f40e281d1192a07340058c27039230bc12781bb1885002e12781bb03ae311c62e800b18ed11166598cbc838333446678445197e0702222c1d119220a5414e8269996632ea0e8c269088a08e462e81d103ae3122222cc73047231646288c7118ca2c64631423983a2311461381d3837e30aa0e8c1bf039230c20dfc239088a111c0e881d3088606fa223c1d51801111620b8c0e88872f3c02e8bd0887736040038d82886f36ec0028dbc886737244238dca885b39cc2318e70884f3b445028ed288473bf41eb8efa84773c740dc8f1e83b33c940048f2683af072461a81d9082e075c60941c98476108c0ea81c88847105c60841d597f62b3c5fe81d505f22b1a11fc23f15a1108618181991086251220fcacf14c2106636f876e882f302405b8c0a882b318c63286b30d5a06720f7cdf91c1638346ff8e011be62cdc6f541eb95aa0e1417283cc80eb2b340f5807503dd104e0ce81af033510462dd8736881f21bc43c85d3081a067443f8ae2881b21f41fe440b8eea2b3a201c6df0ee90ff6441819c82f706040bd89b487cb229c307860487c726dc5b389b887bb1db4567425387020ddc0cd424d95a2091c11f80ad0336094c1268ae083ef0e4c0fb424984922b421ecc3e7012e0fb21ebca6f159d0f5634a819c87a7297c4c98a52878313042628ae0877f19a4563412f8596066c01d812e834f069c11f405d80ba2b321dec0d701b6065a1ddc489090e065a1dccad511ae2d9c46c43b591a62b521d9c6af0d622b8a1d8c9f313de27b44f8819d0d521aac57143ad9d6a27d475b43ab922e24740ce43a784aa09021d2ca9b116a25121d1c99f09650e8669b82591a710e7e39f874515c50e7603a819a860722d4181439995a61c143ab87b0872f0d044f4438f9e06152c782438d8f961ec21becb1d03e10de66768d0286eb11f426a84b284f309e45694371959a07d458f82e286df278c5b489e686db0ac40a7436b8e0a0da636a86cc836b3b940da8ee686cf2c8c13c43658556053a1b1cad305520c4a1b0ce4307f639121afc2b7029d0d76583814886b7387471743599cfa06cc73f43459e0e0d121abcb77061d0d565698a9b0f690c6618c8f10868b0c64787434393de27b4571434194ea29c4571433f958e1f2c332433d952e29d43f38ab0867727845be89e4863b2a6c4a5417d824205f218dcacd09b60b8a18ccf0b036e3c3218bc7590eae0662188c8b106210c563318ac686272b4c10f8276862322bc0cc41f583ea2b32187c97d12910c36098819c82fb05f40ce430b9a6e) (ReplayFast.packedGroup 6 0xa9619f82a4855b0cfc73182ac8c6708ec747463184763a42317c45b1a1a345a316c7870f060672315c19d0b0220944f24629942a12ca313c8a5114e0662311c73716b61cc21bbcdff06ee38021dac95907690be617c8ace8c43319434d8c628c3f264c2c089b88a1b152428681988c3b2b4c154827c8c3716e43ed872e8c2b01040e18cd50575182e4ac89468c131324303c4b5168212da17ecad3050e0bf2302c4c90971180e3a78ad104420aa417e45fd863211b41a285fc8c030dbc41783431426277a2fdc7c3159d143652f880b1365002e0e1850d0c02334c2ff85fb00151806119800a8bff080465f423b9d12266474541c3990e138c64440418386010411d45fd9e3607622fdc1d303a1175e56980d30562175a146c28d0bce120a2fcca451476277a2fbcc6502b6318a2fac4310855073e0e78619079517ce5a8849e8be31a5c34c8ae2876b18641da44af8fae0b420b3c48302ce12ba2d5cacf0fb616aa220c44112c62b5201ac035005917be56982a904ed17b6673820f19d1075666a8290837f38dc72441bb837e06ec0ea45eb8126154a2f4c00305d5179e36f8ace8bcb377c6f945e399ce1cec6744129825200c4092420199ce080467444099c86102472245e19d323aa22efc0b502891776158827a8757390c1d58e448bb3086c10e81968baf2b4c143827a8b9f05940b7833a8b9b0a2c1428ae08b971b3c24545c9891606620b4c1690815171e15881448b8b38ac2e1ce3b1c99170619985a68b7f36741748d9e8b7b2b4c158827686270aac18941058e5e041439a45b39d5a3af22d8c501085a0c642368269068a0a72159c2b315c116be68b8d2a8b5b135425945ab8db2120a131c60d04c516a656386190fb612822d3c4db0965169623585a30356277a2d1cad10a8e06a4235411f8906047c20545a191122214571459f958e1a4c30982d28b3b1b7c50289b88b371f0c2c587ba8b33285425b42e990220ba456a459792aa25741a143fd87fa1e0c3c3859687fb1dfc3c387890f060ff45714597910e06722caca1509b621ba2c9c80d09b904264dc8581020604243964591899200fc1a4424384862c741224187830e2b8a2c7c809103e129a2c6c45701aa10aa2c5c7070e0a06622c4c1dd1409153e23b854e86d31c141b44231958e256430a86930f960b4a0bfc9b902fe26ca04acad5012a08c22c3c995132e066209acad50c2e12bc09a84928aef26542bb458581be15322c1c039008604aa104c5410a962922101c20304120baa2c0c9f113e606722bfc99908fa15f65308a4a8af313dc2bc4095812a15ee0e78ac6893b093c154849c848f2b441238b0d04910df6566837d05c515e61eb8a4a8aef202c26e457585ca0b7a2b9c499043e2b422adc2250446065a2aac1f903fa0baa247c1a3091d154e0fc81fd03351546074854f88ae10aa2a6c2a9050e0a0219cc03300590cde19b8339032d15264cd899d033113f64ad844115a913b67268e4f06c238dc7108e2689d73a5c75342a39d1a39a415144e99c8e395a273ce251c6913967018e168877376c6f74433887610ca232cd3d1aa5110e6898d2685770aec681425f84be337a21bccc519bd0a7e12f8cd88523331466c423583d2119470241e983d210dc6f841e983d208d4148829f1b4907a60f48ddc846b110c11a84fd1ad5110e1c084ed1aa90e061c084eb1a7d0e061c084e91a510e061c084e71a290e0615d84e51a090aee14b844319dd0a5e12f829719b5077e0d280130576077a12fc28f04be331a044c1a501ae023c10e808886ef0e04440888b06ee104a1b5c1ad133a1d5c1b545439312206a283c9890bc5109e50b85e088472a8c3c642af9542188a12ec57504b906fe0df850683ab06fc62a81d5084e31aa147c1bf051e0abc62b41b5836a108a280c501084514f67588ec28a773acc76045399d623b02299ce931d4514c67498ea08a5f3984156452d9c82394a295ce3f1ca514a67208e508a4f38fc728451f9c3a38c228ecdfb1c1d146e6fe8e0e8a3337f470845178536379a0f2cd5f03c914566b081e48a2734d46a5450f9a16347a005c00b19f514360058cf88a0f315414741bf8a0e06fc6164507985231020eccf1503b10a7678981d8852b3c5478c42699e263c620e8c1d119c508ce0e88ce0801707440058ce483a708cc66441d18a0e09a414e829503a60744649450784663332281c2331995076678b81d886333c2418c44239dee108a236cef308d906d676781b48a033b340da44179d96105a216cec9082d0ab673782ac854b39b415243599cd60d642168e7686b30d6474144659bda10de0f48dd8853736ac14d42999b520a62149cda7052510ce6d1829083d30a7c21984371b4207a46d84437886e36fa219c4331b9907966b881e484c335bc13042379ada08da21dcd6904690a7e27e829f0876359c2328d76887710ec6c244fd9aa213b669d84eb9a4a13a668884e79a021396675844399ae0a5e12f8cc2851f31a40ea425f884e110c14b828f1916319c12f4443996632d2213cc53055f30a461e41c39782070a11dcbbf0385076615781d904763c8a0ecc1d91e550abe157842704763c82213c1d91e5106d60da8ee3084e3b620dac1b51dd9105e20b8ee1084e3b5a20bc1b51dd50ab6156842d1cf50ab61ac8e86854b0a942168e78854b0d6474242a38546))) (q (q (ReplayFast.packedGroup 6 0x88467f4765899212d2317cd231a5e18ba3b1c5051d591d86421884503311a1621f868488cb1194219408981660e24044475f95a60aac0a682768ebb065c1de82c3076508ee273823a8eb727c432743f187de2c341f8468f95a615b434747519a6e095469c474d85560a1c069856705011d261108b6515a615c4385474795a615b43854297984e31442fb82968d17132c25b44a783321a2c25347018a8211aa347cad301d217ba147cc27051e1a3a370cd191a561c02110c2210dc22b4a37bc0b50ded1d163678df68c431d2c3a68198851f0a3c0dd862118a11d0626484b684a737fc1298e008e7b02d41f44739846e35046ab44e19bfe1384700473389fa106c115472f870a065a394c07b03351bb6038823e87d30f9c59c83e8876b0ed456a42378dda08da219c6ed0865098637682608a2b1bb428a41e58dda07920f4c6ed03d108d637682348e4f2b540cd82eb05ce0f2a0d3c1a704362b421f5c0ad07d50bc6316824685bf0bc416f472587da0fac231883110f11ae656786190d711c8e56982a904ed1c860738055005917ae1e683c905ce17aa38ec5230a4a1b5238cc52503711c5e56985670e150e2e1c588a315a9017e026805f047d1c56217838308550bb644f82ec8e27298456747118c5a2b3a387c4cb07c51c3626484b48e172b4c30e8b110bdd1c26673874319d11c0e6ff888b1c011c066a186ff9a1a110a37ec4cb136105b6082816d0e691bee4ef8b7913c11be656786110eaa120a03bcad10556091403b823e8def0aac11f436595a202a4155836500d2091237ac1ab0b911bce3a9875503311bc656682a905ed1bbe05a845707cd1bb66b286bf1ac507460e88cd519b91bae70a8e130716228c56a46e9959e298424145c98a921722373cb79136513be1eb84ef14a11b8e563843f007e1162006c18300191b863a88ace8dab07fc0fd8ae08d732b3c53187db0ea61ae21b3cad301be0a1c569836704f50c4e1898ad28c630c0c4a245bf8b7616fa2e0c38b113e2b522dfc0ff0c4508362dd849e840b081410682ea84f32b4c13c8b1304f914ce2b685c08a27144c6918d2e8a6329844d9418b959e298408f41878316061a156c2ad0a650a4e1568530846f08dc1494233846633d20e8c1d119ed14ce3188532853718c474f4299853216fc14d8de88da30a646f246cf8532378a152ce5f05491aa607586a88d7f1f7c56746a7818e1a9a095cac702aa060c0954135826a2b3a35bc89f0d7d18d624386b68b27132431a4339932a164a0efc32d0671003600681de85ff0c9c23f82fe89c32204129888b09c11b363a586d30e0a122a2bbc89d0aed1b2e11087a904ed1b261748ac1102510de0e184368d8f29dc52946c594c6293a240c47f0902065a361c74f14951afe54d86508d7b0eec16f46b98da6120a35bc9990d5d1ad656786190d631f6c20f46af94ee0b5a356ce5d0549016602c802c8d572b1c019812a8d5303b40cb46a78b021b744da46a58dae122a124cad10552068c12446a393e2209c4f1414d81c203940cb414b82962bf40a642a3854614c2350c37b06fe2b8234fc959129518ce72483598c6639641ac469d99ce0e7c674424384862b4234ccac705a62d341df416d82da067234bcc6518c6057a349ca6909090dfe6ff837f1c010dee700837b1bfd13a66ff8b371c0108ee274823a8ccb1994566456b8ad62a7c569469192fa25644a8415b82b61ab456345178a2e309c0dd8c510c42034c61c828e8a2f2b1c61d8c270a2d027604e819a8d1f2b1c61d8516876b298c1da468d876a2b52185c3a106162b82345c8a9115a0662344ca610c3d1a1e006832d006619ea342c03306911a062c089e68cff29dc1e9467b832e0ef401646778b72075a33ac4fd068d069e5688547034d19b6070866a8c8b34dc3168d38824719144a2403d807a0114091466b816212320c1c0cf01a2065a037c4fb0a16060c0378acd08d519a627e894a8a0b18c474e41838a161414566818315a1199e05a865a8ccb136c0f1466396560f22330c145161e051a32fc8310985196e1f68b2d07d5195e56a83cd16060f1a1c6cad30b160e32329c0bf0176194c5694655816a0fb22bdca5f1326193a17cc2f90af5194e3e1858b093119463a78a6314a9193e4da8b5b1375193600184050335192e04d809d0699192641684a6854f2b3402782a703e9191e5308a548427084c4bb8645908a10820f8cacd03e22bf40f94643958e00ec21f812a8c7b18f45674641932629dc52a463f816a051a31ec74f083d18ee6f58e091bae10ea110c22115a117d61c180df08a617d231cc45f016a0f9a1eac69307a9055e0ab815915c10bfe1c282ff0ae918d636f8a050e5d16c65028323096d14be2b885671495145e14785f6868f0d1c598834e87872b541e18b390789140e4be894489c306c40ce433f89c216c2151c33f0a5d08ee11d833f05450d6619f83588387070c28144338b7e10ca149c5bf05250a662df829884bf16fc28b4233838608ca0e9c1c303a5010602081c304bd07460e181d083d3070c2df804103d108d602081c30b7e08d470b429f8082070c14f43818082070c1c08d528577070c02082ba852f070c0208296851f070c020828e8377070c02081ba8a1f002c287450189c214020dac4e10369105e2708416885b13842164533847614ca298c23b0a61) (ReplayFast.packedGroup 6 0x2b5444f83b490471d3c3e1841e801b02c4006482194c21906455864088932b3426d844882d3047c0b4819c903f2b3426d805b08e9198e2b3870c80d701ac03183ec878f2b5433183c690332b540368663103107560e18acd19aa33740ea481d803a006405582eb07d9206e563861912b20b4a40cc06d00ce0f1a2c2c3f90156054c066442d885a161240bca9b113e292a3fac9c91d491bf626884b68703348c1c04145815e05122c2c1b50b0a0d1454f82688bdb339c6748acd0bda1bf23a1cad1033e11aa2a7c3830a9d128e110872315a111260fe805306f9111622484a282db0c8c0b64209862e08220d4cad10352111230bc743092114363e58498859b067c3fa416d959e2a6c0b6889f0ffd05b656787c314da1b7c37c84db02da1c1c38288170a1905b656787c30c7a186456386170dbe2a6c26d87ef0ace16c42d38999090e122428882cd07c60ef40b6854d15a1205e26585b1168612e23adc2f107b91a66407875a87ab0f5434c4815862e292a409c35b0a4d1a4e50186928c1f183c34c4811833e066a406c61108310ace2f1870903390a8615082b288eb0adc23a48078e7e07c239ac5b90b9117362e6828089632b3c36c873502d612c2402c6190831186e30d819890071d3c54d82ec900315b425b445d8a8a11723ffc74f046b298c3f64163846a058a37ec207033519fe44c867e8dcf1b9c37e47fd92fa1d840de47fb856e0bda251c4a315c5092e0cf824a8a7f2b4415b853e83ab07543fcc5ff0f5512f602d82b709791fde762842c8feb081c0fa47f38b02167229fcad10a7e06a411f479f8f86188424c42bf89920afa0eac43703aa1dda324c2d50c91172e37285ca897b117c3cf4231958e1f2c11884bd0b0110ae229842a8fdf1d3c3e184988fdb293c5be8a4a88ef09d424c447188ee11c23f5c7c509311fa66a082608eeb1b3c3ba416382c6066a362ca9b0d890a5e5638c3b052d1f86705851e8d9703a415886ca8757121c11340c5818a0eaa14ac2cf0e1906e60dc81c083b30a540ec47df8a820b0c29047dd92b21e423ebc39508ae1e82152ce4905491f5623187a08fa71b446fb47d19c960a923e7c3bb0a41135e11284d68f9b12241dd87c9858619aa3dbc2a30f6d1e862a086548bfb2b442e2c54104461e8214eca770bf909a6134829c81a309841ad86cf0a4e37dc1518e0b0b8a03420e2cacf0e961f140e247c783760a423bacdf70e07382c3bd4687807e10d409245eb8f521dfc381843b0c8a119228ac38703820fb200ace3d1c99004e56a843f0bd5003600980150019003e008800f0d0d0a6628a829883cb079414c425f8a2a097a18cc1e504bd0a5618c829484d30c64134451f8eea147a3dac7751c591dee3ba8e2a846708cc3bd41d183a21dea130cd5d04c11dde67987768a97152c5684135858204d223dc0d308f51d762ec875c8e4b196c3924573844215ca25ec4bd158d1c063808ad08e9b087c3a646a781961a9a2bcc9990af110ce3da843288f70a1c23d478d8d7e0a1c24c447195a2115c05a878d08e2156a3c6c45715a20adc05a878d0e011a4e4b0869287030e04219423582be08d23e0cd230dc11efe07981988f73149c71d82a31c9a1ede35680d19d4a3a541d680d08f6b34341c047b382e22b8a3d8c26f04e608fa2e2c7750b8a1ab20dfc1bf05491dfe704877e8f5f31940b18c6282f320940bc89e88f0b34dc1fe8d388cc309543c2463b93e220944f44145856e051230ac0b5056e1982064c0dd0192036431542579a6e34e4322825704aa119a14dc29b1d5908be02e822e89d337fc4428e00880f37fc70087030c29040e08184a088031dfc274863a8303390c7228401080e2b820bcc18102f11eb66ad82608f5733c43bb47a99c0e1dfa3d3ca630eaa292a3d2c2b7042d1e860d1846a8b670de468c422d87b20f9c418822c89cb0de4221435d8876138427243519c0e1dfc71342379aae08da19fc0b500ed077e05a847082af0d4457d834e81c7038c058814481a314e428285b3067d02e602a80d103bd029e05a80b90292029c0ab40b986ba02e4330479f816a198205cc0b902ad1e7621d84e48b57203c4de4419959e29b420c43ff9a6e1db469c4135959e1f6c2d58135033905760ae83ff01991bde37b8ad08f3737fc2d08e00897b16ec34a84bc8f330e5421a858c8f2f150412147938442087c24c479192fa2532081c10305a51e360f38144838b186453681c48f0f045c0cc47858eda066a202c4090336390c2028e448c9b390c72284090c9a0eaa0bcc1790dd51e061ea82d28ecf06bc0ce4049805e0122375c875169e21e2346c80b0d191856440819c88db0a8413d434588da0d121c7c767184e185219fc38f067d139637584e48a3f1bac28f435b8dd60d6a020cc2700810e066138767070106ee61381ba86f31d9c1bc450f8ece143a005c7670016342c6904319871e0c621a2c38f06891dfe3758e188ef71d9c68447778ece341a3bac6eb1c3517f641789e88093012401642358152051a0f4c7670dd6309c0f484e50ee208d22c2c38f036a17f21a6c5d90b090aee174834c853f1d9c613829f06f217fc15d46c394c21b0a3b9c05d03c5027603580450139117622e82388d8b227c362477189d237aa1c7c38f15a108164ed89d105ad05be1018205038105a60b781688edb095c568476799fa)) (q (ReplayFast.packedGroup 6 0xf86705877b0432389c3d48df31bbe1f0411b43ab900e1cb436f8ace873f131c56742659a461b8200ec01d06ed086674a8e3d0a5a0f9c3db411b95a620bc4bb8a77115621ec16c8a15088e2b34158805b03c60b8c0dc81ab0936034c351836f158e27cc4f783b10b2e25541cf87d909220b4408d819c83d71ac40ce4073959a02f454d8ad3153a01cc5988219097607ac19382b101a605345638071108a16e43b981d6843307ac05e807306462a6c5698a8f152a21144178977142a165426a887901de174414e81850b020d0c0698ac707622b3c5638613095d07ae05e8a9b153a0684039832708362b420dcc5bd044214443218ace80e702f454d8a9d108a20bc4bb841d017a2a6c54e8ad3151e2a5453b81a100ba03bc2e882b1065e034c563895504322b4c0698ac712aa03841588a77089e01cc26584c9094a0b8c0f181ab0c021f641d5407395a6038422783bb01a62b1c4ac84fd105e25dc53b88ab096e166426c84d1053a16041d88597000e0f8456a822104ca01cc526819707ae06e40f543e184f21afc08d82d084331c342d6862906b20a7410c89ef0b2e06ac3ec83e103e910760eb8595096e132c2dc85b7158e14242c084c7159d0f861cf873087571cfc398432f95362b4c1588a9d04ee09ec1108acf0d7e29842c982d7075612d205ec993108a107419780bd0176084c27e88ab0d0e15b41f081d70b722b1c3cc8649159d1a1e53b88ab15a604ac56745c780c6090a20ec0bd0176084c3838ad3159a15b43658821159d0f8605e80bb04260cbc2b6805d0baa2b341f0855086a728541a943e181d210741f085c68c9329dc3638b63149104863d485eb110237fa08dc121023623e21d1cad30bb21c2a0a3c1ab09660e8c24d82188023004404287de80d7150405a82b707b2051c035819a8ac3057c066433d94260cf222ac56108a90cf64c2833c88ab115411c45fb879a13f421789468be3115c38a42338466339c0e881d3197e2c84674405380a62b320b1c69b02c51616060864889f717ec27d45378ff62b32286c7ef15a511d623a8acc859b0b3456644d78a1a2b4a242c7eb15a50afe19182be88ef1a1c56343918722135a049c0930b0910a63f1869280372a7c23b4019803600642f6401d804200742f64425849e08fa131c8b504c5106e56985d90bdd082654d830304110df62a285370da903de5018a5b0909035607b80df158e0354421884501d508361be8ad48283264c363411780e61bb207bcad3022e2d7c07b80d510862b3c31086df14c2120a08bcad31286210c422879f159d044e50085f081d72b3c36f86f30fb61ba206acacf022e03ac5698943127e1f0c1cc87610226098c56380d4822f03ac567811715a61d2c3b040eb927e037c56380eb0d5206b43b08113022e098c567402b83e600ac39440eb81be2b1c07580ed05f21094497893f0852106c42380010282037c5638619159d050656a814105f2250c49f8083078a0f5c3c34141908a12d435e82e5078a0f5c0a08acf09962b1c30987db0b3a1b7c084820d0b0105060a085870226098c56747878002211436d8ace8ddf211c1ac44858fc6121236dc99907761bcc52546bd908e1d92170cad30b161e7a16fc2e105bd05060a0878687430e84350436795a615b41b3413982721efa358c6db0c3d1aae3a78a6114a10df617283c480a70df40f98053102100ae0f9802b03c519b60d581e2811f023c336417f8dbe29840bf464795a62a6c3a786530f3d11fe1e582f90d622b3a227c44f08fe065a321ca61149918f652f88168ad72b3c3a78acf0dbe1f0c0c5450995a60ac4284450b8d7a065a26bc08f09ad142656980d3094609ec35f85e703150cd654d833489f70be431e44f395aa10fc01d8726898f1b7c53089b889332a7c56943e786c239321e7c80d159d0e7656a838505ca0f2a008c01700220b0c2a083e686b3132c25a409788c6115c4a4402981d2115c1ca8ad105561bbc3eb80b50052025c03b819a86a701d417184c703350966110821f05ad0036566800c84a3118c4bb83ec80df1f54568400d8ace2b4c00682f910462b3a006c56b0aca159c0068ad5066a2b1c284850b04a209642b58565001a2b5419a8ac70172065c037425980022b4c567874f0f86194c1cc81990c221062128c0cf0cd500364c9800c8313392c1ac400d801a1b7c56741838ec2140a0acc19f03e601ec123400d89f6142c2b38ad3031228ac51e802f001a2b3404dcad1016a090a017c2f90bf6120a006c50b01362b1c0c4800d147a28ac21f850909e6159c569855f0ad62b3c3e1840b0eda01bc568825504b2094401786f906a60f3c0ac80010b1612620accac7087e060c0cb8159013a1aaa1a9cac705ca0b9c0c1819b0596190a0acc2cf158e10fc0c181970d5600cc0ac82cb07820b9c1a94189873a159c569856b159e04ae3a78646805f2b1c21f83c505ca00ba04dc56715a6026c3a78ace813715942b38ad30f960d542b58335073a1424279822b12ba255427e8acf083e298417c8a5508160f140c6818902e20ba45718a01136500be26b83c9078a065c04d819b005e04aa419c823159d20b617483c2873b159c56988b3116a162c2b587ef159d0c36081830c808f011c1ce482780ba21ba298c6df0a61137616a81990606137219ac89f0669206603388188c0b136c1918604876b) (ReplayFast.packedGroup 6 0x2b4206bcac712b2183a01ec33f15a100ee01e803b068d021e194858c81030cb4342407994c2264c2b740659a5e3512026c84706e9012e032806d07d900e6568802781b601e40748a9b010e211c4a484fd007220ac1d2858b004e035c4c98825159a09c413687cb064e06c413881ad0eae0da40cb87bb035601340258081084906c631880f10b72075c02e814d08ea068c25681f5091e138c0e387370e7615ac0ce40db958e034a040c491078501e6043808100f206b40a6407981ae2b5407480db05ce1f2c043808105d200e44158847074a162c4128acd04e209b41bc80f10b72075c02e814d08ea068c25681f5091e138c03c81c70e6e1cec107841281b72b1c069408781b600e44e5836b138a035c56a80e91536264c13a827101ca03840438039104a27cc07489cb06d62a6c415858b08421d84078856b0339021e05d8759116a021c52a8a4907ae0e1c3e7413b8e1207ba06dc99301b60ba43278a61159d036e0698209007220ac07480db116a162c2e080d715362094138826d158e1f2c0d88b5b02762b544c987570b960da40d589d7048e2b3c419856b14c21aac17c819d09de13dc1e3800304aa0baa09dc4210ec203c44a488330ad613f417c813b033906c64c984c7159d04ee0d8813a8413264c13a8359098e2b3a06dc0d701d22a6c4c98039105609d43998945108a0c5c06d84fb07860ba4389864e81b715e45678359098d035e0748a9b132600e44158acd106209d41388a5f0b5a06f444f8ac7108e211406d80d7062e205452a83bb138a12d42bd870f05d2138c24782c30a15080e500834083c713843d441cd95aa0bac1f58726804b120401282f6827b10fc56a84fd113e252a09dcad50796162417540d189b60c8c3a0403981a2266407280e107762a6c01c854b0d562b3a043ca9b08420304104404786461d0201cc0d1008e285407480d3158e2a6c2d68ad504e200e4042814d00e21bda023c0d104e216c40a6808501d2034c56380e501a203841dd8a9b0b5a2b5424089990a2e09c41368acf0e9e1b0c3e28ad10dee0e2c05a81ab098601dc122833b05d627c400187110b02184c0e64039959a145c136813f01c204ec0f182e300ea01c4043814d0072022c261403987ee0fd41f983f9040605bc02382eb078210f401c834a827704ec09e83e88b6301c437b45ad913e1a7a2d2cad10a821bda068cacd04ea034426d8446889f1ef4227459985f615d22b7c54b0a82294229bc19f03f207ca296cad1015a08fc567854b0a821aaa068c0d1158e034a28ec7cb159e188436f860d0905034606880d286f30e9426e40d181a203a218ec993159e15ac53087f281a330e41478ad10a2e038472a8e3304ea09c454d83351326375c56a8e23088e0d84068827504e2039422384d109b2285419a8ad50b46264c54d870107ce15041c38acf035605343ef85a50e9e17e419d82e50a4a29d418e87330b2e11fc00381c081a33bbc068854b0d562b3a068ca150b46348c0e181d100163b146f58e950e861bdc0d581a303c20cec14a8cd503aa339c4f98cbf1a3a18bc1bb82910a26097c1bc851d0dc2034228bca9b1156264c53b812b159d142608088788a07264c31d44ef959e1d3c20544b380ba28540f144af92922dcc4a344a989b616c2253c789048d129633686a48923152c277402b8056091a043c087004e065a233c75108ce1912246cad505d60f1a237c7370cb212a222dca150975058e56385b903ae127c02e816308d1014e0b78052889f1f9410843cf86462b3426d84b282cb2b3c3e183ce8287050c0b2840a883b0ac4069828b0501106e45988b515a6162c32343e795a2068c38043e185d216044c989b487b706ac0d18197034a162c0cc82d505e50eae45a88b30b1504866f987a9024238020e4cacf15360f341e3865709fa0be456389490f8a07243b0421987fe08621cfc8470652140a197cacd00aa14da01ac32d00690a7e4c986c284cb281437342198c8a2b4400187510335016606d803300b107ce56681f315fe07d2031c06300d209020f7c5e30ece17b20dcc8ab0c9106160cc8829094d028e1c38a4a811b0234051848c828f013c0a4413f88c211ba099c4d109b22b8208dc847099200fc04c40f18b6e02f62e881d6813f10bc3344073915625dc4228073129a0ca44a88a9b15a62b344c98a770342027c07980ef01d20cba04fc8ab12ee01cc422894d12a215bc54d8ad3159a264c4178a770b2a111c07481b880e7264c05e89311caa2a6c6a78ad31d8a2a745478a9509fa375c422882f12ee29dc45581a100e603c4079811b030a027c42280bd152a2a3c54d8a9d00e603c40798ad3023625dc1918853105e2b342ca82b100b6051c0f1409f9bd621bc50a8447159a33541588233001606e428b80d301c207545638c390776113c68e89591dde144c56a8e230632027c167807103c604cc09f8c6318a20a7c68c8d3108b61eb43678df70a320d6c13282371bbe07bc6f9877b0432389c14f8a9b1a9e1ea46ff8881159e17ac69186fe813f33540ea8a77142a111c56681b91d8a16643a084cb098a32fc148839f1a9e3354119800b1a3a144c18c8e2315aa3bbc56980d3158e2b3415889ef06860ec434e80070fb20de41688d1905f234c422d87ad0d9e37dc28c835b075601c40a6808b010608341e5809f07c21a8423083db0471)))) (q (q (q (ReplayFast.packedGroup 6 0x2b5403780130aaa07e40fe81530f8a1c9c1e582e9017a1da41eb85550eda01840b88009136a264a004c0ab0126057424f871d0012165a05ec2bd0dbd01862b080aa80272b542aa815302e2093c3e2805d07920f3400982f905ce1284168855312aa03f4339812702be018423481490d7600e43608485084e03cc117406f81b601bc079824f00ba0b8c50a837103ea06ac0a98ad50f8a03c41eb80bd0c2618343b48587020228540d580f30b0e032456a83d7049e1f1402e83af02d2215c4318ad509922b4423982eb00061a040ee8a3b06522512080c1cf05d20b9c353862b0006040456882090a82198405a84f10489082656885410cc202d4392824509ea1af2078c06f01e6093c02e82e3142a0dc40fa81ab02a60f1417480f10c2618343b5858701921a9c0ce8003091a11cc56840f18f8a1ba438d40db8dbe1f1417c848314c102f615e871a80df1f1403782f906d101be127805d03ea06ac1b88363090a159c56a820905c6134426c8a150636054c3e280f107ae0de4309860d0ed21d844c9806f03820a0c12787c500ba03240b488630072036c140406f839e0ba4353862b017a0664037821286f32b5415e86de81e3093c02e86df03ea06ac0a983c5069220cc309860d0ed61d8407843698dd21b7a0b4c24f13ca2b440b484730bd10d8e4cb86a481e30ba41f080f109b90d264cb836882a71f1436f814f94c213ba03bc21f00ed02a60548153029d0d1e23184570b590c1619584651bae1e7400e81e8841f343468b820e84bb1e743a883ff04a5096e6958236845b1e7448e84e0842720ac1f541df88c625dc05a83d880d301a42e341878d2e17b20c1c2431599056e6ef8378817f0e442fe81968097075c27284651bd61e740ad81e880532b4410f80290556115c025407f88ca1084219400795a215dc56a8007085e0ca4566800d0002013e2e2854e80472b3c530818b0816173c0ce4007959a00340008ad1000e2b4c10f836307ce0532003c0c3017e0c0c4218a9b128a118c0068ad1159a03040c182b70426150411c80b50456112c26e82e9134200042bb880915aa0e1c40e87a107ee0fcc567828914c2013c27e8463065a077c05c8023158e0d244ae83c10b3a001c4f68186809f0d1c2ad822d01361d0c18282eb04ba000c027862d069601fc12d438987121cba258c4fd085e2532256c4b9168612da252cad301a6177209fc545027d0c06180854708be1cf221bc7c709c90c5609d84e4842f1c0c21b87711be5015e02b821682ab16ec18a414782aa051a247ca4b0442168a147c28f0eee33540eb447795a603a41588276846f343411b8d2309c911d6412862d0f2d0fe6258811f033a16042d5405380a62b3203acacd00b60ac403a405387f20fd4029446789ca17fc195434b856e18fa1a3cad10ab614fa10acacd05620d1a0cac34b0c5d064e02d82148323211c191897707d5063e54b81930322063c0ca8341051106ee0dd877719aa1f1a09ec50f0279058e12781628887265c252443b8bf62b52020c425008110de706877a886338343da43979c1a147a0f7c6d103dd0e4e3688df8871f1b3c0f743798d9e37e2130cd4304c108de6a18236846708cc68d434d84663472005c233001507460e88d1a8697074468e433f83a2002a195c38f08850c961c78d18851f0a3c21b41c3851e070a0ddc1bb086d00ee01d8ac6817702ec28e41858ec2061218cc805159d0b2611482c8856b0e5c56640878706021a09fc2b5027d016619280588137152c04d4307817e0c1a024c0e5065a0122187c379158d082621e8208818f031c1a5428792fa00e2097cdd7025d009e4be802683cb337421087aa83ab115c30a413d8a260cfc0f2412f825e3354119412f8016343468d85130632097c6a6862f025e2b446918d2f1a8a2b3456784210f5604f4194856d086a335466e81d3197e0e4c1a6413d80660cac390412f8862353c5678a9b15a23534628897d01a604f466a81d5051e30ec6918d2f1a8a1d441ff84210f5633740e98cbf050e04bc6a78a9b061e1974419443183760752097c11b09f604ba212c1bb03850e4e1c9858c88430ffc00c870908cd0e161c285988827264c2b742c983562b3456882a905910c2650a84d506110236046819a880718dc213822e8473136411c40878862021a200c05b0f490fc635286d7138e26e21f6c00d153e1ffa188cac7007e11dc09e8124860f030c18885848233046418343eb8a1221ba1e3c4010f510efe3d4877f0ee210ea1d2c02b08550e5e02d831a817b16d405e438b90062df436243798be60efa1bac39107750d5e134857103b1056e6328c630d2e056c270434b81ba1c421a3cacd00b61992036cacf0fb6100a033c06d00ce0f2a028c15500a2054204cc03f099210d4194809886870d5c3c8433f8c5e1eb219dc53715990b0e0688b430c0900ae191802b04ea169c566404b95a202b40258244805700ac26d8acc84db0bec04583f082b32b340ac8ad0805700ac1618085029900ae54d82c305ea2664138826d00e200aa18bc54b0ded00ae296802a85870b0c2a5899909fe2a6c3558ace8587145c1388ad10dee18e4038808b02990a461a183968513264c095420f9a4634aa104c2890ab2133438c408f870e065c113808e83df146428d87711bed075e1478290838f054c0558150836333743d540db8f26) (ReplayFast.packedGroup 6 0x6e31387fe802f348c6958ad10fd209842108d0d09c9004611b84210e71002600880f5002e19f4131824f1536017456882f705aa002434186730fca1f9c3e280370f4600b40bb892706061b4c2e582f3003606ac259884b10ae298407b8045147618ec01140458d560fc44e38a010c9e0d040d9817d106500b601c80f505aa2a6c423805d0dbe29840958097005a0b54530852f0afa210c3b085c907e20b2436d86ee806f2a6c3e283990ec100b601b802c802f005c0048a9b002203d43e2804502ee22d418182d50da6006c11785070fe22984355818d09a605c40364045802e2a6c14f401b81fe162c20840178022017400d80170f8a00243d185bf0dbe0044006804d049e01744ac892115aa00e40228b090159005e3e287a314c21b7c0088a9b001a03d4127805d15a202d42a08793002e08fc56a81ab0ede0e1c0598349023208aa00dca9b001a264c12787c50732106c0c7812b15a2006c53086df0f8a025c0b887790c1a1d8200dc01715aa013c115401795360d1c19a80d50bbd00460088a9b00362b543e280170fce1f9434180610dbe298414f80630f46170404b80f712920ca4217809d14e222cc45a899314c21b7c2ea83030b92172c1f889d313ae271c265840f0dd6193c2cf85a1057502762b683a4812f264c4ae89550b2e0d0450089b8802f01740048011153602740318ad1016a152c14f88b3116a17043e287a30b7e1b7c00b80d3007209c4231891f03be0c5c01e81630de9005e56887a314c21b7c54d824f0f8a177c04b895d12aa15ac00b82030c3d02765308a9b08361fb2018c46308ae2512008c00d1536004434187e50fce00c43d1806080d729842ce84b480c3264c20d8951051225744aa8597068228042634031803600443e28683001216fc03087e50fce093c56a83870f8a15cc530848513261b7c02e85d5006225244a88329085e0e941818a3b09be110c0d58a15048e05e4316814e80632b54220895d12aa165c263864f14020ba41a08ae308fe0dbc1fd81ab094e1112008c0111535005e0b8817308dd004600d8ad5049e017405580970022159425780bd15a10046055809700362b541c3824f00ba2b442fe80b50a820d2c2ef80c901d2087c03b814d01ca145c050801100d6027419382e5075200c41a74011802e0042064c0ab00362b54027822b083502ce194842f0aa1013e5688329085e013c24380b3088d02ae006844100362b541c3824f00ba02ac22b80e3065215442f880e7077602cc22340ab80362b5405580450f8a002405587a30b7e018436f824f00ba118c5848039015902f61a5855f0aae0e1c3d083f707e605bc17181f50266067c0b0806a816717f42388a61000202ec1c64045870e093c02e8ad10bfa02d42a0834b0bbe01dc0a6851700d60b9402280310ce902b656885411326087c380836514c2090c0d5811f0816160423a862d13ca00141a940ab803601740558463128a106a055cad515a20d2c0558ad10a821b7c1c387c514c2190428887a10e860bac3b7809d000600c430983e10ce902ae36f87c5079e2984241860d071a001a030c47d0899006e30c87c50831002600487c50631002656a8009153617041c3829e80132b54004842f15362b440048ad5087a10e4056855503fe07f4220824f0f8a01741be80610142211c07a80ab03c21364255822b108622d418181ad019204e4242801b0f6209cc01a80b3017a0932055c00908822b540568555087210f41be80a101ea01840068eef049e017417b8ea519aa002c100843f1872070c66e87ab069a144c6eb8e5506c2388c74a83ad14c2190414f8e33060618bc221825f0f46353476287ad071e0d6c29382a30a7210b475e8ead0a0a1ab472680ab1c7502f616f8196815703344308e011bd61dd2050c4af1292118c32a4061815a2b540048439087a0df4127805d165615540fd81ff03f211043e280ab01ea264c06d81e1026606dc115884310b622d418180bd14c21b5c37281c909de047c29183b7014205c403080630f16154c4e3878f000a26d42a186c881b7211c3a040ab849e2524231823901550336425884f1291032654f822b15aa093c02e800d116a018c2a58ad108e602ac3b0836a815b093c02e81f505c606ac26c84d1015902f626c84d1015b002456a843d085e11045688a9b045622d456a824f00ba11cc03c80ab0ec20daa055c949016a11a412882eb02c20702049c0f905a100260048a9a80c7264c355406195a202b43b680630199004e16784be8013002456a80130aaa264c395847f05d214c2009c00901de093c02e81f50356004c14f899306061b32009c24f00ba07d40d5831b001203bc0038a610e3e1f141b181990c1a1b7c3b740098f8a002417c8368801300240a98ad50f8a298404981fd03f215540098727073a02ac079806f15a2063407983cb05d229840b887ed13260c0c09b89b50b2e0182055c4850eda093c02e899309222b4405682450bb209c401a40938012298404987a30fda106a049c009049e017424282e3142a29841b887ed03ea06ac0a98ad513260d8c06486ab06062b440d085d10baa11cc316809b016a1764138836d064e0b941ce809d02ad01be3558a4f116a1522030cad507960b9c127805d0e4e19840d780ad00c21604066849f0ba603ec05440098a2e2b5403780130f8a002417c80bc8013)) (q (ReplayFast.packedGroup 6 0x10bc1c18550805f1b7c3e180030ace29843a7857115a2104c13a827304de09ac1c5829f15aa170401780030ace15c414f806304e602441b581ab062d00be563802f087e04b4092806909e6102c0cf80be80ab1b7c37b867903561cd4187403580aa00d2066c10507f1031e16382ce817f095412340b1913e1a42056c4d9027d024645a8a9b0ec200263a788b511660c0c2cd800900d71c1c33b405f88be016c0e3404d8162064a00dc2a10b99003e15c845480072a6c001400d8052003a001c50d0e0a1c1c026874f00362b545308ad108260034286870700050136181829e801b013400d8ad5087e1434383899309f6017c006841b053d017e25483cf0a62039c27b882c80371434383870502da006c00382e10c2220ca001ca610e9e264c027804d087e13ec36f87c315a202d415b800d000e0334056805f05c20b94035856b0df2102c04883cb0b02000c07140b7833e0e9a056cad1017202fa055c31508c9017e2fe80e8804b017c012404d809a2a6c20d829e809b2a6c3a78ac701561834026838d000d02ae055874e8133026412b40ab958e1f1420f40a98f3a00843a88376809b02a454d874f05860c8c563816d15aa0e1c56885410dbe136c3e284d7093a1c1425680ab140a1314029865b016e003420d89930a62098c2d3857905d201340ba843a81532a6c20d829e814b08c41f140a388a60c8438a409998ca1acc63140619a4637ac719806109ca377c0908df3086238ec276406f8bb2168a027c5c1014500fe6f08df3078d00e63a7844e804334e40638d36803f008400f8252804f036406e8406801f003c0278ac7007205b41998ad50bea106c013403980ba2b1c0278ad1001e07542e985d5004e2d3c36f87c314c21d3c54d893f060601bc4ce836b13a6275c056817b10f1009e54d8026805b375c016402794c21d3c3f6400f809e1d3c5688a9b007e1f0c24e86df14c22b1c02e809915aa13ec01c85d500de033c51b85c1116622d420d83030b16009c04481ad0916110c06d84d915aa2b1c21f800f0b06065c1ce820d02de0bac05282070416188a01cc03f009e2b1c04c84fb0e9e2b4454d87c3093a017430a8463053e170445988b50b16046407980f501de194c4a48623007213f416680a9028e1c9a079c22f0bb60abc2b58095106500fe027874f1536026456a8ac7007e03cc3c686e309f500fe563804f01322b5421f803f15a22a6c14f82b7060613ec1b5845901f3072c06d40cf95361fb204cc74f132618f2040ce951c660d843dc404f8102026456885d30baa013c56a8ac7019a089411182cf096a0c72027c223044a088416780cf133215dc53687c30dbe059434c80ad009d033e53684b50f861b7c0b28587017902be3fc828e813302045688ac700ba026430a8ad5070e1b7c1118225044202e416780cd087e156c2ba8a6105ca0f4401783ca813302045688221043e05942bb858b0c8d008e2818022812313e427d83c48103048c2e9812301fe03e40408137158e048c040805d017217442bb862115a20adc2398139034a033c0a280af0b0e06641af84630596026436b80cf14da1c041cd866b0356043404886a502361e540de413987761d942fe82ce826f1f0c31180f30e0a15dc0cc862102c9048e04081230baa04dc4cc85770c4229b43e186df0d3204ac0cc80ad0d9904de04081230dbe1f0c44f85770baa1884536812b0b0e06642c58a9b0ca20e7c1ac83f0825718443b74123958e2b44040805d0e02075430a81ab08c61b7c3e18a6d113e2a6c37c836b0245047e1dd8489019e02443e4408181022b545638ad10722033408f80cd07221d942fe82ce823f1f0c36f8037099612d42fe82ce823b20bc0c840818dbe1f0c5638ad5087e01741c38ad10a82298408e8ad515a229843e186df158e10fc2ea80810e9e13ec27b83c303160f8208ec615056e0e4406680b508a211843a785210ad6053c18e802f0a4a148c1f084b507960b3c22380e302de068c15381328103298436f874f0ad60c740178a9b07c212d41cf8081064e0c0c20d81ad0eb9046607f80f90c45040601c854c81fb14d429040fb997e178c21b40f18f061b641ee40e987220b3a046c0750119036e02e81ab03e90186691806081ab29b4405864e815b050c08f819c80531f14056874f15361eec01480f30e9e2a6c3e287bb053e0c0c3824029815a1f143a78a9b0f7603cc01483030e0900a63a780ad0f8a0d54568821f01aa15a454d849d0f7603cc1ca8541104200a4013828114c20ca407886190d220a3406d881b01d20f92078c569072a2b54217842b000e298405d858a81ab03543a780ad0f8a2a6c3dd80f3053e0c0c38240e981fa19bc08e84030929039e54d829f0e0a0c0a06dc1c50ec10356568800d0e9e02b43e280d5043e0d5206ac0ad01aa150453080db016a03fc07e80f30dbe1c1454d8993060604ac0c7822b012e07b412140e387ea0bac330824a81b7035436f88330ad61834344858b0952001a06ac0ad0e9e1f143dd8a9a819b02e41ba40bd823e02f2064c74f1536208205ec5810b3902b6004874e8157157c22e40a195a205c4330878a813b1ea4218409380da0c94695406d8e72108411b40119a460044568402d9bbe00b2030c5b304b5013e1a48198809b162c30d404581fa024a01bc0ff01f21cb2016c393042d004668685af0021) (ReplayFast.packedGroup 6 0x29b444e868c801337ac6918ad11872007400440179bd6005a05fc0bf086503d651f87550ea61bcc4058184817737ac219825d0175005e00b80ba8133026423240f38b7216a205bc8a70f4d00e601c8acc806b039401a409584421062037c06f15a1001605b8005012903c63a8873881b7036c56940ef93261aba074ce3306c2170a073c64d0b8502fe00f8027027500666288019017d038e569856d08ed03767198361037d036e0018acc81b3148c07e401586c20052067c02108290336569814d0625003e26c800e818f114428a40b7997e30e456380fb016d030e2b88498809b0ac4070804c80af039402b406b83a201aa00ec01d0f3903066f587ad0e8a00b4381873900420dda01fc03f1c4d02fe3d7838081670e0c2b680b2817b042c16840bb9bae07a205bc415065502be319818908120d7427340ab844206a2054c05506ad029e10c80aa814b0a1423640a195a6086c39140938036024c568409f89821bf204bc13b03610246048828e80cb348c0ca81e500c90256272818708cd024e569821f0e2d0036083800c812317fc0d84039837617fc01c408f9bae0e3a046c4eb1d75020e282853a810338f472740799c7614aa03bce3b1c9d01ae19f85128017002c28940699dde1402031ceef036901567778344809f0384046404b817a2b3a015c1f30055003e2a2800e809303c4567401180222b3a023c55d0839010618f83848077314465f81bb18760a5c049403980821eaa019c1e31c4d00be16c84b310f100ae0f881f5142a209a00dc0030191005e2f18304801b044439640099bd63144054804a8007000c0048999001a11f4530874f0dbe006c54d82ed002e15fc56a87a3116a22cc56880890902068410285c880370024006847d158e1d3c5308999153615fc04882050d99005e3e1874f153608441d5857e801b003456a874f0012000c44f838b07da1224243851115a20aa400b83bd05021afc2f3801a802f1d3c0068ad514c6227c56387c5076a18644ac881b101e040c1dc8131033a1b743b7400d8dbe298401d87c30e9e00244cc8003153600ac27d8ec500920a1c4be833d19aa2b440448d0d106615ac277802f1dde0e2c16e829f1c4622d4459858b0b36375c01c812f087e011c6f580170f8600ec01580490ad62a6c017829f116622d42c58009133229843a782d7008e00e416e8833067a0034048865d0d9a172c1f880f713a6275c5008ae3081a01aa00bcc3b012a070c3128cdd0846005c568826704360b3c1888125041604a439b80330b2605ac0cb80a10c960e7200bc0af0202065468b8cbf017e075c50180170f360e3c3a2835b0e06020472a8086808f1b7c26d84a9008e02fa017c00300562b44044802e809300ac27d874f001226645308a9b009e1b7c3e180030562034c0a38ad1011201e405a84ef022e01241588ad1016a045c24380b90eb901261c5843f0172065c04280b7039900ae3a780091332298454d804f0dbe00ec00687c3158e2b4403c802b067a018c03b874f001226645308a9b009e2b1c5688079005625f403180030a22001c02484fd013e22d42c5859b00a901260018ad1005600243a7899914c22a6c027807909120cf403486df009101de16b829f116a22cc048858b0d9a172c01c83f113a6275c04b8a01140601ac148859f081901a65638a9b0dbe1f0c35b881b014a10a4538811280c7000c154803b09b60c8c22e84b7098a014c333402b8e9e2a6c568807900060aa4563803b00122664530804f0dbe02d40598117066a00ac28880490b4a13f40d58063045500ae0018ad1005602d43a78a9b00f20aa456386df0076003453087c30012266416b829f14ea22d445980910b161b341f881ab13a6275c501824100d613bc0bd83fc80c70dac048404995a202d43e1874f09ee121c2888077029a060c3b7881905f21c9c02487cc80771d3c0048999000615c42b3826b04de09cc13a84ab071601a453084fb00c60a7c0278ad10766056421f854b15a2002400180b5062e02e408b81ab032e0dac0428083012200ec0e64069800609cc2b38571001226645638063053e024436681ab062d00ae0158400805f00241dd80b88037121c24480b9011e089c56a8a6d023d002654d874f00121b7c3e1802f00062b4403c80c300d21d3c54d899314c21b7c3e180bb00062b4410f874f153601e44c9802f001a002427d83870a4220cc2918525087e111c26884d9014e0a1c00d83f3018e1bbc29882e90181031e4be85950cbd029e568821f0552034c38081e7014d02ee56a889f0aee1adc095818f14e2166c2c5822b01760334277895712a628043d940c387160a7c56a88b5116602242c580c3052a086c23d40c38ad602fc1ac8327065a0b3c2ec81a308d5030646783ca81772b4400480030e9901ae4388b6d10e9002654d874f158e1b7c3e1802f0006003456882a900f202ec2b588330c1a111c26d806b0e0e1c143b0800880d702fc1ac86ef064e0cb403580090bb2030c0d683db018d02fe082868881772984017800d158e0afc35e806b017600bc54d8765064e2b44001832d0bb21d3c03c82a9018606b41ed82c7052902ee00480c10175002654d874f158e06640048007099d01a6017806906522a6c3a78993017e2b541768798817f00bc001806901be0ca42f840698e9e2b1c03486b515a901a61948003005e))) (q (q (ReplayFast.packedGroup 6 0x19fa008cacf006a2b3c03c8ac70c322564568803f0fb629b436f83dd1036049c008403f958e087c08180378d7e1f1413c4035800601cc44c8a63028203d4077401d95aa2b1c567807915aa186400e80ea80330a4c009c7630106018a008cac7159e18644c9858101aa03aa004cdeb0fa602fa002c5390011000e5678003000a0064008803715a1000e56980031599004661c81c31a1a074401a8cbf051e18bc5678acd0006353c3d6813d19aa075c002801906c20dcc0098e331d2a0eb4568801103de00fc72a8dd70082056c711810d005a0a8c07486ad010601a41ab805502321d8c752830080832b3c03c8108807f2b3456882a90dbe29844c984db00062b1c19187db0ada114c0518383085e2004299800f0d161314132805302fe0ba40e7826d020203b201bcacd05620ad426d807500b6013422f8057103e0d2c0cb804300820bac1364019959e2b5403c8108800b2b3c0028ad300062b32004c0690d5a02bc1ab400580120d846f58c39038634340e88035197e0a3c3178acf002638cc5688d23159a335400181d71a9e00443d680f70fa603840248c51016600dc0028e551d4a0064567807902110066711802d01d21ab41568019007e38dc319804e80332b3c05e801880f32b1c4ac80f2809337ac61c8035197e0a3c5678acd0006353c66a81d70022004c0248dd70bca39540e18d0d03a218bc07b87ad0fa600240708d2306c238cc03c8e23005a03a435682ad00fa38dc31980371d4a013e06380c3009d00de5668ad105fe00da03ec03f06a2007c01380a680f32b1c56787db0d72256440d83430ce203ec3b040638232046c0544049801202ca00bcdd7002d00de197806e801330e40e18d0d03a200d465f828f0c5e2b3c56680031a9e03dc3d68cd503ae004c56a8a63158e186471087db1c662b446918011005a04444ac889f09260b046eb807918a2001403e803f1c6e020406582ad00c60254061856d0a5e294c2478e550442152c04d8ea5011a00f4024829b006e1934004823a812b2b3c01a8cbf19aa2b340018d4f15a22b545638619016a30e414781d700220aa43ed80ab012a1a3a055ce551872070c68681d1006a32fc147862f159e000c6a780f70f5a2b1c56a86190fb6041c20f80ab1d49018e5638959159e03cc031407d98722b1c03f80cf08c901e656a8013113e2b3c5318ac70c3225641608ad100061ae43ed807d0162048c06b80c3020203cc3b0819904421b643ee800101da17ba031cacf14c62b1c30c87db13420b543798167018900666288d0d159e30e400c8ac6806f044c29e8063006e0762027c29b0a7a01a403c81d8806b03045678acd00062b4c2ae856315a2036456a80db159a0aa419d844905d6136c05a82b5042a207c01a845f071211e41f7823d009d036e74a83ad01822b3c566800315a615b472a80d91c4638cc56a83611872070c68681d119aa02443178d4f0f5a04f46eb838f10260a8c5688d230b5e039407486ad0106004c061803500d2076402a811901b61d8a072c7ad01e1036e75282ff00dd030656780db075a3a546918ad101b22b541b08e231872070c68681d1159e004c7198acd19aa000c0488d4f0c5e16bc3d680d101ee204c05980e51caa3a94151853900d209a402a81190ec61ab42e1802d0e721d446eb80c082132b1c56786190aee03aa083c3ad1d2a004c7198e211bae00ca072cad115a60aac05a8609034e0cb419385d90ebd03665678ac70c3225642bb80f301d5031e14d853d00d209a403cc05502423a542f040339bd61d142f2802d00f20a8c29c806904d2015408c876300661ab2058cacf14c62b1c30c8755114e059c09240af820e0152046ce21007e38dc057407d94c62b1c44f80b10fda211442186f2806f015408f8e950119004e5678013159a000c569821f15a1004e0848acd159e000c56982b10ace00dc2de80e5077609e41c38ad10bfa150405a80ad01b21f7c121852500fa004c26080c70781004e1c38acd159e000c569856715a217f42a080b5015a0364009813309a2031a084cacf158e2b5400e89590c3203cc07541078ec60462078c02d01e20302080cac70b760402003c0070de5002e119800a8067170c03b8e431c8a102471b891d0065040634a82d081c338cc1b080bf06e60432057ce21015d01ae686806a817b10842324045808a21c408380bc806f2b4c11480e104ed003600680370b76185a027c2fb05ea013c0cb40578556015a002ccd5187232fc0eb8005159902fe6f5810b1bae179204cc6df158e1f6c4dc81090b0216ec18740198702006404c40bb8efa165a04ecd23013a02fc08040178176108400b4129821604342f2837b06fe0c2c39c40d787aa2b1a065cdeb1c422b5415287d11c86102411684e6818b2b1c4ac830d01ad02be06280cb015d00fe6f5803e81db2b4c15480ed0d5217640d182f107b903167108ad50c660314057cdeb015d049656382c10f01048e5638155026904066eb810081ff375c07f410586c20412048c1c301222b32031cebf00c5048675f87f6823f3afc20b411b9d7a018a08ccebd0fed044e74d8ea880d33b140344079872e01e2088c35b00f104363f0852682170e5c2934105872e14a2080c3bf086103fe1df8e2880cb019456840fd88ce2b3207dc75504c5023e14c808e81ef1eb409e808e81e703cc563401d95aa) (ReplayFast.packedGroup 5 0x946f58cd51a1a002c11980191caa02d405683611c66034c2fb80931a9e32fc0e980b91d2a348c03283ad0f5a023c0088ea5000a08843a987550e92180c0238761050a009c711889f0ffa00346eb8c51052e30ec01d874501fa005c00485e500fe03fc151809d002a037400940058036024c56880b900223a9466a8d0d0016353c1198cbf03a601943d68025011e0eb44c98d230dbe298474a8deb0032395405683611c660b7416b8a75003a388c44f86b5058a14bc6eb8c3b094a1d1414781d70d7e0a2c2d7818b02520acc002401d9a1a002c1198cbf03a601943d6808f1a4637ac72a83611c66204c15180130d5a03a46eb87450e06007c1ff801c804f348c6f58e551a1a0d8471988130546004c35680e91bae1d1438183a1003d00161518004803b1b7c6ff8e0109d21384444801c804b02d404480d30562136c02d805f08be01d440f821500a2066c0a8833105ea076c1f4867b047a043c13f401f997e074c01687030e72007c01380970b5d008e53080ee803b0b6c0c540198ada021a008c2ff00dd003608a87dd0062052a002c061000900060018acf0002159c2b889930371001e152801880032b4400083230006001c53b8acf158e29844c982ab04b206e454a8a8f159a136c068805b0d1600dc263817f0dbe0ec400881eb001a0c6a008cacf158e184c16980bb07b900060038993159e29841d68e95000620bc6f58a770022388c00e8c39038634340e88ad11a46008c0128ea5115625dc03980ef019206e412c86f31a9e2a545478acd19aa000419c88430b1e0aa42f780911bae12c431785af01ca03dc3d68745016a038c0a6811704923954038802b005e01ec3c287390bca041415180130d5a00541a8825307be019a012c02315a2264c5678a61000629dc24b849b0192096456682a9004a17ba011cad100062b3c0038a7714c2264c01a8ac7007e22ac03980ef0192096437987531086163c1838acd0552187422386bf142a0c24011829d035616044d586130eb500fe2268acc806b1d544588a4c800f001c2448487159a2b3c0a68034800f001c19185a71599001e0038ad0806b000c06485110b79001e0038acf090e12240668003019100a66f5806d0bca01f2011c00312ee20bc56383eb008a18343b04007800625dc4178acf158e29dc3ed86df000e211c598845b023a21bc02e86f10045001e0148acf0dbe0d6431484b5159e2b1c3ed800312ee20bc530899300e6001c025864103160fac49680988047000c4178acf00e6001c0114029843e000c53b8977105e2b3c56384c90cc6116c4238acd10de12ec15484d500521bec07c827c8023000c00885670ae2)) (q (ReplayFast.packedGroup 4 0x2b32002cacd0012024c568801b06ce32fc0e9806b1a9e34340e8800515aa15b406f84a30d6a30ec147862f0f5a002c0478d230b5e0aa413d8a6301421d1c10e83371326227c5268011013e0a2c0528e21001e06041d680231c66204c74a8dd701ca001c71b802919aa075a005c0090ada2b4400d80df01421d1c10e83370029002600980191bd6375c74a8093000a2b5444f8ad10552348c5318e210036353c4c983ad001a0f4c00580b705de38cc2a582210ffa1d843058c5101a630ec2fb848f007a109417e8147007200ec6868ea5080a01ac0e88cbf0c5e083c2f282970f5a023c072807d0012005a009c093000a2b54531857113262b443a482d700361c2c10d821d059e004400c8dd71d2a39547108d4f075a003471985d71a1a348c5688cbf0d6a074c61d806b03a20a3c31785af0f5a023c072803302221ce400980210ea2039c3564019803215c4049800515aa227c5688993016e0bbc3fe84bc8033016426d800515aa2b44531801b0e16264c22383a30442096404580850c6a152c31c40138546004a00bce37000f01dc0034015886a037c02c81f70855004675287f50b3a181a002c00515a200360498a611156008c3a48140800b034c158801b15a2022400282fd043610fc05c82cf0bb20b942c8400b913e08d2002c01b15a2) (ReplayFast.packedGroup 0 0x2b3c002800300022b4a001c003019100160028ad30036)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804a008009000004060000400000000000810008020000010040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804a008009000004060000400000000000810008020000010040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804a008009000004060000400000000000810008020000010040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 77, 87, 100, 107, 154, 173, 174, 182, 204, 207, 219, 229, 231, 234, 243] 0x804a008009000004060000400000000000810008020000010040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

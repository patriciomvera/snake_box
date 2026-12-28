import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1c619c31823) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x7f07e)) (.fork (leaf 0x1da2b45588d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b42682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023e46c879)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x400708de1b836050060)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x14226444819) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1322540c815)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1e2384688cd)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15626c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x119882)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x2023045c841)) (.fork (leaf 0xde19c31847) (leaf 0x11e80c))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23b468871)) (.fork (leaf 0x16e27c4c897) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1c23644c859)) (.fork (leaf 0x1f21e434859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423807) (leaf 0x9a11406805)) (.fork (leaf 0x1622bc5588f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1c43782f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1161fb)) (.fork (leaf 0x1822844e899) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ea394718a5)) (.fork (leaf 0x12e23c44887) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023e4608b9)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19231c43847)) (.fork (leaf 0xde1ac3182b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1151df)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ea2d459895) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1ea1f43a835) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x42004)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb65652c8)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x2023045f8b1)) (.fork (leaf 0xea19431825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc74871)) (.fork (leaf 0x1aa2644a885) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc3a869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2a04c02803)) (.fork (leaf 0x15a2944682d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1c43786b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ce38c51863)) (.fork (leaf 0x14621441803) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1ee2e45b897) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ca35462885)) (.fork (leaf 0xf21a424829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a26c4981b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1141b3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b635469853)) (.fork (leaf 0xfa1e43a855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a29442825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15a2744888d) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11a804)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a433829) (leaf 0xc458123c))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16e25c43817) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xda1341680d)) (.fork (leaf 0x1822c456891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc36851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c718a7)) (.fork (leaf 0x13224444885) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023c4708d1)) (leaf 0x1f23045c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d244))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21dc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xc3)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23b45686d)) (.fork (leaf 0x1a625c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb8d6a2d2)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 2 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xd219431845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x13a2644a885) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1c23646b899)) (.fork (leaf 0x101177) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1da334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ce39471863)) (.fork (leaf 0x12622c42883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1722dc4c897)) (.fork (leaf 0x1722dc598a7) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e438869) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x108133) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e2744d893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x102a03) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1c234464851)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2b452885) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a464869)) (.fork (leaf 0x19a23445885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb1d5c2b6)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x20230450841)) (.fork (leaf 0xce18c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23a468871)) (.fork (leaf 0x16e25c49817) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1322240c809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19e32c6388f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1c22844e821) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c718c7)) (.fork (leaf 0x14e25c47887) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1c2364688c9)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfa1c43686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc74879)) (.fork (leaf 0x1422744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c237c6e8a1)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1e43b867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5b036)) (.fork (leaf 0x1d62b45588b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a626c4a893) (leaf 0x10f617268))) (.fork (.fork (leaf 0x10215d) (leaf 0xb7567236)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 2 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822e4588a1)) (.fork (leaf 0xee1a433863) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x13a25442815) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c236464899)) (.fork (leaf 0x1f21e43b859) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x107145) (leaf 0x9211404805)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1c437867) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411021441004) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae32463887)) (.fork (leaf 0xda1ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1b62744d81b) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xa213424845)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1b634c49853)) (.fork (leaf 0xf21d42a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19a2b446885) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb45612c0)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21c434865) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23d45a875)) (.fork (leaf 0x13225c4a819) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1e2384688cf)) (.fork (leaf 0x1e21c437851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19222442809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215424819) (leaf 0x2023e4788e9)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43282d) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d46c879)) (.fork (leaf 0x1422744a81d) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c2364688a1)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2d44a835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x73)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a62cc49883) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11c808)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x118a2f)) (.fork (leaf 0xda1a432863) (leaf 0xbc571238))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x129822))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x19a32c4584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23645c879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1422744c895)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ca32462885)) (.fork (leaf 0xf21c434849) (leaf 0x120890))) (.fork (.fork (leaf 0x101133) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1b226444819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746a89d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x13225c0c817)) (.fork (leaf 0x1762d459833) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2384688c9)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15a29451885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23c4748c9)) (.fork (leaf 0x13a23445885) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822c450841)) (.fork (leaf 0xee19c31847) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c474871)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f236464859)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11e21c07807)) (.fork (leaf 0x1de2c45788f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1c23045089d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12e23c43883) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc608bf)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1d232462849)) (.fork (leaf 0xd618c2582b) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1ea2d459835) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba35469895)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x5602c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11b806)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1822fc50841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23bc58871)) (.fork (leaf 0x16a2744a885) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f21e43b875) (leaf 0x12a824))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x3205404805)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3105209411822042804) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2dc59837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1b435863) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1722d4598a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1f43c875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc788c1)) (.fork (leaf 0x16e29c51827) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a27446885) (leaf 0x10c611420))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb3d60234)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644b895) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc34851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62cc528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19226444885) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1c237c6e8db)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1c436865) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214424811) (leaf 0xf21d434865)) (.fork (leaf 0x16a2944a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x6604c)) (.fork (leaf 0x1622b4558a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1da3945686d)) (.fork (leaf 0x1a626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xb9d6c2d6)) (leaf 0x1fe3045f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 2 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5c841)) (.fork (leaf 0xea1b432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1aa2744c895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b899)) (.fork (leaf 0x108177) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3346588d)) (.fork (leaf 0x1da1f43684d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ca38c51863)) (.fork (leaf 0x14624c42883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1c236450899)) (.fork (leaf 0x17e2e45b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21c434849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4988b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3846f8db)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1c628c31823)) (.fork (leaf 0x1762dc59833) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e238468851)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16a2b452825) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1181e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x133836))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x400608be1702c050040)) (.fork (leaf 0xf21c434867) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023c458871)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19216428849) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1de33c6588f)) (.fork (leaf 0x10a16f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1c230450891) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19222443885) (leaf 0x106605262))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1c2374688cd)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23dc6c879)) (.fork (leaf 0x13a26c4a88d) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1e43b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x60040)) (.fork (leaf 0x1762ac5182b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a62cc4a893) (leaf 0x110619268))) (.fork (.fork (leaf 0x10c15d) (leaf 0xb8569236)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1822e458841)) (.fork (leaf 0xd219c31827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23b474871)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23846c899)) (.fork (leaf 0x1f21e43a869) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3a05406805)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1c437867) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1822844f89d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1da394718a5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ce32463887)) (.fork (leaf 0xf61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17626c4981b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe21a428849)) (.fork (leaf 0x16a2cc52895) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762b4558a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb55632c4)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x19a32462885)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660dc19813) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1422644a819) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2d459893) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e21c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13623c4688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf216424819) (leaf 0x2023fc7c8f7)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1c43682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x107151) (leaf 0x19a31446885)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x7c078)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xbad6e238)) (leaf 0x1fe2fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 89] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 3 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1171bf)) (.fork (leaf 0x1c61ac31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13a25449885) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee19c2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1c43682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023e45c879)) (.fork (leaf 0x1ba2744681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1aa32462885)) (.fork (leaf 0xd219424829) (leaf 0x120810))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b22844c819) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c234466851)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1962ac4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb0559232)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 0 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x202304588a1)) (.fork (leaf 0xde19c31827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b458871)) (.fork (leaf 0x16e2644b887) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x6a0940a805)) (.fork (leaf 0x17e2c45788f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1fc3886f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c22844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18e23c44887) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d2344648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47b879)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x116a2b)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe21b42884d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xea1942a835) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x4e01c)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xb6d662ca)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1822fc58841)) (.fork (leaf 0xca18c22825) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23bc68871)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc3a859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10a20c02803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x14227c4d88f) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1d638c51863)) (.fork (leaf 0x18a2944a885) (leaf 0x130830))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023c4608b1)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e434829) (leaf 0x121812))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1161b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1aa34c49853)) (.fork (leaf 0xfa1e43a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2d452885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15a27446885) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11a884)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12223c0880f)) (.fork (leaf 0x1e2304588ad) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e21c43786d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19224444885) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x2023e4708d9)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023e47a879)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d638c35863)) (.fork (leaf 0x1ea2d452895) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x64048)) (.fork (leaf 0x1131ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1a62cc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xb956b2d4)) (leaf 0x1fe3045f8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 2 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc76871)) (.fork (leaf 0x16a2744c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f23646b8c9)) (.fork (leaf 0x104177) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1622b45282d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639471863)) (.fork (leaf 0x11621441803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1822e450899)) (.fork (leaf 0x1722dc59837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a424829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10b133) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10317b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc59893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e238468891)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a458871)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xd216424845) (leaf 0xd212414809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6588f)) (.fork (leaf 0x108a0f) (leaf 0x12581a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c230450899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1d239c718a7)) (.fork (leaf 0x13222443885) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1422744d88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1722d452835) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1e43b857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x5d03a)) (.fork (leaf 0x1d62b45582b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10815d) (leaf 0xb7d68236)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219c31847) (leaf 0xc057923a))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c236464859)) (.fork (leaf 0xf21d434859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109145) (leaf 0x11221404805)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1da394718c5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ae32463847)) (.fork (leaf 0xda1ac3182b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1181f7)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3846f89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x19231c24847)) (.fork (leaf 0x1722d459835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15a2344280d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb4d622c2)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22844c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b434851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1e23a4738c9)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc788ef)) (leaf 0x1f23045c899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1c43684d) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23d45c879)) (.fork (leaf 0x1422744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x104151) (leaf 0x15a29446885)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf3)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11c888)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xea1a432863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16a25449885) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23846c8d7)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1622b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x12621c42883) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722d44c895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x19231442845)) (.fork (leaf 0xf21c434829) (leaf 0xc958b240))) (.fork (.fork (leaf 0x103133) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746689d)) (.fork (leaf 0x10117b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x14226410819)) (.fork (leaf 0x16a2cc51893) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234464891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a29451885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23c474869)) (.fork (leaf 0x15a23445885) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x104159) (leaf 0xb155b2b4)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230458841)) (.fork (leaf 0xee19c31827) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16e2644b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b23244c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb21240c809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1fc37867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844e821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x18e23c43883) (leaf 0x105603262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1a2334648c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232444849)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc748b9)) (.fork (leaf 0x11519b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1c237c6e8d1)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1722d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1ea354698c5)) (.fork (leaf 0x108175) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a034)) (.fork (leaf 0x1762b45582b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a625c4a893) (leaf 0x134838))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x11b886)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023045f841)) (.fork (leaf 0xde1a433863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2744a885) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23846c8c9)) (.fork (leaf 0xf21dc34859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x102145) (leaf 0x5209404805)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3105209411821441004) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba15429815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2cc53897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e32463847)) (.fork (leaf 0xf61b435863) (leaf 0xccd92242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfa1d43685d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1722d459895) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1ae34c49853)) (.fork (leaf 0xf21d432835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc708c1)) (.fork (leaf 0x16e29c43827) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a2344280d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb4561234)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xd219c24829) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644b895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1171b1) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e21c437869) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13222442809) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc708df)) (leaf 0x1f23045c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23d474879)) (.fork (leaf 0x1ba2844e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x19231444885)) (.fork (leaf 0x1ea2d452835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x70060)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba56d2d8)) (leaf 0x1fe3045f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 2 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc588a1)) (.fork (leaf 0xda19431825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc748b1)) (.fork (leaf 0x16a2644a885) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10c177) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x1201c02803)) (.fork (leaf 0x1622b44682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346588d)) (.fork (leaf 0x1da1f43682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d639c71863)) (.fork (leaf 0x12621441803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x202384608a1)) (.fork (leaf 0x1722dc53897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a31442845)) (.fork (leaf 0x1d21c434829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c237c6d85f)) (.fork (leaf 0x10c17b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1e43a865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ca2b452885) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15a24446885) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb355f2bc)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782c050040)) (.fork (leaf 0xe21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e234458871)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be36c698cb)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e2304588af) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc36869) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c230450821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c718c7)) (.fork (leaf 0x19226444887) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1822e45b899) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c237c688a1)) (.fork (leaf 0xfe1ec3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ca38c32863)) (.fork (leaf 0x1722d44a835) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x128820))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x43)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a626c4b893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb85692d0)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 2 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1822e450841)) (.fork (leaf 0xee1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c476871)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23846c859)) (.fork (leaf 0x1f21e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x5a09406805)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1c43784f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1c23045089f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea394718c5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1ce32463847)) (.fork (leaf 0xde1ac3184b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x17626c4581b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf21a42c849)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b235469895)) (.fork (leaf 0xfa1d42a835) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4708c1)) (.fork (leaf 0x15a2ac5188b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f63ac718ab)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb5d642c6)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x19a32462845)) (.fork (leaf 0xf21a432849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1161f5)) (.fork (leaf 0x1b22644a819) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x420740c815)) (.fork (leaf 0x16e2d459833) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233464851)) (.fork (leaf 0x1e21c434851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x119802)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346584b)) (.fork (leaf 0x1da1f43886d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023e474879)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10c151) (leaf 0x16a2944a885)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e07c)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13225449885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbb56f238)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6610d8019803231ca10dc21b043f087462e421b8436087e10c8c4c8437085410dc21f187900460958010842b04ac10ac21b185504ae09582158382305a095c215025706fc095c20d02573004095cc0302572fe4095cbfb02572fac095cbd702572f44095cb1b17a50046008812b843604ae10f812b803204ae10e812b843204ae661812b81ea04ae651812b998204ae656812b995604ae615812b987a04ae626812b98ba04ae639812b991a04ae636812b98de04ae631812b98ca04ae62d812b989604ae61d812b985204ae610812b984604ae09582218cda2b8a07ac01901eb085407ac1c101eb086c07ac21f01eb086407ac21d01eb007c07ac0f504430844110cc7104433004110cc8b0443305c110cca5044330ac110cc87044330f4110cc6d0443313462e40198032088610e8c5e80330064110c219189d006610f8019803230fa10fc21b043f087c617421b843608860e08c188437085410dc21b180d08560df8215842a2fb20dfcbe5037f06fc5f342118422324a008c01104430874110c21904430064110c21f04430704110c21b0443329c110cca90443324c110c01f0443322c110c0f5044331c4110cc5f0443313c110cc3f044330bc110cc1904433014108cbf904232ca45fd40f5992603d663180f59682319200fcc93003f31e400fcb4518f5004600f8011843e004600c8011843a004610c80118382004610a8011991e0046648801198f2004663d801181ea004660c8011985e004661f8011989e004662f801198e20046639801198c6004662e8011989a004661e80119856004660b8011802208465f68211980208460708bf880232f94008c01117cd03d610d80f5842a03d660280f5980e03d65fd80f597da03d607a8be6803f084400fc21d003f086400fc019003f087c00fc1c1003f086c00fc215003f083400fcc75003f31dc00fcc63003f317c00fcc4f003f30fc00fcc2d003f30bc00fcc21003f306400fcc05003f301c00fcbf9003f2fbc00fc01f04432f445eb421f8382087e10f8c1a8383303c0e0c1c11821084610e82118422318210ecc53043b000c62a4211843208461088c508433310c10cc1d11889084600c82118422310200cc2230033087c00ccc31003330cc00ccc210033306c00ccc0f003300646084211842208661118c3484230864108c211183d086610e82198432303210ec221043b08745fb4221846e08861108be2846f3eb411bcfab179d088e1088223843e3072108c219042308446054219843a086610c8bf4843b088410ec21d17c108867d582219f522f3210fc211043f086c6044211843208461088bf28433087410cc21917bd08767d4821d9f4e2f2a10dc211043708545f84211843208461088bdc84333e9c10ccfa5179108561088215841a2f6a108cfa504233e8c5e3420d9f4608367d08bc4840f081c7b542099ed2081e57c8f668017002c729420580163942101c00b1c9d07fe0058e4c83fb002c72541fb9c92002e5778e4680130024005cb73001507e600481f996e2002a003c009000f2dbc0054005800a001e5b5800683e300140f8cb69000d07ae00281eb96ce001a0f0c00903c32d340054003800a000e59e800680030004001cb390005076600081d9966e000a0ebc00103af2cd400141d1800207465998002838300040e0cb2d000506fe00081bf964a000a0dccafb03732bc458641b395f206ce5778b0a83632bc40d8cafb161106ae57781ab95f22c1a0d3c9d50015068e4e8800a831326bc005417d934e002a0bdc99d001505e64cd800a82ef26640054175932a002a0b9c00b02e726440044171801605c64c7800882df002c0b7c989001105b649c800682d724cc0034161925a001a0aec929000d056e47d800682b323e4003415791ee001a0aac8f5000d054e479800682a323bc003414f91d2001a0a4c8e5000d0516003814591b200120a1c0070287235c002413f800e04fe46a8004827b001c09ec8d1000904ee003813b919e001209cc8ab000504d635f800a82671af400541318d76002a097c6b5001504b6359800a82531a54001411d8bf2001a08cc5f5000d044e2f98006822317bc003410f8bda001a086c5e9000d04262df800281ff169c00140fd8b4a000a07ac5a1000503b6231800881cf118400440dd88be002206dc45d0011034e2138008819f109400440c988460022063c4210011030e20f80088183107400440bb8832002205ac417001102c62058008815b101c00440a9801202a6201800a814f0024053c4010015029600480a587fe002a051c00901470ff400540a1801202861fd800a813f0f5c002409d87aa001204dc3cb000902661e48004812f0ebc002409587520012049c3a7000902461d28004811f0e8c002408d87420012045c39f000902261ca8004810f0014043c38b000d021600280858712001a041c00501070e1c003408186c6000203fc361000101f61af800080f70d740004079843e0002032c21d0001017610d800080b705f4004405982f2002202bc177001101560ba800880a705cc004405182de0022025c16d001101060b580088077054400040398146001201bc09d000900d604c80048067025c002403181260012016c091000100ae046800080430224000401d80b6000200dc0590001006602a8000802b014c000401180760002006c0330001) (q (ReplayFast.packedGroup 6 0x5cc1fbc16f07ef128c1fbc3d516010fd657183f58d160fd65c0868e87e327e41f8c9f703710f5e57b83d792f60f5e4be83d7928a0f5e4a981b085130a2457443d594020f5650181b887a7192c1e9c65316090f4646283d1919213021e7caed079f2b7c1e6c73310550f2e57b83cb92f60f2e5db898287931cb41e4c73116090bc616082f0878f0dbc26043c5938e07321e1c38d09910f0657283c193de0f063998712877f113c0e640b1839a02c605883bf886206ca1decaff077b0f641ca43bb924a0ede1e08af2850f0a1c574423b95fa08ee567823a80532b84014cb2100510ed62b18afe805300a457043a987523bb21d3c3a71e710ec61d48eee875f0ea477843ad874e3cea1d5cae3075724fc1d5c6550d110ea677483a983e23baa1d3cf35074f07e479b43a585820e961648242867b1b9419e43a395da0e8e56783a396020e8e16482f2800b001478043a1800a3c0a1cfc0051e090e767aa839d89463d5a1ccc4c1073313141ccc0ad07190e5e12f8ae6872b14cc2ae439395da0e4e567839396020e4e16082f28723001c20a438f866e0dd21c6c499071b12440d9438b8fba2baa147c28f15d10e264a5838995fe0e261f18af4870f2b941c3c713070f1c741c3c1a706790e1657f855c8247195c091c12315d50e0e57683838d4220aa1c0c55915fd0dfe29a855c86f72bb41bdc6a506f72b74415437595ee0dd6352837595ba0dd64a38375917625ea19ac33515e50dc61dc8371876606aa1b6c7e510650da64e381ce86cf0b141b3ca8706cf05f41b3c9bf03710d96576836595a20d963f7883286c7157c57f43618ab62bfa121caeb04872ba4121c74d0485001677e8005800a3bfa172c6ed05c90d7e16482f486bb2b941aec0e704250d66572835981da084a1aac22515d50d4e5468afc86a32b841a8c0b906a30674012434992ae06c21a2c941068b25240d8418383060d160d481d486872b14580433d8dba06e219dca8b06772ef45434041839601060e6804180820ce606481b2866f245419bc90b03610cc602681ca865f1714347432d86ee1302195c0e709910ca60ad81b0864b25340d843238b3a2b82190caf706432534190c93f13010c7e4648af6863b293c18eca47063b2ba418ec50116010c6e1f2831b87c20c6e4bd831991762bd218bc0b304bd0c561f18558862725f457b43118a6e0c4654c8b00861f2b94187c2130613076c184c1e303650c0e48f8303923a0c0e48b830382020c060268af285db160458042e58dde0b960ef82e583720b8e0fc81b285bf098c57342dd8afe2c0216dc82b15d90b1657e82c5951a0b165dc8a8a857f138457342bd9f3e3eba000c0011d910ae60008ec6855b000476242ab80023b0a07ac0f51b210aa607a8d8e854f03d46c642a581ea362a150c0f51b110a7e07a8d868023004469240df81be344214dc0df1a1d0a6606f8d0c852b037c685428d81be34220ebc1d719d50a160eb8ce88507075c673428183ae339213fc1d719c5006600c8cd884f7006466b412b825632ea138c12b1971049e0938c8484df049c64140bd817a31a2134c0bd18cd087610e8c5884cf087462b42198432312212ec219188d01de03b8c3880e701cc613425b80e630920e0c1c1182909660e08c12837f06fc5f54255837e2fa2106c20d17b109461068bd6849b3e845e1424795f2141a121caf90485052657b814992f605264be81498292091e5da81b0848b099c573424195c209060128241961e009a11fc83315d900be0178ae0847b0a34574423b948a2a2211cc2fb0661087e003821f89ba105210dc497043712740d9421595ce0856059826280033afc000c0011d8103d66c180f583b2361200cc12b003332fc00cc01901e9036606b80d981b20856574821583560856319821583d606c2095c127025708540954019842a006600c8c8c824f02f4093c12718d508560938215843631ba05ecc63017b319405bc0b7017b2b8c05ec619017b02f4570412b991204ae64f812b994204ae00f8c82824f049c095c21d18b5049e093812b8432312a093c077024f085461d407780e601de0958c2880e73084039cc2300df01bc039cae300e7175c039c5df00e72b84039c07315c901be037807780ee049e57081278bb62b92008c0df0023004468940df9a0a037e0f08d068023004406fc01901bf086c06fcd0101bf33bc06fc23701bf049c06fcca301bf322c06fcc8d01bf31e406fcc6d01bf037c631412783ae049e00881278256049e10a81278432049e10d8127843a049e6808127846e049e681812799d6049e111812799ae049e65e8127824e087e614821f9876087e10f8239989608e662d8c6e846f33c411bccef046f2d1c649422399e2088e6778223998a088e5a58cc6843f04ac10fc215043f086410fc21d043f33c410fccef043f32f410fccbf043f32ac10fccad043f327c10fcc89043f049c10fcc29043f30ec10fcc4b043f316c10fcc6b043f318c10fcc65043f049410fc66915c5049e65681279956049e678812799de049e61081279846049e093821f8cd62b8a008c1d70023004467641d799be075e0eb8ce08023004410fc21b043f006410fccdb043f337410fccc5043f331c10fc21f044731b4111cc8d044703d4111ccbd044332ac110cb49195903d607a8ca2843f331c10fccc5043f318c10fcb4318c9) (ReplayFast.packedGroup 6 0x51c57141eb83d60e6a1adc35b15e9153e4bd8af6804b009457041d183a217922a6c87115e5152e4358af28a8f21a457942e583d20b922a2cae50415150e11585438e9a2ba22a0c19d041514fe44e8af4882b23145184311882a0c461888aea8a6f032c29bc0d5035514be0f588ec84730dbc11cc045047106fe0df8bfe8a5b364c6ca452b9b26365a294cd931b31149e6f38dea8a4b379c6f645239bce37a2290ce0f1c25147e7078e148a3b383c70842c38586388a28dc2c31c4914661618e20895f12bc77144ad895a3c2a254c4a91e61128e2518f40894312847a4445f88be3dc2239c4731ef1127624e8f888a2f364c6cd45159b263672289cde71bdd14466f38df08a1b379c6f9450b9c1e385a283ce0f1c3114167078e1a8a070b0c7134501858638a227ec4af1dc913e62578ee689ef12b478644f5895a3c3a279c4a91e6513c62518f4289df12847a544ed9b26367a275c2c31c5513a624e8f8a8033006469144e788be3dca272c4731ef500460088d3a89c31ccc26044d98dd6136637081b889af060426bc1950365135604b84d5811a041a269caff09a70f7c269c5350abd129e57e84a7923a129e3d98a8c894b1294253c4a70365134604c84d187e606aa267c845099f27b44d144cb809a132e027886889872b94261c075041512ee07284ba897f2bac25fc0d5097f09e4159c42f056512f608584bb84e6075225cc2bf150d12de57184b787b612de08d814684bf2b9c12fc25f096f0afc54340c595ce031606282de82a32c040a8c151096f054c56244b392362bda258ca451601117605f81aa841f083c5724425839610960ca804085970aec179427b960209ee29a8aea82270444089c113071502be05781aa84a3193c128c655036108de16582378ffe2ba2111c71315c9084657282118dba1c6a106c6a5041b1aa417541d79186075e46084c0838311740e5411f95c6047e212811f828e037e08f81aa80e7075c64d40118022006606f8019841a00660938019817a006610e80198432006603b801980e600660e08019837e00665ff801997f2006600c821199fa0846677821184de08460728c78841b0834108c12b04230064108ccfd042308dc64d420d8032083667f820d850a083667e820d8446334a0ebc1d7041b007c106c26f1939075e10881d7837e075e5ff81d78382075e03981d780ee075e10c81d7843a075e05e81d7803e31fa0dfc1bf03af08340ebc24d03af2f040ebcbbf03af09440ebcbd103af2c4c5e9401983ae006600c827b84e209ee656827b995609ee13d84b1998a12c65a48cc6858712c4161caeb058712cc161caed0587387c161c2c31c3912c625884b7960212de70f84b78ffa3872259ce1f0967108c70e44b19c3e12c61688e1c895f3b7c257c1eb1dc112b657f84ad895a12be57184af9e0e12be1f28f08895b3c24256c3891e0d12a679684a9800e3cba251cf3f0947113479e44a19e8a12860048f46893b1274250caeb09432bfc250cf8709430c447c2449d9f0e127620a8f8488bf117c57f447388e62bf224bc22504c512560d98495871a125621884c2891f097c573448d871a0bb2245c2bf0ab10c7618e848b948a0b72244ce55091320fc72b44879cce121e734848790c2121e42b8b04890b0754242c1cb090710f421544818086072a23fc42b039911f63d18ae888f7061c23dc1a1071911e67cb8f9888ef216423bc853079111d60c58ae688e73dd4239c31d1eed117e7b6845f857e3dba177cb0105df1004177c45f05df2bb4177c7ff05dd0ad615a8aea88cb02cc2324471831611c626e81bd8856074a0d6c1ad037b06f40d9446f95ce11be12f846f848a11be26f846f845206aa236cae508db062c109446b95ca084a22fc45f160111a62628469816a1302226c44d08d32bf4234c9c915e51196026810088c7165457044618582118615d846185861186580846195d2117e522845888bb271c57e445b838201ca22ccac71601115e57384578316099222ace5508ab213c72b4453844a0912228c61f08a318940d8444f94860d4a224cac31601111e4e484c0884b2b8c212c0af084b045c0a34423884a108a222c4c5088b1304222c0db088b02d40d9444195ee110656f843f918a25ea21cc7eb08731fbc21ccaeb0873089457444358dda10d636e843584262b92132c26515cd0cee15f833a88672b9c219c0ab05bd10be08a842f823606aa216cafd085b2474216c31d151910ae0da842b835206ca214c55d15fd109e5738427844a0992212c2d9084b1fb457542e195ee0b8649e82e1929e25fa168c2d105c30b84212caed08471fc4574414180ea0502210cb0108431f2c210c6e508431ef4210cac7084329040dc441f95fa107e566841f94862a42091c853024721641e941218242048e09181aa883b2bdc20ec97f083b05444bd441b95c2106e2cf841b96ee165a20cc9e50371105e3478ae2882b105420bc5431601105654c841595fe105629f8aea88272a3c57e4411863a2bf20a5c14b15c5103e3528ae2881b2bf4206c92507f9102e5438afc85170a2c574440985662baa203cae5080f06341054405831a082a201c3e508070f84201caf7080725ec201c8c115e91006580840195a2100652284018fde2b1a1ffcae307ff1a2c1ffcb790d110ff657e83fd938a2a1a1fdc14115c50fe6572820a87ef))) (q (ReplayFast.packedGroup 6 0x14c2d8c1b30b6310c42d8c0c9099116be0238ae08a9322f42a34513809a143e22581ca89d70c4c275c1590291037606e804089cf247c57e44e587a2133e1bb8af289430cac2b144739d063a7222fce831d310a3672d8e6a84ff396c73841ff84fe07fa0fdc28d03f5116e13f81fa84d336e41344127824e369a12ac2551b4d0fb66a08d56852b35046ae421d9a3634b210ccd1b1a6507f610c821c817b13ac05ec0bd03fb07f4146c28d04b3139c12cc4e504b31284093c259024f11cc093c45f024f116c093c3ed024f049c14a42cb9382133a140c91d15ed049e0938280837f0b2c5764077837e01da137c1bf04dd01ce0df80728a1306fc2d744eb837e144a05ec1bf017907f60df81fc851b06fc14644e7837e13aa272c1bf09cd12860df84e484b306fc12c4473837e128222fc1bf08e5116e0df845e87db06fc22d4295837e0a52140c1bf05010ea60df83a8875b06fc1d64127837e049a173c2e707d912ae173850e86fb12ac1be41f7895607da095c5490a1101ce039812a8b5f01cc65a426f84de16ba1d4c3a919610eb61d68cb080ef01dc65845af80ee32da093c077024d13a62748f928a5b13a47c842079eba081a291cf5b040d0e861d08f5285870b0c291451d8a3a148a295c2c31e3514a628e8f1a80033aa4000451b9d52146a293cea70a35149673e8e908a2339f4749400b8016399227cc5111cc90a9e27c82a68a0b13e428244f789ee1412257cdb11b910ec66d88dca81eb359c07a42859ace12ba008c0111a9d09c61388284825704ac1d843a98752325a03bc077192d0eb603b83ac8a3f3e547cc424d97a609321d3cbd3074d0e7e1cf8f5085530aa428f452385523c72290c2a91e2d00160028f148a3f001478c407780ee31fa039c07700e50ea603b83a889d33e0c274449d9f021272103cf63040d08267b0820887433c941d042c39dae0b0a28eced50585000675e80008a373aec00042b99d720ae228cceb705710ab675a82ac8a2f3acc15642ab9d620aaa28aceaf0555144e2898e6c817b02f472e4513817a3962005ce4500151446721800a840b3904102450d9c7e0812101ce3d0405142e71d820283ff38e40ff45079c6e07fa0fec50703f907ee71981fc817b02f40fd4507817a38d2153ce0d054d141670582a6854b382415245039c0e0a92150ce050541140670182a0853f380414f44fd9bfe0a7a146c4fd051909fe6fd828c817b02f413f44fd817a37f227ccde50a1913de6f1850c89eb378428844f39bbe1442278cddd0a2513be6ed851289db375c29244eb89d6149a134cdd30a4d02f605e826889d7375405ec0bd1b6d139e6dd80bd817a3692272c0bd1b5103d66bf80f4895f360407a42679afa099a256cd7b04cd09766bc825c895335dc12e425b9aea096a251cd7304b50966251825884ab35bc12c40bd817a0952251cd71017b02f46aa44a19ab202f605e8d3e88e7350c05ec0bd1a55117e69780bd817a346222dc0bd1a390a6e67d829a853333e414c429588b60a5210eccf5052902f605e821c88b702f467b428599aa0a121d8ccd305090a0e6688282875f333c1414281875e0a0210ccccb050102f610c80bc875f333410cc219195d049e10c8cb280e7049c039426f84de01ca10cc21919290eb664c8219843231f21d4c219190106fe0df845a857b3e7415e424d977e09321d3cbc10499081e10384e4841308242394207840e139a104c20908bd0e861d084ee873f0e7c25043a1874213c21cfc39f09450e861d083ac873f0e7c1d343a19e5613ca1cfcf2909510b0e16184f485530aa427b4005800a12b2161c3a9073d0aa616183a0800b0aa400243a987523bea161c2c31df10aa61548ef6875312bc1d742c385860ec2154c2a9075112be76e84f885873b6c27e42a99db212ba0fdce3103f50a9e28284ea854b141c28042a18a16140a14fc51f0a350a3629082c284ff146413fcdf90a3909a66e8852281eb03d427642678552145212ec2a70a2d096e152852884b30a8429542558a5a09566b6829e843b33cc14640bd999209fa03bc0770179086610c826880ef01dc10e421984aa099a03bc0770431095612e8255986e095612d825597fa0962126c255049b09345ea45ab857e2bfa25fc273097d108636e8420899f1b3c26743d786420f5a058c0b103a90d9e1b38afc8a83150457245a9892e2b9a223c9c5088d0cee226833a87472b741d1436d86da2bb21c9cadd0725098e1318ae68b4f20cc576420b84162b92014c029005d119e0048466856f0adc57542b185622baa2bdc57b160116963f08aea8b4720c457641d983b21caa2d0c71b15c9167e38a8ae48b3b1c5c572459b905e2bb22ccc7d915d5165e3ed8aea86af0d5c57a433386662bca2cacac11601164e55f8b008b231a2c5714027804e2b822c7c79f15d116365448afc8b172a4457e45858fbe2baa2c1c79d15d116063d28ae88aff1a1c571457d93062bda2bcc97f15ed15de4c28af68aeb260457b4573914a2bd206cc0030bf5033606680d88ae307c4481456d8afa2c02157c2af15d515ae2c18b00848f1044123456990e62bca2b3c007134515962cb8ae084c30984573456384262b922b0c20b15c90bce1798aec8abf2a2c57e455d85d62bb22adc56115fd156638e8ae48aaf1a2457145558d0a2b8a2a8c59f15c10e6e2cd8ae0828f) (q (ReplayFast.packedGroup 6 0x1574316c7b10c5b2ba4316c81f0c5b02cc316cae50c5b130c316c18b0c5b2bd4316c2450c5b12f4316c04d0c5b18b457944c395ca130e0c584c2829b135c0a6c0c3047901861f08af4803b2b9400ec0d1003b2c0c00ec061003b083c00ec01d029b1aec0a6423785a208da17bc17505ed0ca64fc832986520e1a35dc3db0d770f7c29b432d95ee0cb6316832d86060cb6579832d87960cb6225832c8d73113435cc9c50d732bcc35cc61d0d73013435bc27903991ad622684c88ccf0c6c57943bb8776199a0a0c3e102811ace57b86b389ca153a210cb0108432bac210c59708430e2c210c33d0843280c21046b195ee1ac62bc86b1975215d2357c5550d5f04342ab469d95c61a762e9869d87fe1a762aa869d82d618e22a0cae50a8301c42a0469b86a22bd211ac22d04c9076e57581db846a076a34cc36f09811a5657186958baa1a5234bcecd0d2f0c7c76546958c7215521eac3d504351a4e0f182b48d2339a4348cb5b1ccd1a3e72a868f861a395a346c0b90d1b06741cb4657995a195e32b8caa8c2713f4309cd5b0c2713b4309c6131b791a2e788868b9e260fce1f9868b87de06aa06bcc7901af035c63d4689907614fa343ce970d0f2d8474a4685864a15e2341caab0aed1a06573868183260e5a1abcaf506af17641ab467f9caa19fe4238e56866b21142b3433386660cd65ac83348cfb2b9c33ec18b072d19ee1648ae88c5339bc74240cd8c52033233cc22b0b0919c634183fa855f2bac157c245055f0abc338c04b0ce307cc26cc2e309b102d605a866d81ce06ca335c3fb0cd72d240a6414b829619ae59781468cd310bc15743419d2e0d061a08e948ccf14dc083465995d2196629b8659851618c627f81aa82431964090435795ea0d5e45d8630810302041ab465184d6194625e865183a6194622684ca886708a4219462795ee189e31c86278c2e189a090c1210ca31944333c1f1036119960fc84d68cc7065c331c1930cc7190411145ad8b5a2c12165c007059519862058661973a162a1e3c44b078d197610d85ff889617fa240c193090114be570852f8ba614be31c852f8afe14be20d852f823214be0d8852f908614ba034c04d00d30dc4080406380c601a60348b0286b73c441adc95d1e25037626380dd81ba0d6a322cae30c8b02dc322c0b90c871554320c5d315c1170e30e85c3867a170e2e18af28c7f0484204461b94d6186a31eca410b1508de11b8b008c6b1b6431a430183160c064e283018602070231dc8bb0c5d18e630186398c2e06c2099cb0102670e2c099c597026704cc2e5434396020d0e327834386860942295c34303610cfe694833f835a349a193ce75064f3a24193cea5064f1464193ced3064f14ac193c3a1064f3c8c193c521064f3b44193c517064f3a7c193cea1064f3a5c193ce95064f3a14193c33f064f39bc193c1ab064f39a4193c3271ccd04460b581108c6f013431bc437039518d636a81b88c6320f429f462f907a132a1a1c3250687290c1a1462d95ee18b645d862d922e153a0a8cb0102a3054420f462b920e18ae48882508c4f241c2fc46238456188e112838a894b3d5c252c4a51ea9188657186218362188612886218c06105a206c107081b1874206c40d15e5187e03783f889372bdc24dc917087d124e24d8493892606ca30ec1070c3b2c9c085461b955615d230cc0b90c33067412246158cb2185632881b086a32b841a8c04506a30bec1a8c07106a1076e0ed82b48c27128c6d546119caa184617e8e5683cb354c0f2c1e51aa1183e0b581b085b31fac16cc43905b32bac16cc2d9047910061c6840184361002305c2f90721181e37786078dda06e2302c37307ad0bde0bb840a83d70bdc0f5460195ce1806059825e8bff0dbc26345fb95c617ee2e985fb8c1215522dec3e50b7b0f842decaf70b7b2bd42dec91d0b7b0c6c2dec4030b7b153c2decaf30b7b230c2de45f995ee17e619285748bef112c26645f59aa617d626c8d508be72bdc2f9c4e509d511fe58b847f833211fa241c1d50907120c0e5403195ce00c657480318a7a00c61128031884e00c6122803189ba00c626f8031885600c61478031847a00c601885f3812e06aa2f8c44b15e517be57185ef84a2105a079c0f3072d17b65fc85ed809e2fea26dcf5709b7086c7aa43f187e22bda0dbcd29036f06dc69342ff89b60bfe17f8390864b254c19243d583c20f522f5c0f30489170606181b284231684108c2110b8117a614585e981a60a3a1f8c57507e32eb4189412f8d562bda096c12f025b04b42c243298d8a0ca636783f08223044419445e788560a222f2c42b050d178e57585e38a8616122f0cae50bc3279c2f0c6e50b39177e41e85468baf26f42eb45db844e09122ebc9c30371174613d823e8b87170c57e417d881605f60be83528b9706e42e5c3f10b95173657e85cd92460ff22e5ca4108b117262ec83c08b8f025c1474437888610de21b81b28b8b158c2e2c5b103a515265798549924615265798549907a15264e285498b6a15222e1ca410b8726f42c645c18dca06e22dfc0db099116ee73c85bb9cea16ee29385ba8b7b112c26045bb9d1a16ee74485bb9d4616ee74f85bb8a3216ee28b85bb9da616ee76885bb8a5616ee29085bb9e460e8213dc7e504f71fbc13d45b98a6216e629d85b7960216de3f58aea8b63) (ReplayFast.packedGroup 6 0xe04033c42900cf1374033c31100cf2bf4033c06705df1134177c17505df1324177c0db05df15bc177cb0105df0f54177c2ef0ca311c4574406780ce19462618af480cf0074033cae500cf02cc033caff00cf0f94033c38100cf2bf4033c2f500cf1574033c89700cf224c033c18b00cf019c328c4b90ca31ec4328c2450ca32ba4328c5130ca31944579468395fe1a0e188868387c210a2316c30315ed182e57f860b8622156a2edc9f30bb7172c57a43059caa0c161828e5685670acc575437786ee153a2e5caff0b970f841c041ef83de2baa2e1c7e5106d16f608085bd821616f604785bd806e06aa246c48d1601110e0ca84438886182a272cae105f70bec01243b3830a176a1b3c88f06cf22241cd401d803a0d9e57e836784760d9e1b383b395fe0ece1d984e58aba139609784e58972139650c84e595ee1396355854e825f2bfc097c381025f04bc20143b395fa0ece48e8af686cf2bfc1b3c01d06cf2bf41b3c23b06cf0a041b3c55d06cf0ecc1b3c4b906cf11341b343b395fe0ece1c083b3825e16f21b3caf706cf1aac17b433b88d20cee33684c4801b0034581432d898a0cb65ae84c885ef1acc260423b8f7615720cbca07032f299c22c411d8b962c02036c11900db04741c5401d803a01b617a806d846e01b657f806d80da065e2ae81978166065e57e8197832e08ee399823b93de08ee4f2823b906e08ee57a823b87c208ee1c0823b885208ee15f823b89be08ee188823b83c208ee1fe823b897208ee1b3823b95e608ee503823b88ca08ee1d9823b88c208ee57b823b95d608ee106823b8dba08ee08f859683c32bf40f0c0b303c30c0c57b419795fa065e00e819785ea065e57f819780da065e2ae81978166065e163819785ee065e19d81978702065e2ad819787c2065e1ed819787be065e57a819793ce065e5c18197832e07861af81e18ade078629881e195d2078626481e1889a078621e81e1886207862c681e18366078652581e183c206e20cbcaf7032f0c440cbcafd032f0bd40cbcb01032f0cb40cbc825032f0e5c0cbcafd032f062c0cbc1970477060411dc1950477156411dc4e504772ba411dc40104771ad411d44e58576139629b84e58b862baa19dc06d06772bfc19dc2c706770bdc19dcafd06770afc19dc4dd067712e419dc353067705f419dc44d0677130419dc4c906770cec272c1a309cb06e4272c1e109cb2bdc272c38d09cb1394316c68316010cee036833b95fe0cee059833b803a0cee163833b857e0cee0be833b86a60cee57e833b89720cee26e833b85ee0cee17a833b846e0cee19d862d8c0218b6580862d858218b6575862d8d8e18b2300c44d0c031324300c2370c032914300c3d50c032ba4300c4610c032bac300c33d0c031614300c22b04890cee57f833b80da0cee059833b803a0cee163833b95fa0cee25c833b889a0cee264833b89820cee15f833b82fa0cee26e833b85ee0cee17a833b846e0cee2ae833b83160cee0cb833b83020cee1c6833b84360cee580833b88c20cee575833b88420cee19d860195ea18061f086018cd61806359860180de1806412838686772e0c19dc3870677209419642c795fa0b1e05982c786062bda00ecaff003b01b400ec01d058f02cc163cafd058f0b1c19dc30315ed0b1e57282c795fa0b1e18082c78316180200ecaff003b01b400ec2f5003b02cc00ecafd003b0074163cae9058f019c163c2f7058f0b1c19dc3110677068c19dc55b06770afc19dc4dd067712e419dc353067705f419dc44d0677291419dc1b90677132419dcb01067707841c642c795ca0b1e0c582c78ac60b1e11b82c7858e0cee160833b95d60cee363833b8b0a0cee172833b89ba0cee21e833b8ab60cee2b784c8858f2ba4163cafd058f2c04163ca45058f0d4c163c2bf0cf9019e1818af6803b2bf400ecae5003b062c00ec563003b02cc00ec35f003b1b0400ecb01003b0bdc00ec01d00cf0c44033c55b00cf1374033c33b00cf0cac2e2401d85ea007615d801d86be0076580801d81660076572801d831600762b1801d80ba007657e801d8d820076163801d846e007633e801d95d6007657e801d95ca00760c5801d8ac20076033801d8ac60076059801d857e007626e801d867600761a9801d85ca0076260801d89920076195801d88220076522801d8b0a007603f801d88560076115801d803a0a22363c54304891b061818af68d732bac316c33d0b090ca61818af68267104c099cbab06a501b657e806d8c5a01b617a806d8aba01b63d8806d95d201b615d806d95d601b61af806d960201b657f806d901a01b640e806d816601b6360806d8d7201b64f7806d93ca01b64f6806d95ea01b61f0806d870201b6214806d857e01b626f806d862201b6099806d8d7e01b6335806d80de01b6036832987760ca65708329848a0ca619486c784561b1e22c86c78b0a1b1e520833c8d8302cc360c55d0d831ec4360cae90d831b0c360caff0d83207c360c6c10d8f2bd4363c3e10d8f0e14363c3810d8f1374363c4450d8f0dcc363c54f0d8f0c0c57b46c38302176a360c0b30d831574360c81f0d831ec4360cae90d830d7c360c32d16010eee0cb83bb870e0eee0fc83bb94820eee26b83bb8b160eee29c83ba8d7f1c1435fc18b0d7f161435fc22b04891af638286bd80ea1af633585968c5b)))) (q (q (ReplayFast.packedGroup 6 0x137c00dc49900372b8c00dc3bd0037077c00dc55500370eac00dc52f003706cc00dc39900370d1c00dc02d00370dac00dc37300370d3400dc34b00372e7400dc57d0037085c00dc1e70037006c0ddcb0303771a740ddc03f0377056c0ddc1d5037706ec2c1452f80b214be119852f842e14be0d5852f80e214be0f8852f8c722b821a3c38d068f0e641a3c4c9068f00b41a3c36b068f0dcc1a3c34d068f0d2c1a3c44d068f15f41a3c217068f157c1a3c01b068f293434e41df80de077e2e981df842e077e02c81df8732077e01681df86d6077e1a5801a80c72bfc031cadd00c72bb4031cacf00c72c04031c54300c708dc031c2c100c7062c031c2bf00c71374031cad900c7077c031c64500c72b74031cad900c72b3c031cb0100c72bfc031c54300c72bb4031c2c100c708dc031c18b00c70afc031c4dd00c7077c031c4df00c71574031c49900c71084031c44300c70914031c38b00c72d3c031c21700c70084031c063068f01541a3c38d068f06cc1a3c399068f0cb41a3c531068f119c1a3caf3068f10a41a3c07b068f0d1c297c09b0a5f0c7c297c3e70a5f0de4297c37d07d5018e0c58063959e018e58080638a5e018e24f806383a6018e0c5806395ba018e5768063969e018e10b80638e0a018e56780639602018e1668063859e018e225806395e6018e0ea8063807e018e021806380c6178e1ab8ae08a5f150c297cae30a5f1954297c6ff0a5f062c297c17f0a5f2ecc297cad90a5f1324297c32d0a5f1314297c44d0a5f2bcc297c31f0a5f15f4297c1d50a5f013c297c0430a5f152c297c1570a5d126624c854683bf062c0efc20b03bf11ac0efc06f03bf15540efc0b703bf110c0efc1e903bf077c2f1c38d0bc706cc2a3c43109910afe30582bf872e0afe13282bf816e0afe11082bf8aaa0afe2c282bf80de0afe381856082ff150c0bfcae302ff2bfc0bfcadd02ff2bb40bfcacf02ff2c040bfcad902ff0afc0bfc38102ff156c0bfc38902ff14c40bfc2f302ff08340bfc56f02ff13240bfc43102ff10f40bfc17f0a8f06cc2a3cae70a8f0e5c2a3c2650a8f01642a3c64508d5150e56e85438aba150e56e854382c62bb2120c55b004f14c40d9401b804e006e120801b80362c0a22fcaed08bf058c2ae444395da110e1798443848a110e11b85e288431b1c573418f95e6063e017818f804e063e027818f907e151a0bfc17f031f063c0d9432983e20ca605581aa858f1454163c2ab04770a0422f423187c208c618c8af6844308c4110c54315d5004600c80119a7a0042039c5ed00e701cc110ccc704433314110c22104750a0675582818d0e3ab2138cef304e33bd4138c4e715ed006600c819b84e2066e570819b9a2e066e0cd8d1484e309c4140cae50503345c140c6d11a2909c668a82718322345a11dc50904e108ae308822b8cfe2bca0f0c4dd0885019e11b806795fa019e00e806780ce078609681e195fe07861f281e193de078657a81e193da07865c881e1943a078650581e1870a078611d81e1891607862e581e18d06078626f81e188c2078605981e18d7a07860f0822b865208ae2ae822b8b1608ae3d8822b95d208ae164822b960208ae520822a825b04b4140c17505031134140c06705030074140c0b305032bfc140c3e50503122c140c381050310a4140c4dd0503137c140c31105032bf4140c281058f0bd4163c2c708431324210c23708430d4c210c17d0843036c210c56f08431044210cb0108432914210c60108430f54210cae90843093c210c461084310ac210c4210c5b0a24316c6750c5b035408f42e580de19c2140c31105031134140ca6705030bd4140c4c9050308dc140c56f05032c04140c3d508b104b600e812d825a08ee57e823b84760a0657f828187ca0a0624582818502102a096c01d025b2bfc096c3e5025b122c096c679025b1574096cafd025b2bfc096c067025b0074096c0b3025b0f94096c429025b0bd4096c2e5025b08dc096c311025b0e04096c4df025b1374096c48b025b1ec4096c81d025b2ba4096c35f025b18b4096c2bb025b1b0c096cb01025b162c096c445025b2904096c12d0cd72bd4335c3c70cd70dcc335caf30cd708ac335c1790cd7132c335c10b0cd709e41ddc537077714e4058422b95d608ae188822b95fa08ae059822b867a08ae2c2822b8b2e08ae11583bb8cd60eee12283bb80de0eea096caeb025b226c096c9f3025b279c096c387025b04b40dc42e595fe0b9600e82e587ca0b9621482e586220b9624582e595fa0b9605982e580ce0b961728679858e102a172c18b05cb0bd4172c23705cb1574172c7b105cb0914172cae905cb089435f429d83a60a7659581d480cf019c14ecae5053b007414ec0b3053b062c14ec55d053b0bd414ec561053b158c14ecaff053b08dc14ec075053b0f9414ecaf5053b0e0414ec429053b27ac14ec4dd053b0c4414ec29d05cb2bf4172caeb05cb0c04172c2e50cf3078433cc7b10cf3091433cc67915d1078657e81e183c212e2328c09f0a6d129e3f5883685df2914253406795ca019e00e806780ce0bbe17a82ef95fe0bbe1f282ef89160bbe1c082ef88520bbe57e82ef84760bbe14082ef89720bbe1a982ef889a0bbe26482ef81b60bbe2b782ef96020bbe52282ef88e22ba2033cae500cf0074033c2f500cf2bfc033c3e500cf) (q (ReplayFast.packedGroup 6 0xbc4576411d8d5204721e6c3cd15d9107620e8ae68bdb1b0c57343e387c6122a1d9c3b315cd179605986448bc7186457345c98ba6187a2e0c5c915c90aa62d582a886fb0df4576414b82962b8a2ddcaeb0b770b042ddc5350569142674285099d0e14262848e8082a7054c209458f9ce6163e737858f9d12163e742858f9d4a12aa1a4c94f06911226115848989122bd22c6c6a50b1b251c2a7417b82f616360bc84628663062c19842dd83260b722c4c2e715c1161e57685878d56160e57685838fca168a2b5c2890ad710442c54543889a150e4e284c085bb091416ec04309790b4658082d185a20b72297c7ef0b450bbe1778afc89c73684271c2211b450c1e0ca830789c60c1e1838390811f0404047c08f02150f9e57483e7844a0f9a294c5e515d11486270851d889a102a287c4910989142673f85098d220a32255cea109570ae4255c4510955134621e839089570d34255c69709573b441614117889a163206fc11701bd127e15c849f8586127e76884518a2e1146156845185023a6a20ec22904c1101e228858e879316241e4c58707910f3656d83cc87f72b8c1fdc6a10bf50fae01a81aa823b0e2420e40d39602034e566811c8193034c064c0c905d90a667908299852e3d6200bcae1002f093400bc017074d080614c820087d3058c1f4c1690aad0f9e29b828a861b0c3457043999aa60e663738d5085873b4c161c2c30733091c1cc43a3874639a21d6cae3075b1a8c2fd43a98c1a06c21d2c22f04890e8e42f8e66829b241c0a6c911036100b60c0802d832a00b6073802d805a05321d0c91715ed0e7e0b1812c84571a3c115c22b15c10e6679182be872726f431e437d85920bca1bccd5306f335441b9c6e706e707cc575436b8cc22bf21a6cf5f069b0e74291434b9cd20d2e42d8e66868f0aec17a4233846606aa19cc43906731fac15a4329868a155a193c05300590b9e1d582e795c60b9e31c82e78c420b9e4a28554831f2bdc0c7c557031f1abc0c742a9889a102a138cf4d04e309c42dd425984e209667a68326833709c415440bd833602f62f680bc81eb066c07ac5ed04b1004600880f4850b004414240778bda01da137c5ed04dd0b3e2f683a8853717b41d6421983360862039c07305350b362f68508858b09c428e42c384e20b0a10ec19b04390afe7a683a0852f3d341cf424b84e214a2123c2710a410016138800483f717b40fdc19b03f5049e2f681278336049a100c19b1a3d079e0cd8d208033006469c41df95fe077e2dc855a83af02dc1cb41bb8326144a0c7c54f031f10740c7c579031f2444307417f81b61702095c22102570a5c35c411395c6044e128859081b3011c287408795ca021e0388406810b2bf4042c90d010b1ecc042ca4d0589020e37180838db62c12030c06f00c31764030c06107f501f6226807d94520bda036c41100db2914176406387b610a202fca1300bf086c196402d81ce0ce2010caeb0043165c010cb970b31006e00d802187262baa00dc54300372b8c00dcadd00372bb400dc2f30037083400dcae700372b3c00dcb0100372b7400dcaed00370b0400dc23700372b6400dcaff0037126400dc3a300372ba400dc54300372b8c00dc18b0037006c010c389004324fc010c945004310a4010c38100430c44010c531004314cc010c4df00431374010c1b300430084016c421005b0e2c016c251005b07c4016c1ab005b08cc1224021816e00861948021836200861288021822600863a5802180da036200dcaff00372b7400dcaed0037157400dc18b00372b3c00dcb0100370b0400dc23700372b6400dc49900370e8c00dc54300372ecc00dc2bf0037137c00dc4dd0037018c00dc311003710a400dc01b0043082c010c46b004301bc010c021005b1554016c0b7005b0914016c059005b0e34016c399005b0cb4016c34d005b2bcc016caf5005b22ec016c57d005b020c016c085005b021c016c3e7005b0fac016c3e9005b0df4016c12b005b0de4016c247005b01f42b5401b95fe006e56e801b95da006e2ae801b959e006e580801b80c6006e188801b8852006e2a1801b846e006e160801b8316006e15f801b89ba006e26f801b8746006e571801b9766006e56c801b8c8a006e210801b848a006e00d802d95ea00b62ee802d875600b6016805f80b2017e02a805f842e017e010805f80be056e45d815b8be2075a02fc18b00bf2c0402fc2cd00bf0b3c02fc23700bf2ba402fc57d00bf063c02fc49f00bf017c0adc69502b729340adc15b02ff11f40bfca7d02ff144c0bf405f95c2017e02f81bb960606ee01e81d4831f062c0c7c4c9031f0cb40c7c44d031f05fc0c7cae1031f010c0ea402d95ea00b6580802d893200b61c6802d836600b61cc802d899200b6196802d805a063e461818f889a063e2be818f82fe063e041818f810e063e01c818f87ce063e0c781bb87d606ee10081bb86fa06ee23381bb80f60de2041cb0101070e94041c4d10107092c041c56b010712ac041c2e70107091c041c08307cd05fe579817f8d2a05fe41e817f82ae15a200dc18b00372b7400dcaed00372bfc00dcad900372ecc00dcacf00372c0400dc54300370e8c00dcae9003705fc00dc2cf00370b3400dc55d003708dc00dc2c100370afc00dc4dd0037018c00dc6450037091400dc42100370c4400dc4290037) (ReplayFast.packedGroup 6 0xf3c57644a78d56129a1e7c6ab079d120e756848395ea120e05484838682120e25286de804b0c2c012447f87da11fe283847f84aa11fe369847f84d211fe73a847f88b617d20c1c18308ff120c23fc0b108ff071423f44a795ae129a370c2b10dc3016420446df84e2148a1fbcae507ef01ac1fb45f59d1e1452007cae1001f0e9c007c24d001f003c2fac0131605145613f85159d16145611583339d4a0cce0008332880b112c579405380a6101602a82b487ef101457241e78a2a1b42002cf5f000b13b4002c4fd000b141c002c6d3000b39bc002ce85000b3a84002c451000b0ccc002c2b9000b1b0c002c523000b1b04002c247000b3d5c002cf55000b3c8c002c3f7000b079c002c5f5000b3c84002c3ed000b001436fc2550dbf1b4436fc2690dbf0b1c36fc45b05190d361a684788db3142c36446079aa6181e3038d5088c72bcc231ce7f08c7121c23144ab95e612ae73f84ab869612aa231ce8908c51b5e25186d48cc701dc0fe4613813a184e04f82d08a13141c369429f89fa0a7e14f85099bea1426134850983ca13e61f6825488ab01ac2b04305860a184a115c22b0a11080622a820084b3198c12c40bd860a02f622a80bd845602f207ac30501eb115407a41fd88aa07f2005c22b00150a36115828c858b198c162427f845609fa125c663049507ee18281fb88aa07ea257c22b09f1049e22a8127860a049a12ac30504a9004600884af860a12ba1d8c305076300441d846d5860a36aa369c22b1cbd1b463318ece80e701cc69b401980323592366c3051b591b2e1828dae8d9308ac73046c78456398a361c6631da11b063318ed28d0b01cc69a45d1831a072a259caf709672b4c342445d8ba22bb2161c0ab08b906e636781b98d8a06e2138c66304e339e4138ce7504e33a3c138cea304e31464138c00104e30b0c138c27109673b44259c61109651afe57286bf83160c3a35ec2250d6f2b9c35bc0b304891ad61ea84c68d671134263437f86fe2bfa1e2c68f078908561128214883327b420c408d811a1ace04b86b388221ace57e86b381661ace2b686b3820a1ace57986b38d1e171e57b85b5922e162a271c5c70479127e48b83fc89132bdc244cf1f09130d6c19944639cde118e74283338cc60cca163c473058d0cce750849e822b2bac08ac22f022b2bac08ac11508110a161998af281070cf4041c85d0105004600c8011850a0046231801195d600460088489873235aa231c01908c70a14231c01108c707946b4401980e6006669e8018860b138c573422b891208ae579822b84560c161828af4850b358c142420f95c2083e2da820f908a118a0a4caf70293254c0a4404b8ac2012e107804b80960cea039c07308ab33c422ac16519dd0c1622a8305860a2b82255ce89095739bc255cea509573a14255c00109550d361a6852c8d533c44354c3491e251a4673c86919d1a1a4674786919cfe1a463488e728533091c14cc00505333c8c14c430d908e0c32353c84515c11a8e2e986978d9e088a34ac0a90d2b028434ac51f0d2b14b434ac4db0a45198e7668663863e3b2a0f9c5b903e707cc15a440795d2101e5268407827e101e09d84078f66101a316c8c515e514a657e85298f6218b20d2cae9034b14dc2944191832206960d28ae487eb2b8c1fac55507eb198c1fa468f938a1a3e0268af283d7137c0f5468195ce1a0605c8680896739bc259c51709673a2c74f41ed899207b626081ed80fe07b606181ed960607b60f681b2876f12cc1db45bf8b7e10a2074c0e90d6d184e57586139bea184e1cc861287f32b8c1fcc94707f105b6575816d867a05b60b686b88d0f14f421445af80de16be2e985af8b5e13921f5c31107d512c615d84b1858212c62588ae88cff01bc33fc5dd041519e65748679851e19e65aa82888ce314c42144035806a1022335cb010cd702a4335c5310919198e4a48250834f088c0d3c1a70ab1198621881d2894312842e2413382662bf20b6c16d0b490a76215829c8c8b0d64238463585ea168a145c35305171044145462d95fa18b6522862d95a20d4a145cae9051714dc145461b88d6186e19384c8835b186c0d642e982ca0ba617485a28c4f1a9457b4047808e2bca1b6c7b106d9187e0e784cf84e6042a1fcc5dd0aa90c7e18f84ce80eb2b9403ac07507f115b6026810481270e34049c48d0127024c2b640af95ce02be11280af8b5202be06280ae87130e342644169871205a60b48ae28c37002431a443f887e2bda2c0c42b0b0306b42c046198a62135a308ce810c231a4473f45b7835616de1ed8362884b036c21245998622166629e859987160ee629983b98a7a16da0f5c3b903d702fc0f5c3dd03d515ee575857b867a15ee128857b8b4a15ee5d18598856f048415bc2bb056d01862e9806088870754221c29d0887074c221caf308871134221c9170c5d0fae29a86b887cb042c1f2c08f07d50a5e0b4801c804f15ec013c56d004f13ec013420788862b9a03ec07d0a9d079e14b8206803300646a6407380e6079a066cc79019b31ec066c0d7019b033457441a58da2069657081a5834a2b9a0b4c3e515fd05960b2816995c605a6353816982d22bb2307c6030c4d00c629d8030832f29f40cb406180c22b8a306c18b0cc51806551861a85b31fbc16c421184222b922f8c733078d0c5e18b8ae685e3))) (q (ReplayFast.packedGroup 6 0x9fe570827f810611fa065cae90197032c376422b84fe08aa19fc6ab067f1eec2d141d98fce0762041c083067f215419e41d98db6076217cc0b304890846572821195e608460c48211859608420c4caf3031326ec0c442ad95ce0ab60c082ad848a0ab602a81d285570d34580427189b609c60d9827184e2148a133cd5b04cf0a54133c37904cf0cfc36f419f85f2067e0cf826788760e4211dc16305e9079e0b1858c83370ab40cdc2ab03373c8c0cdc19b03cf079c11dc23b04cd168604982b28b1b0b0417a42c586ee2bca022c04515c10afe57e82bf8f620d5a155c2c5057d092e12582be84cf0aac36840198032099a254c019095101ce0398d4a895b01cc6a442198d0a35220fec1fd043107fe0ff86d285730ae436042ad855a1b0a102c2050d8d080e10186c884cf099c36544a9895a1b2a12ec25d0d990cae25486cc81bf2b8c06fc0df028d07b619581ec823f047c576448389062b9a2c1c43f05ed009e0138b0080d701ac57244a389462ba2049c093160115a62c68af68537028c14d422d845a2b9a229c45315cd0db61b68aec8a37160c576451988a62b9a0c1c18315d10ba621182e8886710cc573414182822b8a245c169091507a66a981e983d23542286c6bd15cd131e74684c78d223a02253c6fb094f07a42b1425b84b61b52227c44f15cd114628c86c08667143436342c79d0a0cca138c34104e10a662288299858e0a62167c7ef106d0a6e05484a6803f0b3c00fc01f0535129e0c0829c85cb1ccc2534297866a2bca00ecae5003b0a5c00ec01d05cb2e44172c9ed05cb0b941c344bf95fa12fe4dc863c875f14f425f4281875e131a116c181045b08b412240018a360006000828185023a8a28acaf70a2b256428ac8b70625141e38685078e12141e57085078792106a267cd3d099f35a4267cae5099f2ba4267cdcf099f06dc267c0d7099f17fc231448998f212263198c7a85331b0c14cc6d105310e4e1c98afc890702cc241c1930907010c241c1d50907133c35b40059ad200165728005852a001223fcae508ff167423fcb7b0b410236575808d95d20236112808c842306e4108418983122bca22acaeb08ab37d422ac60708ab13f423f444f83160c5a10ac21515cd0bee57382fb833e0bee26e8396829b2bf40a6c1b1029b0534227421d83fa0876283821d843a0bee36982fb87da0bee73a8482824f2b94093c19d08a9026e755809b8136122204ec12704d1011602282fa8133026404ec09d028d129622684a58d1e187a1d7c21b0b29096675682598a36096625282598a46096657a82598d160962100c3af0401105621e8306831323140c4c4150313062427dc56909f72ddc2a5433593860cd2084cafd02131ec408444a3832a128e26b84a38856128e27d823c881b128c35b427795fa09de3d8827784ee10363f2840d86ce1032285c3b70a17245c14244899d2a09c208fcae7023f098c08fc4390b45022e6fa808b8d0a022e6a4808b81ae022e649808b84de022e663808b875e022e100808b9a62022e6a2808b9ac2022e575808b8732022e6ad808b84ba022e366808b9b82022e277808b8a02022e285808b8d92022e00c808b84ce022e365808b9b8a022e279808b8a06022e286808b8d8e022e579808b8d22022e73f808b8022022e27b808b895e022e73c808b8a22022e57b808b86b6022e78f808b860a022e231808b8a0e022e36d808b8da6022e2d2808b9cea022e08f808b9d12022e06a808b9d4a022e083808b8002022e04584898912145673386288947112c251c04d0c3d120e251851488c72bcc231cdf508c71a14231cd4908c70064231caeb08c70e64231cd5f08c7099c231c6cb08c73714231c4f308c7140c231c50d08c71b1c231c26f08c70ebc231c20108c734c4231cd4508c7356c231c25d08c71b34231cdc108c713bc231c50108c7142c231c6c908c71a44231c01108c713dc231c4af08c739fc231c52508c70c14231c50708c71b4c231ce7508c71454231ce8908c7116c231cea508c709a4231c00108c70954231c3ed08c70874231c1fd08c701dc231ccad08c732ac231c65f08c7196c2314231889608c602682318c3a08c613981cc81ff08c407f43e78fde0f9e57e83e78f620f9e13183e78b560f9e29483e786ce0c0a08dc1070237042c08dc3b70237070c2b5408d95d60236204808d8566023608d808d811a0f9a12cc48304b309640d945d18ba22b821b4cafd06d310441b4c27506d30da42c545838f62160a2e8c04d0ba3013c2e8c68f0ba3177c57945778cc608722b9cd5b0ae71b5c6de44a38dd6116a035c06b0319127e29d8692831b2b940c6c18d0ac10f7e02185d086cf05941b3c1630b450d5e24f8afc80d31874034c0cb00d10a1e752848883070a1c0c1cb530511001625180058daa00166de8004827308c40c14109948a04ca07fcae101ff05a407fc3e101ff0f6c07fc3df01ff0c6c07fc18301ff0d5c07fcaf501ff14dc07fc6ad01ff20f407fc10b01ff15cc07fc04f01ff0d9c07fc10901ff04e407fc54d01ff03fc582418382d215da068c043030500fe01f80d181a2042a0a4c1490625000e345800380061aa2335c0a10cd51bb611486788dd7095413446e988560752141c20105070ebc141c2830dd3331c371c65700ed145e28b86c28dbf07f410e45f582ca17d6355855c879f) (q (ReplayFast.packedGroup 6 0x22e059808b8d3e022e0ca808b8322022e2f6808b871a022e04580df9032037e396809995c202660308099865a0266264809995e60266154809981fe0e02045cae701172bfc045c0090117062c045cae50117064c045cae1011702cc045c16501170184045c19101170db4045c5590117088c045c1a701171b74045c6db0117022c04cc5ab0133137c04cc24f0133023c04cc06901330f6c1ca408f95c2023e0b2808f80c2023e34f808f8d4a023e0c8808f95e6023e2eb808f81fe023e08d808f828e023e328842881172b9c045c18b01172b94045c55b0117176c045c5310117199419e406b95ce01ae0c5806b95ca01ae0c9806b95c201ae059806b80c201ae0c8806b8e6601ae2e0806b86da01ae2ac806b844601ae57a806b8dba01ae2e5806b87c201ae0a5806b883201ae214806b8b5601ae26f806b849e01ae04f806b937201ae29b811a80132b9c004caff001302cc004c5ed001338b4004cc9300130c5c004c24500131464004c5ab00131374004c221001301ac004c08f00130024045c51b0117022c04cc7eb01330d6c04cc59b0133144c04ccaf301330c6c04cc39301331cc404cc72d01333c7c04ccf5f01333df404ccf8d01330af404ccdb5013310a404cc3110133111404cc58501330e2c04cc6b90133026406fc31f01bf1be406fc6fb01bf1bd406fc9c301bf159c06fcae101bf0f2c06fc31301bf162c06fc83b01bf034406fc67501bf2adc06fcaf501bf1a5406fc0db01bf331c267408b9602022e04580df871a037e0b480df8636037e16284c48133161404cc6b901331be404cc6f50669022e580808b8ce2022e0d9808b8856022e21881d28013023c004c06b00132b9c004caff00130c5c004c4dd001316ac004c0b300130914004c16500131a7c004c08b00132064004c72d00130b74004c23100130aa4004c17d00132b84004caf30013074c004c061001310ac004c009013316fc04cc1b901fd022e356808b8d3e022e352808b82ca022e573808b95fe022e059808b8bda022e18b808b89ba022e047808b89b6022e7af808b80d6022e7be808b9c5a022e7c6808b857a022e1b6808b9b9e022e04c808b8fd6022e06f808b8a3e022e296808b8a46022e573808b95fe022e18b808b8b56022e059808b82ca022e206808b95e6022e1c9808b8906022e570808b80c2022e122808b897a022e027808b8fd6022e356808b8d3e022e352808b8442022e28c808b811604c64e181318d7204c63418131952a04c6188813195ea04c62eb8131837204c62148131907a04c607f8131827204c61cd8131955e04c609881d881172b9c045c0b301171034045caf30117120c045cae101170914045c4bd011734f4045c22101170c5c045c4df01171464045c1b701170504045cd690117022c0bcc63b15e9022e573808b8166022e6da808b87c2022a0a0c14102f30c640d1409980d602661b680998d5a026634f80998d4a02660b28099811e0266573809995fe026618b809989be026626e80998b56026605980998bda02665808099871a026606f8099884602664048099804e02661a98099813205e620881798cd6069206fcae701bf2bfc06fc0b301bf091406fc22101bf0c5c06fc4dd01bf146406fc5ed01bf120c06fc40d01bf2b8406fc38d01bf131406fc31f01bf037c0bcc44d0991037e25e80df95e6037e0d180df8996037e13f80df82f2037e41e80df81be2bd20d1c141034712f40d1c62f15e9023e035808f95ce023e57f808f862e023e26f808f89ba023e2d5808f8166023e122808f8bda023e399808f84ee023e04781a38806068e2cd81a38fd6068e21181a39602068e0d182118d1e08461b48211826e10a20d1cb010347162c0d1c41103470d3409bc531026f14cc0d2408f95ce023e57f808f8166023e28c808f848a023e18b808f8b56023e399808f82ca023e0478137894a04de12f8137901204de09b81a3897e068e57381a38166068e12281a38442068e20681a38906068e57981a395c2068e16581a380c2068e19e81a3870e068e35c81a38b3a068e0d181b8826f2b9c09bcaff026f02cc09bc317026f137409bc5ed026f2c0409bc245026f088409bc5ab026f146409bc40d026f120c09bcaf3026f2b8409bc2cb026f018409bc0df026f2bd409bc9ef026f178410840df87c2037e34180df8ce2037e17186b880d72b9c035caff00d70c5c035c4dd00d702cc035c5ed00d701ac06fc12701bf158c06fc56101bf130c06fcae101bf0cec06fcaf501bf0c7c06fc07501bf04dc06fc42901bf0d6406fc42b088501d657f807480d72b94035cae700d72bfc035c31700d71374035c08f00d7100c035c4c300d701ac06fcaf501bf2b8406fc8c101bf110c06fc42b01bf0d64214408f95ce023e57f808f8166023e122808f8442023e18b808f89be023e0b2808f8d4a023e0a0808f95ea023e460808f8a96023e04780df8b7a037e1ed80df8852037e06f85988a97010c2e843f7871a13121c8caf30723112c17b435d863e0f2a1a6c58b069b1044246407595ce01d6059807595ca01d60c58075848a01d617d80758bda01d61fb807588da01d6289807580ea0d36570834d86760d36250834d897a0d36579834d95ea0d3618f834d889a18ba176c35905db0d74176427f808609fe265827f8d4e09fe572827f809e09fe021827f8a96) (ReplayFast.packedGroup 6 0xe7c035c223011d019e573806795fe019e03180678316019e57280678012019e0b180678166019e0c9806795c2019e03080678322019e1818067803a019e1cf806785ea019e11180678b3e019e40e8067904a019e36e80678dca019e03480678b56019a034c09f0701019e05980678816019e28e80678bae019e579806788ca019e074861c803b2b9c00ec18b003b2b9400ec163003b02cc00ec193003b2b8400ec061003b064400ec3c1003b1ccc00ecaf5003b088c00ec3e1003b172c00ec01d00cf16ac033c4bf00cf05f4033c06700d32c04034c7b10115018e573806395fe018e0598063848a018e1108063862e018e26f806389ba018e2d580638012018e0b180638606018e034806380d6018e57480638f62018e3f280638a52018e1b580638552018e0be80639602018e06d806380c601d6156809880d70024035c07500d701ac06fc06901bf2b9c06fcaff01bf0c5c06fc5ab01bf02cc06fc24501bf058c06fc30301bf0e7c06fc2f501bf0d7c06fc42301bf09b406fcb0101bf042c06fc61d01bf010c06fcaf301bf2b8406fc31b01bf0e4c06fc42901bf0c4406fc12b01bf1b3c19a4075801201d6035807595ce01d657f8075816601d628c807580d201d61228075844201d618b80758b5601d60b18075860601d62528075880601d612f8075885201d64068075862201d62c28075886a01d63728075847601d61af8075897a01d616e807580ce01d60698075809a01d657080758d9e0a5a035cae700d702cc035c24500d7058c035c30300d701d4035c4c300d712f4035caf500d7056c2a5406995ce01a657f8069816601a61228069844201a618b806989be01a626e80698b5601a60b18069860601a640f8069902a01a612f8069855201a60be806980d201ae574806b8a5201ae580806b81b601ae031806b855a01aa031c9bf00c71a3c031c3eb00c7018c2de40db95ca036e18080db8ac6036e02c806a80d30bd4034c26b03a5002657380098166002657f8009801201a62738069860601a648b806982ca01a657980698a3601a62b6806995d201a62f6806980d2036e0ca80db8d76036e02680db8702036e21480db89be036e29b80db8a72036e21580db886e0732034cae700d302cc034c51b00d32ba4034c04d00d30914034c27303a90026573800995fe0026004806995d201a63d880698fca01a611f806980d2036e0c580db8302036e0ca80db95ca023e399808f8f62023e035808f9602023e522808f822e023e264808f8802023e305808f8b560d4a035c38d00d71264035c4c900d706cc035c2a900d714c42ad40698f6201a65738069816601a618b806984be01a62d5806989ba01a615480698a5201a60e58069855a01a658080698d1e01a61c684c880132b9c004c00900d3062c034cae500d301ac034c51b00d3023c034c73300d30654034caff00d302cc034c5ed00d30264034cb0100d31fac034c5a300d301a406dc09f01b70e0406dc42901b716ac06dc4df01b7093c06dc44501b7010406dc4c901b7113406dc1c901b7071406dc58b01b702c406dc41101b714e406dc537051101060bf804181b6010625a80418856010602080df81ca0a2204fc169013f0c6c1c8406995ce01a60c5806995ca01a63998069832a01a6059806995fe01a604f806995e601a6026806980d2037e22580df865a037e02080df87b616fa04fcae7013f2bfc04fc18b013f2b9404fc193013f2b8404fc0b3013f018404fc5ed013f065404fc733013f026404fcb01013f1fac04fc191013f0c6c04fc381013f10a404fc5ab013f137c04fc24f013f0c4404fc445013f0e4c04fc09f01bf03fc06fc4c901bf086c06fc44901bf04c406fc95b01bd04c657281318b3e04c619a833c81ff113407fc1c901ff071407fc3bb0235037e18f80df9602037e57080df8436037e06d80df896a037e22c80df8892037e02080df94ce037e52180df929a037e4ac80df8996037e31c80df9086037e28381b0813f2b9c04fcaff013f0e0404fc4df013f10a404fc18b013f2b9404fc733013f02cc04fc0df013f051c04fc4c9013f027c07fc1c907c9026624c8099871a02660d98099865a02663338670811f2b9c047caff011f02cc047c5ed011f166c047c7eb011f108c047cb01011f2b9c047c195011f022c047c169011f100c047c54f011f0c7c1fb408b8702022e214808b849e022e29884a280d70024035caff00d70594035c6a500d71a7c035c06b0117022c047cb01011f023c04cc81901332bfc04ccae7013302cc04cc1910133064c04cc18b01332b9404ccae10133018404cc72d013303fc04cc0df013103fe1ed80ff80d203fe07f8af281bf2b9c06fc19501bf2bfc06fc0b301bf17b406fc38101bf051c06fc42901bf137c06fc24f01bf0f9c06fc09f01bf036c06fc17f01bf14dc2f3408f95ce023e57f808f8012023e0c5808f95ca023e0c9808f95c2023e059808f82ca023e030808f8d4a023e0c8808f86da023e2ac808f834e023e36e808f8db6023e04780df80d2037e1ed80df828e037e04f8428811f2b9c047caff011f062c047cae5011f064c047cae1011f02cc047c165011f0184047c69f011f0644047caf3011f03fc047c381011f16ac047c4df011f093c047408b95fe022e004808b82ca022e352808b80d6022e573808b8316022e572808b8326))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba4016c91d005b2bfc016c4dd005b0aa4016c553005b00b4020c5bf008310ac0e9402d8f7600b62d5802d923a00b6154802d89ba00b6574802d86ae00b6579802d805a010639980418f760106355804195d2010641b80418b720a72016c64515c90076573801d95d20076030801d95d60076112801d805a0076062801c805b2b9c016caff005b137c00ecae9003b2b9c00ec061003b2bac00ec225003b010400ec01d005b0024016c02d00c7108c031c2bb067d018600e8061801201863558061923a018657f806180d201865738061808201860c5806195ca018600480618d5601863dd8061803a01860ca806195fe01862d58061885a018648e806182fa018612b8061855201860c9806195c201860c0806183220186574806180c60186211806185d2018619f806180c2019e09680678262019e5798067809a019e0358067813e16fa031c23b00c71234031c7eb067d010657480418082018e2868aea80830c5c020cae900830024020c7bb00832b9c020caff008316ac020c42d00832474020c2a900831374020c6ab00831adc020c1cb0083074c020c0fb008310ac020c26b008318d4020c7eb0cd50076004801d8d56007648e801d95fe0076201842880130074004c16300132bb4004c16500132b9c004caff001302cc004c00900832bac020c22d0083018c020c1950083019c020c04100eb245c03acaf300eb112c03ac075011b0854046cae9011b1ec4046c11f011b2c041e1407595fe01d60048075803a01d60b1807580c601d60208075922e01d65798075889601d6573807589ce01d605980758ada01d6026807595da01d60ca807595d601d6116807589be01d6127807580ea02363d8808d85d202361b3808d87ce023613d85a080eb2bac03acae900eb14dc03ac3af0399010657f80418012010600e804182ca01060b1804180c60106576804195ce01060ca8041816601065758041845a0106020807585be01d610a8075845e01d657480758f6201d6174807586ce01d608f807584f601d65808075812601d626985b680832bfc020c00900830074020c1650083058c020c0630083019c020caed00832b9c020c195008302cc020caeb008308b4020c5ab0083010403ac7b100eb01d4046c2e9011b0d9c046c353011b2c04046c27b011b0e34036404195ce0106127804195fe01060ca804182ca0106059804195d60106116804195d201060468041888a010629d80418082023e2a384d6811b2bfc046c09f085101ae21580b0805b2b9c016c2b5005b0acc016c02d00d7138c035c1c50991019e57380678316019e572806795da019e5758067879a019e39980678f62019e2cd806795d2019e2118067844a019e10a80678b56019e26f8067811a019e29d806780ce01ae2f484d680c70074031c16300c72bb4031cae700c72bfc031c0b300c70024031caeb00c708b4031c31700c7114c031c4dd00c72ba4031c7b100c70ba4031c36700c71fbc031c27b00c7018c035c91700d7144c57940638b56018e1a980638822123201fc68f039500762ae801d95ce0076059801d86060076004801d95d6007657f801d803a00fe01f80638322018e0c980638316018e0ca806380c601ae570806b95ca01ae1cf806b80c201ae111806b868e01ae574806a80eb16ac294406b845a023a01fcaeb007f2b9c01fc0b3007f0c5c01fc453007f16ac01fcae9007f14a401fc1e71601007657f801d80120076575801d95ce0076059801d8606007600e803f80c600fe0c5803f95ca00fe0ca803f845a00fe035803f807e01d60478ae880931ec4024c5ab00930aa4024c52900e900fe573803f832a00fe059803f860600fe57f803f801200fe575803f845a00fe01f8049844a012610a804989be012604c804980ce012608580498392012602480db8386036e26480db851e036e0c180db85a6036e16a80db89aa036e0bf80db83da19a204ccae70133002404ccaeb0133085404cc5ab0133089404cc0b3013308b404cc7b101330f9c04cc51d00eb0f0c580406b95ce01ae00e806b95fe01ae059806b801201ae575806b860601ae031806b832a01ae116806b80d601d657480758f6201d61b28075847e01d61bd807588ba01d62118075896e01d60498075822a01d60d5807589be156a035cae700d7062c035cae500d702cc035c19300d72b84035c06100d70644035c22300d71564035c19500d72bac035c22d00d70894035c21500d716ac035c4df00d7019c035c10b00d70724035c1c300d71324035c38d00d72c04035c52900d7046c035c18300d705d4035c4d500d705fc035c42f055d019e29b80678d761a1a031cae700c7062c031c0b300c7064c031cae100c70654031c19100c71704031caf500c70f84031c5cb00c710a4031c5ab00c7137c031c24f00c714d4031c53d00c714ec031cb0100c714a4031cae900c714dc031c42b00c70f1408d401d95ce0076059801d8606007657f801d80120076575801d845a007618b801d88a600762d5801d89ba0076574801d8f6200761b5801d8a520076154801d9602007600e8063871a132200ec68f03950026004801d95da00760b1855c80132b9c004c0b300132bfc004c009003b058c00ec303003b018c00ec191003b064c00ec18b003b060400ec195003b2b8400ecae5003b018400ec067003b2ba400ec01d00d7) (q (ReplayFast.packedGroup 6 0x6bc04ec38f013b110404ecaf5013b3ab404ecf5f013b131404ec271013b124c04ec1ff013b003c04e41c395c6070e1d581c38c1e15520d1cae703472ba40d1c00903472b8c0d1c945034706e40d1c1a303872bac0e1c51903870aec0e1c225038702dc0e1c0b9038700c40e1cae1038710240e1c5d30387048420b41a38012068e57181a3928a068e57381a395d2068e57e81a38346070e1a181c38c46070e12281c3816e070e05c81c38c82105a0dccae703732ba40dcc1b9038706640e1c533038713fc0e1c2c308dd06e60b48384834705a40d1c3110709066e0b4819b86220e12033c00900cf2b8c033cae700cf109c033caeb00cf2bfc033c68100cf0e5c033c43300cf2b84033c0b700cf1794033c0bf00cf174c033c16900cf2514033c93f00cf105c033c62100cf07c4033c1ab00cf019c0cdc34303370c441b0406780ce2bfa0ccc2c9026d05fe575817f8cae05fe1cc817e82272b8c089c1b1022724fc089418395e6060e73f81838746163a06fc2cd01bf080406fc4ad01bf357c06fc32b01bf34c406fcd4501bf356c06fc6d701bf370c06fc4ef01bf13c406fcdcd01bf36fc06fc25501bf035c06f417f9bea05fe166817f840205fe256817f80d605fe6af817f865605fe6e3817f9a6205fe6a2817f9ab605fe36b817f9b8605fe27a817f8a0605fe199817f876205fe282817f895e05fe6de817f89e205fe280817f8db205fe73c817f8a2205fe092817f95d205fe6e7817f81ae05fe182817f80ee08720bec49909ad05e657e8179949a05e6485855e82eb17f41d4412d95a20b3a095c12b025905ce24884c882df05bc5714171893e2baa0b7c2510651058e0908caa82971a8c572414789fa051e14f81479bee051e37186de82630c24098414195c205062e48554827318fc575413184262b92097c69715c902be57980af824602ba096c37309b104ae37381ee824f166c093cb9b05b5049673c84c681a705cc069c16f01a705c4069c0d315f9047e579811f918a02ba08dc42302371fbc08dc7eb0237076c57440838dba020e57980838106046e2eb80ae822f0c7c08bc8c509810456146829882170344570410995fe042629883b481ff19ac07fc43d0dd103f62ea80fd928e14fa075ceab08a103a62c081d281bf15dc1f640db81fa0c8a039c22b00e503162d980c58b9e031646381d0804b2b84012c199004902c60ab80af89f62bca004c00915ed027e052830e81332b440844097871a131204acadb07f9023e15582bc811b1a5415e408b88f20af203cc51f05790016752800480eb17b403ac42b00eb19840d9400d83a600360e5800d80f20032039cea100c501ae6af801880d334c403940678a660d8a004c00900cf2bf4033cadd08bd018e239819a80c31b84246400980122bf2024c49715cd01061148370805b011457a401d812a007604b82d080132bfc004c01d00130024016c91d005b00b4020c0690083117c020c01d00830024020c91d025d00b62fa8008803b00b400ecaeb003b002400ec01d00831ecc020cae700832bfc020c5ab00831374020c42d00830bbc020cb01008314d4020c04100930b04024c2f500931234024c6e100930494116404195ce010657f80418012010600e80418f6601060168041923a01062d58041885a0106177804195d6010658080418082012629a804989be012657680498092018657a80618b460186580806195ce0186211806185a2018608a806187e60fc2024caff00930024024c01d009316ac024c02d00932bac024c2ef00932c04024c3e106fd01060b280418d560bc2016c009005b2bfc016c5f5005b00b4020c04900832474034402d801200b600e802d8f6600b6020802d8bea00b6016845e80930024024c01d00931ecc024c5870093058c024c01d00932b9c024caff00930024024c5ab00930bbc024cb0100931ecc024c91d00930aa4024c4dd00930104024c5f500931574024c02d00932b9c024c389009302cc156404195ca0106227804195ca0106573804195fe0106093804195c201060c580418ac601060048041803a01063d980418986010648e80418b56010626e8041855201061778041960201060208049809201862648061871a018602c85ea80932bd4024c3310a9101060048041803a010648e804195ce010657f804189ba01065728041831601062b180418aba010602080498092018602c82f880832b94020c7b3008316ac020c5cd00832bcc020c91d00830aa4198402d8e66170a00ec01d005b2bb4016c1630ab90076574801d8012007657f801d95ce00763dd801d803a00b6016804195d6010629e80418a7601060208061832a018603080638846018e15d833e80c32ba4030c42b00c32b9c030c22500c308f4030c4e300c310b4030c5ab015d01062868ae8805b0024016c6ab005b2b9c016c02d00830184020caff00830074020c04100c72474034406195ce018657f80618012018600e8061805a01860208061831601860c9806195c201860c880618b82018657a85ca80830654020c7bb00832ba4020c91d008316ac020c24f00830aa4020c4b90083154c020c42d00830104030c5bf00c310ac030c28900c303ac1df40418316010657280418d5601063998041879e01061728041906e01065808041846e022a016c317005b0074016c009005b1eec016cae7005b) (ReplayFast.packedGroup 6 0x12657e80498f620126574804980120126571804995ce012640f8049901a012640e8049904201260338049832201260c58049830201260c98049832a0126572804995c201262e98049834e01262ac804995fe0126043804981a60126024809d8b560276127809d89be027604e813782d204de4a28137927e04de4a38137885204de57a8137888a04de1e38137863e04de5798137922e04de1898137826a04de20b81378c0604de0a48137960204de338817c826b2bf409ac66f026b106c09ac119026b04d409bc1b1026f175c09bc1590b150276571809d8aaa02761ff809d8c2e027609b809d813a054619d8151863e063a09bc62b026f1f4c09bc343026f025c09bc31f0a9d0126573804980120126571804985be01260248137870204de30581378ab604de575813782d204de3118137888a04de3158137863e153a069c82101a72034069c81f01a72b9c069c00901a72bf4069c06701a70654069c18b01a72b94069c81d01a72b8c069c60d01a7064c069cae101a7174c069c19101a71564069c08701a72bfc069c7b101a72ba4069c9ed01a704ac069c15101a71554069c3ff01a7185c069c13701a70124069caeb01a70e1c069c7d301a7034c2ad413795ca04de57181378ba604de0c8813795fa04de2d58137849e04de26f8137813a04de3158137826e0b9a0a8c06702a320740a8c00902a32b8c0a8cae702a3062c0a8cae502a318340a8c82102a320340a8c81f02a32bf40a8c19302a32b840a8c5d302a3021c0a8caff02a31ec40a8cae902a305a40a8c93f02a306640a8c66f02a318e40a8c19b02a316ac0a8c24f02a305440cbc311085105460ca8151832205460c581518ab20546572815193da0546095815195fe05460a881978b76065e214819781a60e1a0a8cafd02a3065c0a840d383f2034e30c80d283372bfc0cdcae703370d840cdc2df03370c443114199801206665718199928a06665738199832a06660c881998316066657281998326066657081998ba606662ac81998c1a06664f681998256066657f819983360666131819989be06620cdc1690337093c1c041998012066620b819995fa0666571819984c606662d58199813a066631581998bde04de1c38137949204de4dc858a813b0adc57540878bca021e12b808782d20e02033cafd00cf1ec4033c81f00cf2034033c82100cf019c043c087013b02dc04ec009013b027409bc555026f01bc2b0409d95fe0276573809d817e027605b809d95fa0276004809d95c602760b4809d928a02762b0809d83320276037809d882e027604e8137835e04de0cd8342810f2b9c043c067010f2b94043cafd010f1eec043c7b1010f2ba4043c009010f2b8c043c81f010f2084043c245010f123c043c5ed010f1464043c1c5010f16ac043caeb010f2bfc043c2fb010f137c043c1c3010f162c043c137010f1584043c947010f06e4043c06f010f2bd4043cb01010f021c0e4ca430b11070e57281c3889a070e18081c38c36074a09bcae9026f2bf409bc58b026f104409bc1c3026f2c0409bc2c9026f04dc24641c395ce070e2b081c380de070e00481c395c6070e2aa81c3816e070e12281c38a32070e0e281c395d6070e0e181c995c207262a081c995ea07260ad856883332ba40ccc381033310a40ccc4df033313740ccc359033314cc0ccc199039310ac0e4c4ff0393032c0d541af95d206be00481af95c606be57581af857606be09081a38062102204ec2530701019e57e80679042019e4068067903e019e3d880678f76019e57e806795d2019e033809d95ce027657f809d89ba027626f809d9b9e02767be809d9f1a02760d1809d8bca0276122809d8bda027604e81af835e071648b81c5876e071618181c595e6071625d856c835f153c07ac31f01eb144c07ac62d012d02766da809d9a7a02760db809d84320276004809d998a0276649809d81ae0276137809d84020276698809d9a8a02766b0809d803202766e2809d89e60276573809d8bca027628c809d9bea0276281809d95d602761cc809d9ab6027612e809d9b820276277809d8a020276102809d80220276153809d80160276571809d8cae027603b809d8dbe02761f6809d84b602766de809d89da027627e809d8406027673c809d8a2202762f6809d848a0276580809d80f202761ad809d8a5a027604e80f580de03d62e980f58bba03d657080f595ea03d675680f5808603d627280f595e603d678f80f5922e03d622080f586ba03d625e80f583aa03d67af80f5898a03d619d80f588d203d60af80f582ce03d60d780f584e203d624980f5842e03d60ff80f5801e03d66b480f4813b01e404ec52d013b2c0404ec35b013b36d404ecd3d013b06dc04ec219013b002404eccc5013b324c04ec0d7013b09bc04ec201013b34c404ecd45013b358404ec019013b371404ec4f3013b2b9c04ec519013b37d404ec503013b356c04ec25d013b370404ec4ef013b140404ec205013b004404ec2a7013b002c04ecae3013b2bac04ec657013b01dc04ec6df013b0fb404ec25b013b36f404ec4ed013b13f404ec203013b39e404ec511013b17b404ec245013b155c04ec6af013b0eac04ec62b013b070c04ecae1013b010c04ecf1f013b153c04ec31f013b06ec04ec075013b12f404ec1d5013b2bcc04ec0a5013b057c04ec167013b))) (q (ReplayFast.packedGroup 6 0x1627780058a02001636c8005824a00160008005800a04de3028137864a04de0d88137948604de2c581378b2a04de226813793861ad2002c10d000b079c002cae3000b2b84002c5d3000b105c002cf1f000b34f4002c72d000b1cc4002c733000b1924002c3c9000b04dc002c487000b106c002ce73000b1c2c002c6cf000b3a24002414f95ba053e3eb814f8fd60d0a091c73302472b9c091c513024739fc091caf30247043c091c4dd024734f4091c1ff024716ac091c52902472ba4091c1b702470864091cdcf02473df4091c1e702470434091caf702470024091c3f902473ab4091caf502473314091cae3024736d4091c01102472bf4091cadd02473d7c091c72d02471cc4091caeb024737d4091c3990247195c091c7eb024713dc091cd5f024701ac091c2cd02473714091c201024713cc091cd310247140c091cd450247002c091cd5b02470974091cdc1024713bc091c50102470814091c5250247036c091c07502470d04091c52702473e34091c08d0247048c0a7c591029f052420b41239cfe048e579812383ce048e086812395ee048e004812387f2048e57a8123821e048e2d581239d5a048e571812386b6048e57e812395ba048e78f812383fe048e39681238e62048e32781238c96048e32981238c0a048e24381239cee048e74681239d46048e22881238496048e7918123848e048e28b81239d3e048e74481239ce6048e36c81239c5a048e024852081b72bac06dc51501b7002406dcae301b70c8406dcae701b72bdc06dc0b901b7179406dcae101b7251406dc14901b7188406dc41701b7050c06dca4301b7254c06dc12301b7192c06dc65301b70f4c06dc3d701b7162c06dc57101b7065c06dc86301b50526004814995c6052657381498ba6052637b81498ce6052657081498b4a05260c98149817205261108244821f079c087c10d021f0024087cae3021f1a04087cae1021f174c087c1d90aa90436573810d95fe043605b810d95ee043657e810d95ba04360ff810d8e6604360a4810d863e0436117810d889a0436086810f9602043e087814f8a1e053e0be825e821b04340a7c009029f2b8c0a7c5ab029f2bdc0a7cafd029f2b740a7c1ff029f079c0a7c321029f053c0e2c169038b183c0e2c1e515c1053e086814f8b560e020a4c10d02932bfc0a4caf702932bf40a4cadd029307fc0a4c1e70293153c245410d801204360f3810d95ee043657e810d95ba04360ff810d8e66043608681498a3a05265738149845e0526240814995c2052657181498c0605262758352821b2bfc086cae7021b02dc086cafd021b07fc086c1e7021b1ccc086c7b1021b201c086cae9021b0024086cae3021b088c086c10f021b0524086c10d029f05a40a7c66f029f188c0a7c31108510436087810d9602043657e810d8f620436574810d900e0436573810d95ee043656e810d83fe04360f3810d829e04320a4caf702932b740a4c00902932b8c0a4cb0102930c840a4c0b7029307a40a4c2450293064c0a4cae10293185c0a4c603029318e40a4c149038b0c940e2ca43038b0c7c0e2c595038b162c0e2c21b0d65043e05b810f95ce043e57f810f95fa043e3d8810f95d2043e111810f8012043e571810f900e043e57b810f95ba043e0ff810f83ce043e399810f83da043e18f810f8a9e043e0b4810f8cde043e24c810f8852043e188810f8a62043e311810f83d206ca086c575021b153c086c009021b02dc086caf7021b17e4086c1c5021b043c086c6af021b0434118cae104631bdc118c19304631694118c2250489053e399814f95ee053e0f3814f95fa053e56e814f83fe053e2a7814f863e053e004814f95c6053e3d8814f95d2053e403814f95ce053e05b814f8c2e053e0a7823195c208c62408231832608c60dd823181a208c62268231848a08c657982318b1608c61108231844a08c62878231960208c61c982318c0208c62c282318d7208c637a82318df2159a117c31f098108b6264822d884a10a2113c5ab06a5088e0c08223844e091210ec7b10a5d085607786e884272b8c109c5dd042107fe57381ff83fe084e57e82138e66084e0dd821395c2084e225821383ce084e2608213863e084e1b7821395ea084e57b82138bb2084e56e82138012084657b821195c608464a3818e83ff2bcc0ffcaf703ff245c57e41ef8f762bf202bc02900af015c0ea41ed8e6607b60f6809683cf079c57b41ed887a13820f4cae703d313740f4c19504c1079e35281e795c600220b1c1631959079657381e58bca07960c9839683b305a41c041d195da074657e81d195ba2bda0e4c52b160107164a981c592de1a720e1c06f0387174c2b041b986f206e60f48ae483372bf40cdcb010337050c0cdc9070337254c0cdc41f0337290c0cdc3d7033728342ca40ab95ce02ae05583a4833310c435f40af866e02ba071c0e30333094c33c41978b6616b20a8c26f02a308040a8cd3102a335140a8cd5b02a30a540a8c1e502a31b7c0a8c6e315d505062808141854205066fa814189da05060f28572827339dc09cce6f02733a34163413795c604de326832e81a73a2c069ce8901a7184473740bf82d210a204ecaf7013b251404ecaf7013b243c21f409b87b2026a043c423010f02fc043c2c3010f0ee409c404980922bda033cae300cf02dc033c0b90281) (q (ReplayFast.packedGroup 6 0x25457e416395be0afa093c12715d9026604c8afc829f16ac305414d8ce22bfa0a4c26f050504de3d88afc82532e8457e41238012048e57181238d02048e33e812395c2048e05b812383861552090c44d066100fe226803e823327142da410f881604362738af682172b94085c1a10a89042657b8109922e160a07ac44d01eb0dac07ac9170809037626480db84361182068c0ef039502ae57680ab85920bca03cc1ef0705016e57e805b95ba2bda01bcae7006f08942f14035806e00d202bcadd15ed00be21e81ac80331264120400b800a002e0058019906e006657e801995ba2bda005c4230017002c00ccae300332bfc00ccaf700330fe400ccaf5003300bc00cc681003100be57f802f884600be02b802f801600be573802f95ee00be40b802f8b5600be26e802f89be00be017805b82d2016e214805b8b72016e1dc805b84f6016e0d2805b95d2016e208805b885a016e215805b8a6e016e099805b86a6016e147805b95e6016e1db805b84a615b2017cae7005f1374017caf7005f0fe4017caf5005f2b8c017c817005f2bf4017c555005f1794017c06f005f174c017cae1005f010c017c193005f00bc02dc5af00b7091402dcaf300b710e402dc05b00f3245c03ccb0100f303d42a7405795fa015e002805785b6015e56e8af680330c54321400b800a002e11d800b83a20b6a002cafd000b002c002c7b1000b2ba4002c807000b2b9c002c1e7000b0434002caf7000b0024002c3f9000b2bd4002cae3000b001400ccb0100331ccc00cc01900af05a402bc94500af24fc02bcaff00af10a402bc49900af14c402bc53500af14cc02bc4d700af034402bcaeb00af052402bcae100af188402bc1f100af0b0c02bc24500af088c02bc22900af06cc02bc4150355006657e8019801600663d8801995d200660f38019821a006657b8019801200665718019800a0066580801995ba00660ff80198e6600662a780198aaa006618f80198ba60066287810a80172b9c005c1e700170434005caf700170024005c3f900172bd4005cae300170014005cb0100172bf4005cadd001707fc005c73300171264005c5f100172bcc005c00b003305f400cc01900af05a402bc94500af24fc02bcaff00af10a402bc53500af14cc02bcaeb00af015c03cc1cb00f308bc03cc1d300f3120403cc04f00f30c4c03ccae100f3174c03cc41700f3188403cc65300f304a403cc1f100f311dc03cc15900f30b0c03cc54d00f3089c03cc26100f30c3403cc05500f313440d9405795ba015e15481d8803305f400ccaf700330fe400ccaf500332b8c00cc54f0033155400cc2f70033179400cc31f0033174c00cc43d0033125400ccae10033010c02b400b95ee002e56e800b8142002e054800b8a1e002e1c4800b863e002e154800b8a9e002e0b48108800b2bfc002cae7000b043c002c5ab000b079c002c10d000b2bdc002c009000b0fe4002c1ff000b2bf4002cadd000b2b8c002c321000b1ccc002c4dd000b002c002c191000b064c002cae1000b174c002c555000b105c002c169000b2514002c019000b0464002c14d000b201c002401995ea006620d80198aca00662a8801995e6006617e8019809e0066225801986de0372002cae7000b043c002cf7d000b2bdc002c10d000b0024002cae3000b002c002c193000b2b84002c5d3000b3e34002c1e7000b0fe4002caf5000b1554002c169000b1ccc002c019000b2bac002c37f000b01e4002c52d000b137c002c945000b058c002cdf7000b0604002c4dd000b16ac002c1ff000b2bf4002cadd000b0c84002c325000b06c4002c14d000b290c002c049000b1654002c65d0009006657b801980120066571801983ce0066086801995ce006600580198326006657080198ba600662aa8019928a006620b801983020066087801989ba00661fc801995ea00662d5801983fe006657e801995ba006619080198e6600663f580198c4200663278019948600664a980198c0a00662c5801983da006622682808017043c005cae70017137c005c4dd0017079c005c10d00172bdc005c1ff001716ac005c52900172ba4005cafd00172b74005c73300171cb4005c7310017144c005caf30017002c00cc01901572bac055c7eb0157036c055c0750157143c055c53101570d74055c16908510066574801983ce0066086801995ee0066004801987f2006657a801995ce006611280198156006616b8019877a1962005cae70017144c005c10f0017137c005c1ff001716ac005c52900172ba4005cf7d00170024005cae300170434005cafd00172bdc005c1e7001701e4005c12300170894005c519001702e4005c5e500172b84005c9450017174c005cf8d0017058c005c417001714b4005c1210017053c005cdf7001706bc005c0050017108c0d140059cfe00166da80059a7a00160ff800595ce001608780058b560016294800595d200160db8005843200160048005998a001616680058402001669880059a8a00166b08005803200166e28005802200166e7800589e6001615380058a06001600580059c5a001619980058a4a00160f3800595ee001657e800595ba001657980058a2a001626e8005821a00161fc800595ea001606b800595c60016190800586b600163998005867e0016649800580ee001636f800584ce001612e80059b82) (ReplayFast.packedGroup 6 0xa4617d829180ea0a462d5829188720a46335829188220a4613a829183a60a4622685c681ab0ee406ac80901ab062c06ac06701ab05a421440938846024e0c58093826e024e574809388de024e122809385f6024e0d080938872024e03a80938b72024a043c423010f0894043c7c7010f0b7c043c08701ab0354148c4e305230a44171c7ef05c713fc58042df844a0b7e0c58244806b001401ac1e5006b09ec2ad401d8846007629b801d95d2007613d801d803a00d20c6c06f031b070c0c642dd86222bfa16bc14305af04fc16bca4d05af19ec0e442d5889a1202163c247058f2b84163c0b9058f064c163421385920bd20f6c24715c102be05781ec81fb03f40f641c3838607b20cdc19b03d900260048212826b04d40f641f58c2a07b20bac17503d9027604e81ec8297052c0f6416f801205ba043c08703d9051e0f6814783ea051a06fc1f501bd05460f6815183ea0542089c009022505fe0fa817f82fe07b2133c1f504cd0b4e1bd81ec85a307d436f41fd83ea07f2100c1f504010b3e0fa8462858f16bc0f642c58cfe07b2160c00907f10afe00483f4831f00240c7411d823a07b215ec00907590ade00482e6841b08340f642b380121552157c60f03d90ab632b81ec855718340f6429f80121a7214ec0090c410a6630281ec852f0d0c0f642958b9207b2145c63903d90a2600485fa850718ac0f640bd83ea02f20fdc1f503f5094612881ec850308340f6427f80120ffa13bc009075509c61bd81ec84db0dd40f64263868a07b2130c0090afd097e2ee81ec84bb0c840f6425b928a07b212cc93f03d9095e4a381ec849717540f642478ba607b2120c6a503d908fe5c281ec847b180c0f6423b8c1207b211cc66f03d908d632a81ec8463193c0f642278012105a10ec0090aad086e004855483ff08d457341d982d20e020d5c0090aa9048e0b4842880a30154028c05103a903ee02d82f281ef010c0ea40f384420b7a016c1ed005b01bc016c5dd005901e60f680798d4201e60f7807981ee01e6572807980f203ce0d580f3800a03ce41b80f3884603ce17a80f381e603ee0f680fb81ee03ee57280fb8d4203ee0f780fb800a03ee41b80fb824603ee03c80fb835603ee21180fb85ea03ee15480fb81f6072a0d5caff035707b40d5c009035703dc0d5cae503572b9c0d5c19303572b840d5c3fb035705a40d5c0050357048c0d5c6a1035707bc0d5c8370357108c0d5c1d90357122c0d5c4290357093c0d5c4df0355048e57e8123923a2bda07bc1ed01ef07fc07bcafd01ef2bdc07bc91d01ef07bc07bcae701ef062c07bc6a101ef2bfc07bc0f7024712e4091c123043705a41c040f795ce03de0c580f7889a03de0e580f781ee086e347821b85f612820ffc1ed03ff01e40ffc05b15fd07ce0f98aea80b72bf402dcae700b7062c02dc05b03ff144c0ffcaf303ff245c57b4095801202560ff8af680b7025402dc48b00b7012402dc05b04371134111405b8092016e04a805b8916016e111805b812a016e02d821b95fa086e23a821b8a26086e579821b938a086e573821b83da086e024821b88ea086e0b4821b8702086e2df821b89ba086e2e2821b8016086e3528af680b707b402dc3df00b72b8402dc04900b7025402dc48b00b711d402dc51300b72bcc02dc67700b7075c02dc60300b7016c10dc22704372bf410dc223043717cc223409583da02563138095843a02560f680958092025610d8095889a02562d5809588ea02560e58095809a0256579809587be025657080958386025657e8095812a08c602b8231938608c64de8231899208c61a9823195ce08c626e8231894208c60028231846208e605b82398c2e08e61228239855a08e61108239871a08e65808239887208e604c8239948608e641b823995d208e62bd823982ca0d1a118c009046307b4118c55504631a9457b421b8092086e10d82318b56088e57e822380ae102a10dc21b043b2b9c10ec18b0245086e0f6821b8d4a2bda108c16904230c44214420584722bca0ffc8c1042107d60048cc483db2b8c004401d8fde0072025c10b0095028e31b80a381460a720c6c18d15c1049e5768127800a049a0f3cae703cf019c1cb407980f22bb20f2c59b03cb012441b41d195da074616082f2839f0cac0e7c25d039f35ac0e7c3991ab502be32780af8caa02be0578250838b006c2a740bb81760a22060c1cb018303040ea417195d205c60b881c58366071621581c58bd2071611e81c581c2071605d81ce815b04dc056cae9015b089422b409f8316027e002809f8396027e0ea809f815a027e04f842a804b0024012cae3004b2b9c012c06f004b174c012cae1004b02e4012c043004906c669e8d4482a7054c20541af95fa06be19b83fc83330c7c0cccaff033305940ccc48b0a9d032621e819880a710ac029cae900a7108c029c27b00a71fbc029c053019102ce05981af881e17920d5c3b9035709ec1454035806a06aa064c42b019306cc064cae9019309ec06440fd81fa2bd20aec54f02bb05741894121938a04860908af2835b39d406941358ce604d208cc11915f901e6002807882d72b940b5caeb02d71b9c0fa413582d604d20d1c12504b1020e372808280cf02cc03340f581ea2bf2098c13115c9046656c81188343088c5734197843a2bb2096c1370259027e050809e812b)))) (q (q (ReplayFast.packedGroup 6 0x36d4016cd69005b2ba4016c1b7005b34f4016c219005b12a4016cdc5005b13cc016c1ef005b324c016c0d7005b09bc016c201005b34c4016cd45005b3584016c32b005b3704016c4ef005b0a94016c333005b0044016c2a7005b12bc016cae5005b0014016cafd005b04a4016cae7005b0aac016caff005b00b4020c04100c72b84031c47f00c7052c031c063014304ac050cd510143356c050c6d7014336f4050c4ed01430a84050c6d9014339e4050c51101433e34050cf7d01430904050c0610143245c050c42301430284071c16901c710a4071c03101c73c7c09140a395ca028e00280a383de028e09480a3826e028e57480a395ce028e15580a3805a028e02080a395c2028e23f80a38296028e03180a395c2028e58080a395fe028e57b80a395ca028e09580a395d2028e57380a38482028e03080a38846028e05180e3844a038e29a80e38f8a0ad2051c04d01472ba4051cae50147091c051caeb01471f0c051c227014702dc051c245014715b4051c27303a9028612080a195ce028605980a184fe028612280a18f860d52031cae500c70014031c1ef00c72bf4031c12900c704dc031cae900c72b9c031c2ab00c72bfc031c02d00c70104031cae100c711fc031c14b00c73e34031c04900c738b4031cdcf00c736d4031cd6900c706dc031cd3d00c70864031c4a900c73714031c4f300c7324c031c0d700c709bc031c20100c734c4031cd4500c73584031c32b00c73704031c4ef00c70a94031c33300c70044031c2a700c712bc031cf7d00c70284031c4dd00c7109c031caeb00c737d4031c30500c70ab4031c39900c70cf4031c50100c71424031c20300c701dc031c1ad00c70494031ce7900c70b44031cea500c71444031c3ed00c70004031c25500c709a4031c45b00c708ac031cea100c70ae4031c0a300c72bcc031ce7f00c70e8c031c28d00c7038c031cf1f00c5038e57980e3811e038e57b80e3922e0622020cae70083010c020c0b900830914020c105008309cc0ea402d95fe00b609b802d95d200b6573802d95ca00b6002802d855600b6094802d95fa00b6086802d95ee00b6120802d80c200b6063802d884600b6020802d95c200b605c802d848a00b6071802d805a2bca096c1690851038e02180e383aa038e13a80e38cd6038e07f80e38dd2038e02980e384da2bd2029c30b043d00b6572802d800a00b609b802d825200b6573802d855600b657b802d80c200b657f802d848200b6574802d808200b6570802d817200b6122802d845200b6112802d805a014e1b880538b3a014e1dc812c80832b94020c0050083091c020c47f0083052c020caff008304a4020c13700832bdc020c2410083031c020cb0100830184020c10d00833e34020cae700833df4020cae9008306dc020c2ab008334f4020c1ef0083324c020cdb500830124020ce2d008335a4020cf1f0083014c020caeb00830adc020c7c300830cf4020c143008304ec020c22700831aa4020c0b7008305fc020c12d00830914020c08f00830ee4020c0410311014e211805395d2014e5738053844a014e21380538f8a014e122805389ba014e0f9805380a6038a096caeb025b1f0c096c21d025b05a421441239cfe048e123812395d6048e6fa8123860a048e15b8123867a048e28081238a12048e10181238286048e09d81238696048e0c48123835a048e35481238272023a063cae5018f0014063cae7018f0aac063c1e5018f108c063c7eb018f10e4063c265018f0914063caeb018f1374063c0b9018f00c4063cae1018f0ad4063c14b018f04ac23f409195ce0246211809188720246147809181c2091203ec247053901b603e836a80c30014030c24103c900d616e8428803b04dc00ecafd003b048c00ecaf7003b090400ec271003b079400ec12d003b016c00ec423003b1f9400ec27b003b2b9400ec2f5003b007401acaf5006b002401ac257006b097c01ac8c1006b22ec01ac3e9006b2bcc01ac22f006b113401ac43b006b2bf401ac36b006b054c01ac413006b244401ac411006b07d4030401d826e007657e801d95ee0076091801d803a00d65708035806a01b6579806d922e01b616a840a806b007401ac1bb15c1007609b801d95fa007657b801d84820076096801d83ca007613d801d8fca0076211801d8246007603c801d806a00761b5801d88260076086801d922e0076208801d80da007618e801d95e600760f5801d809a00760f0801d803a02462258284803b108c00ec0c7003b024400ec01d039b184c0e6c2b1039b1b84336401d8586007600e856c806b2bf401acaf7006b090401ac12d006b2c0401ac1e5006b1f9401acaeb006b113401ac035039b2bcc0e6c109039b05a41bf4035889a00d609b803595fa00d657b803584e200d602d803595ca00d61238035848200d60f280358fca00d62118035809a00d60f08035839600d60e68035832200d602980358ab200d60f98035849e00d2091caf7024704dc091cafd024709c4091c2410247016c091cae5024716ac01a40d58316144a049c18b012704dc049c42301272024049c0d50127024c091c0b90247019c091c2c302472b84091c1f10247070c091c123052300c4148caeb05230adc57b40d5884603560c580d58a26035657980d5826e035657480d58252035657e80d581aa0a462478291848a) (q (ReplayFast.packedGroup 6 0xe031800395fa000e78f80038012000e5798003922e000e136800395ea000e7568003809a000e001802580fa00962dc8025818e00962628025863e0096096854e80073d7c001c049000738b4001cae500070014001cae700070104001c01d0007373c001cd6900072ba4001c1b7000701e4001cc930007035c001c26f00070804001c069000712a4001cdb500073714001c4f3000734c4001cd3d00073514001cd6100070cac001cdc1000713bc001c2a500070ccc001c3b100070a9c001c4af000739fc001c52500072bcc001c06100070904001cf7d00070654001c4dd00070094001c43d00070c1c001c0530007109c001cae100072bac001cdf500070c14001c2ad00070e64001c7eb00070adc001c50100071424001c203000701dc001cb010007022c001c13b00070d2c001ce750007034c001c12500070b44001c39d0007000c048ce6f01233a94048c3ed012312ac048ce8501231144048c255012313a4048cea1012309a4048c49d0123116c048c115041101f6026807d801201f6579807d95ce01f657e807d922e01f6136807d95ea01f6572807d808201f6030807d884601f6120807d800a01f600e807d95d201f603e8091832202460c0809183260246061809195c202462628091848e024618f8091834e02462ac8091831e0246189809184b6024609a8091844e024611e8091853202461a4802680fb2b9403ec00500fb2b9c03ec04100fb007403ecae900fb10ac03ecafd00fb245c03ec26d00fb2bd403ec06100fb108c03ec1d500fb03dc03ec09100fb2b8403ecb0100fb032c03ec07d014310a4050cae901430f74050c3d9014318c40d2407d95ca01f6123807d95ce01f6020807d80c201f6211807d848201f6002807d803a01f6574807d877201f6018807d95d601f615b807d83e201f6161846e809b0024026caf3009b2b9c026cafd009b245c026c26d009b2bd4026cae5009b0104026c061009b108c026c241009b0014026c01d009b2ba4026c02d009b2884026c441009b0274026c119009b0c4c026c15d009b05a4026c411009b2ad4026c159009b10a4026cb01009b19ac026c535009b2bac026c07d009b2b84026c043009b064c026c0ff009b014c374400995ca0026573800980820026030800988460026120800980c600260028009803a0026574800995fa002601680098896002602680098012028657a80a183c202860f580a1858e02861b780a181c6028626280a1943a028605080cf8772033e2dc80cf834a033e37480cf8822033e26b80cf8b16033e067850a81c70074071cae901c7031c071c0c301c7060437440098896002678f800995ca00265738009808200260308009848200260028009803a0026574800995fa0026016800993de002612b80098012038e7c680e38bca038e18f80e38342038e26280e3818e038e06180e3832a038e26e80e383d2038e17f80e381c6039620e80e5887203963458b00818f16e406340e39a7a038e6da80e38092038e71680e395ca038e00280e395ce038e02080e3803a038e57480e3836e038e03c80e39926038e7be80e39ad2038e0ca80e389ba038e0f480e3884e038e21c80e382fe023a061c1b301870e34061c42b0187030c071c2d91601031e21180c781ce031e24880c786722c02050ca21014310a4050c169031d018e572806395ce018e020806395fa018e016806380c6028657980a18896028657b80a18482028600580a18146028650e80a1944202864f780a182a6028657a80a18142031e16380c795c2031e0c780c784b20a2a051c3c701471304051caf501470c7c004406395ee018e572806395ce018e02080638266018e57e80638482018e03180a3922e028e00580a395c2028e11180a3847a028e22680a38be6150a050caf30143112c050c3c701430814050ca1d021d020e16884f880c72bf4031c91700c70b54111402d95fa00b6016806395ba2bda020c05715f900b6573802d95ca00b6002802d805a01065748041803a2bfa016cae5005b0014016cae7005b0aac016c02d00830104031c10d00c7018c041c0f1010703e4041c1cb01070aa41cb406395fa018e016806395ca018e002806395ee018e120806385a6018e57f806395ce018e5728063800a018e00e8063818e018e1098b0080832b9c020cae500830014020c04100c7007457f404195ca0106002804195ce01061558041805a01060208063816e018e0318083810602860ea80a18142028e0b2800a814301e4050c103014309e417a408395ca020e002808395fa020e016808385a62bda031cae500c70014031cafd00c700b4031c06301070b4c57b406381de018e57f80638426018e5808063818e018e1208af680832b94020c00500832b9c020c2ab008301e4020cafd008300b4020c04100c70134031c04300c72bcc031cae100c7052c031c47f00c7018c041c10701070594041c1e501072bdc041c3a101070314041c51901070e5c041c2a901072bac041c3d101071fa4041406395ca018e002806395fa018e016806381ca018e03180a185a62bda031c0630143090457b406395ca018e002806383ca018e21182f4808301e4020c10100830414020c4bb048900b6016804195fe01060948041826e0106063804184822bda016caf7005b028c016caf3005b0124016ce2d005b04dc016cdcf005b) (ReplayFast.packedGroup 6 0x460298011802200b611a806080230164008c18b0023021c008c4a700230134008c24500230884008c037002300b4008c011006316ac018c09300632bcc018c05700630014018c5a5006300c4048406180c2018e57e80638022018e56d8063805a018e2d580638316018e049806395e6018e043806380b2018e01b806380a6018e0268063848a018e25380638442018e1188063835e018e403806384221612030cafd00c30044030cadb00c3024c030c49b15e501660c58059809a016601680598b560166049805995e60166008805980ae0166574805989ba01d2026c053009b00b4026c5ab009b062c026c093009b2bcc026c011009b015c026c087009b0014026cafd009b2b6c026c18d009b02dc026c253009b06ac026c227009b013402cc06300c100de0298037805a00de2d58037831600de049803795e600de008803780ae00de5748037810e00de002803795fa00de56d8037831a00de26e8037844a00de01b80598a32016604f8059809a01665708059816e01660708059837a01660d58059844e0166034805982c201664858059922a0a72029c02d00a716ac029c18b00a7024c029caf300a70044029c05700a72ba4029cafd00a72b6c029c4dd00a72bac029c05900a70894029c0530a31015e0b18af68023021c008c0050023062c008c02d00231374008c05b00232bf4008c4a100230324008caeb0023004402bc0570a35004657e801180ae00460088067810e019e00280678316019e2b0806780de019e2368067805a019e26e806795fa019e0338079815201e62988079812e01e618f8079817e063a033cae900cf01d4033c5b100cf1214033c25300cf038433c4011810e00460028011831600462b0801180de004623680118126004673f801195e6004669e80119ad6004601680119b6a0046008806789ba019e2d5806780b6019e716806795fa019e580806795a2019e04c806780f2019e03e806795d2019e6e780679926019e0db806781ae019e10c80678292019e25480679a62019e6e280679a8a019e27980679ac2019e0e78067854e019e6e08067895e019e2778067854a019e0a080678666019e36c80678a4a019e09280678002019e050806783a6019e2188067811a019e03a80678366019e05b806784a6019e03380a5844e018e0b080638462018a046c005011b062c046c0a1011b074c046c0c9011b37d4046c05b011b38b4046cdcf011b36d4046cd6b011b34f4046cae9011b06dc046c219011b12a4046cdc5011b13cc046cafd011b2c04046cad1011b01e4046cc93011b11b4046c07d011b035c046c149011b34c4046cd45011b3584046c1cf011b3704046c4ef011b0a94046c333011b0504046c6d9011b0494046c151011b1b5c046cdbd011b13b4046c147011b1424046c1ad011b0ab4046c077011b0b44046cf5f011b3df4046c1b90119028602d80a19c5a02866e780a1805a02866da80a1800a02866b580a19a7a028657480a1836e028610c80a1895202866e280a189e6028657e80a19602028656880a180f2028664980a188da02860c580a180fa028606b80a18292028669880a19a8a02866b080a1839e02866e080a189de028615280a1866602860a080a18db2028609280a182a2028636b80a19b7a028627680a1828e028628480a1835a028615680a180ee028616880a19ebe028626e80a19efa02860da80a18856028635f80a1837202866fa808d87da023612a808d9f1a0236134808d811a028622d80a184560a1a049c18b0a25021e02d8087810e024e16d809381260792048c42301230bb4048c4110123046457b408780ae2bf203ecaeb00fb078c02ccae900b32bac02cc22500b100b6016807d831601f6346807d95c201f60eb807d838601f60d5807d82d20e0202ccaeb00b3016c02cc02d00b301f402cc1e500b3168c02cc00500b302b402cc4dd00b3018402c407d95d201f6122807d816e01f605c807d95c201f6016807d838601f6113807d95d601f6043807d835201f60308426809b013403ec35900fb091403ec0b700fb02e403ecae100fb00b403ec1c300fb06ac05f404d848a013605b804d81720136570804d805a01360e1804d835601360b4804d800a0136026807d829a2c02029c0a500a72bac029c30f00a714ec0294069889a01a60e3856a80c31374030c18b00c30914030c1b300c30184034c0e10181018e57480638b56018e0c58063848a018e57e80638152018e0d480638536018e238806383aa018e5798063889a018e0708063866e15aa029c05b00a70014029c12700a70794029c42300a5018626e806195d201862388061885602ea02ccaeb00b3029c098405395d2014e0ed81708063062c018404d95fa0136568804d80b601360cb804d831601360f28031884600c63f58031887200c65758031848a00c622b80318062013626e804d823605c2020c0030083169c020c05b15fd00b61208af6804b016405a401d84822bda004c07705a1000e57f800395ca000e57380038082000e0168003800a000e00e800395d2000e00180098b5600260bb800995ee0026030800980120096340802583be00962d48025872e0096570802595d600960c8802589ae0096123802583f20e1a004cae500132b9c004caf70013000c004c48b0165000e57b800395ca000e57380038082000e03080038482))) (q (q (ReplayFast.packedGroup 6 0x2bcc002c917000b2bfc002c059000b0014011c55d004700ec011c2370047011c011c2f7004710f4011c06700472bd4011c0710047085c011c05d004701a4011c31f00471314011c33b00470094011c32700470774011c24500470754011c02b004700f4011c02300e7020458140698036153a033c15b0389011e0ce804780b2011e0b4804784ae011e12d80478422011e214804795ea011e12880478546011e03880478b2e011e373821680830104023caed008f004457f4041806e010600d8041841a010602c8041800a01062ae80418082011e22680478036011e02c8047846e011e0338047920e011e01b80478096011a033c90700cf04fc033c13b00cf050c033cb0100cf0724033ca4300cf0114305404b920e012e09f804b8276012e0a1804b8b56012e0cc804b829e012e2ad804b898a012e2b781c8808f0b24023cae906d5010600d8041920e0106020804795ea011e12b82f68083050c020c69900831324020caf300831304020c11700830a64020c11d00832c04020c56f085100de57b8037808200de5768037803600de1408037808e00de0318037806e012e02c804b95ce012e090804b8096019e2f280678aea019e0ac8067808a19f2025c13b009708dc025c01b0097012c033caff00cf0b5c1084047806e011e020804795da011e57b80478036011e02c8047846e011e140804795ce011e5708047833a011e023806780ce01a64628069817201a60248069809a01a604e8069862601a657a806995fe01a6025806980e201a6122806982b201a610b8069842201a6110806984a201a637387e280cf0104033caed00cf2b9c033caf700cf006c033c28100cf2bcc033c35100cf012457a4037808200de57b803795da00de140803795ce00de1d08037920e00de141803795e600de0318037806e1a6a024c25f0129011e4e28047808e0702020cae70083004457f4005800a0106024804180b20106211804080b7116402dca110b15009e02d802782ea009a031c247056d012e0ec80458b56162a013c25f057d0066013801980060066576801980320116575804585760bca00cc04b00332c0400ccafd00332bdc00ccacf003304f400cc14500330c9400cc25900332b9c00cc23500330064022caf5008b04fc022c063008b0594022c113008b09dc022c27f008b1ac4022c0b7008b01bc022cae1008b2bcc022c1930089018e01380638006157202fcaf700bf2b3c12e404d95ee013656c843e8097009c025c00300972bb4025c2c900b1009e57380278032009e57a802795fa009e0258027809a009e57f802780c6009e5768027827a009e0a280278aba009e055802781f6009e0b280279602009e11b80278c16009e57b802784ba009e12c8027864a009e48b80278892009e5798027833e009a026c01b15ed012e57e804b95ce012e00c804b95ea012e09e804b828a012e57b804b84b2012e00d804b95fe012e031804b89ba012e576804b841a012e055804b81f6012e034804b9602012e11b804b95d6012e192804b952e012e224802795ce009e35880278af2009e579802780be009e1a88027830a009e1d980278386009e05b81aa80332bdc00cc04d00332b9400cc019004f006c57e401980e6006657f80198032009e09f8027828a009e13180278aba009e0b28027804e012e10e804b846a012e575804b85760bca013caff004f01cc013c067004f0134013cae5004f0064013c55d004f0594013caf7004f04fc013c145004f098c013c06f004f092c013c2c5004f2b84013c187004f042c013c04b004f0c7c013c2e1004f15e4013c94d004f2c04013c2c9004f11ec013406795fe019e039806780f2019e033807d960201f6164807d80320bca03cc07300f32bfc03cc01900f305942ae407395fe01ce576807380c62b9a026c04d00e72bb4039caff00e7018c573404d95fe013657b804d827a013609f804d828a0136034804d85020132034c01900d30aec179404d809a2baa02dc23500b5019e09f8067828a019e1318067827a019e57b8067918212ca02dc25f00b704fc02dc14500b7098c02dc13d00b7013402dc23f04c1016657f805985e601660318ae68033016c001400b80c6002e055800b95d2002e2ae800b82ca002e123800b8016006657b8019856e00665268afc8017018c005caed001702ac005c55d00170594005c0190017016400540638022000a02cc01900b3075c02cc4dd00b316ac02cc24700b30bcc02cc23700b32bdc02cc47d00b30adc02cc15500b3157c02cc44d00b305cc074400b95fa002e123800b8072002e005805985660166179805982d2016621480598ade01661968059899201665798059889a01661d0855e807316ac01cc48b0073075c1594019832a00660c08019871a006619680198992006657e801995e600662268019874200662af80198b560062019c0590a1100be021802f81ee00be01781ca805300e4014c0330051018628880618a4a01863088e7680b337341824057816e015e05c805783da089a00ec0df003b140400ec6d9003b06b400ec01d00af1a2c02bc0cd00af005c02bc1fb00af02f4039405389de014e27880539b9a014e6df8053836e020a026c25f02dd00de12f803784ae0872018cb0100631164018cbb70b2500b626e8380803b3c4c00ecf11003b0fbc00ecaf7003b0d6c5804011803a) (ReplayFast.packedGroup 6 0xef4014c17d00531b6c014c2c3040d008e008802395fa008e22580238a26008e1b78023878e008e0c08023899a008e56c8023871a066a00acaeb002b2b8400ac02f002b004400ac063002b091c00ac001002b1b3c00acafd002b1ecc00ac23b002b0af400ac625002b083c00ac169002b2bfc00ac647002b2bcc00ac037002b013c00ac44b002b0214116400195d6000600880018002005601780158052005600a802380c6008e09d80238286008e354802383e2008e7be802395fa008e57f8023804600ae567802b95b200ae045802b9f1a00ae296802b805600e60b4803984ae00e60a68039805a00e657a8039877a00e61c0803982fa00e624c8039858600e626f8039848a00e611981b28057000c015ce2f005734f4015caeb00570ab4015c2cd00570804015c4ad00570e64015c06b00570ec4015cdf500572bf4015c005005735a4015cd5f00570cac015cdc700571414015c4af005702ac015cdcd005713cc015c50300570ccc015c06100573c7c015c48900570044015c2890057324c015cdb5005701dc015cdc1005707f4015c1b1005713bc015c30500571404015c50900571b64015ce7500570494015c4ab0057112c015c513005705cc0be400b95b2002e2d5800b94e2002e01b800b801600ae2f280f28047000c011cafd00470044011c0150047018c011ca4d004704ec011c02f0047008c015c5ab005700dc015c27f005715d4015c54f00571794015c1e700570444015c15700570c7c015c0f300570604015c195005700ac01cc09700730e3401cca75007317dc08f403784ae00de1f18af48047000c011c2f300471574011cafd00470044011c06300470014011c36b004703d4011c03700470474011c385004715bc011c4c9004726e4011ca2b004500de514822e802b00bc00acafd002b2b9400ac01b002b2bfc006c003001b2bb4006cae5001b0354006caf3001b062c006c295001b1574006c167001b057c006c011001b2bf4006c20b001b11ac006c015001b00e4006c36b001b1134006c447001b0484006c4c9001b01fc006402f802200be57e802f922e00be483802f95e600be031802f81aa2b92014caeb00530004014cafd00532c04014cacf00531fe4014ca4500530044014c027005316ac014caff0053162c014c0f500531374014c029005f00fc017c22f005f1284017c313005f254c031402995fa00a6580802995fe00a602f8029959e00a60c5802995ca00a60318029828600a609d8029833600a617b802984220722013c011004f2c04013cafd004f017c013cacf004f009c014c18b00532b94014c0630053050c014c13b00530724014c5f900530b74014c16906c1009e0088027852a009e0eb80278566009e0b48380803b2bf400ecacf003b291400ec193003b120400ec1bb003b02e400ec44d003b2bcc00ec3a1003b0114247400195fa000657080018326000606c800195e6000648b800180020076580801d948a0076567801d85aa007605c801d808a0e5a000c00300032bb4000caeb00032b84000caff000302ac000cdcd00030bcc000c23700033e34000cafd0003064c000c0d900032bcc000c917000339fc000cd3d00030ab4000c2cd00030804000c4ad000337d4000c01100033df4000ce2f00030b54000c481000302e4000c043000300bc000c431000310f4000c42100030914000cd2900033c7c000c051000334c4000c1b300033514000c1b9000314c4000c14d00033584000c1cf000301ac000c55b000305a4000c0890003371c000c3b1000316ac000cdb500030134000c505000313cc000c36b00033704000cf5f0003025c000c4af0003140c000c01b00032b3c000c4ef00030c7c000c33300032b94000cd690003022c000c08f00031404000c57d00030184000c305000314b4000c6d900031424000c001003b324c00ec407003b009c004caf5001300a40d1400195d600061568001859a000610080019a6200066a280019ab6000636b80019b7a000627680019bea0006256800180d600066b08001839e00066e3800189e600062818001866600066e0800189de000628080018db2000673c8001860a00062848001876200062828001895e000603080019cfe000601b800182da000600080098136002622a8009819a0022000cdf500032bac000c2ad00030b34000c201000312b4000c06b000334c4000cd4500033584000c1cf0003371c000c4f30003140c000c33300033704000c4ef00031404000c6d900030494000c1ad00033a94000c3b100031414000c4af00030184000c001003b1a2c00ec01d007700a407540379bea00de5758037855a00de1668037840200de256803780d600de69880379a8a00de6b08037839e00de6e3803789e600de2818037866600de6e0803789de00de28080378db200de0928037835a00de7528037876200de2828037895e00de0308037800200de73f803795e600de1d18037830600de73780379e2200de7428037929e00de750803785720072008c1650023000c008c2eb15d9000e001801195fe00460088ae680572bb4015c2f3005702ac015c23708f90096123802593da04ba011c24700470e1c011c6c500470cf4011c4190b39001657b800595ce0016002802395da008e0088afe800b0104002c01b000b0834002c063000b2b84002c19d000b00dc002c0d9000b)) (q (ReplayFast.packedGroup 6 0xdf4003cb01000f2b3c003c2f3000f08dc003c019000f0844003c1c9000f050c003c1bf000f2bac003c297000f001c004c0630013015c004c62300132b84004c1930489001e00180078002001e574800795fe001e002800782d2001e1c28007805a001e2ae800795ca001e23680078316001e0768007842a01d2002cafd000b0004002cae9000b000c002c011000b0df4002cb01000b2b3c002c019000b0014003cae5000f062c003c20b000f01bc003c1ab000f001c004c2af15c10016001800595fa00160088005800200165748005803200161be8005960200165678005800a002657080098326002617980098bca002607b800984d60912003c193000f0004003cae9000f000c003c2f3000f02dc003c245000f09ac07b4005848e0016157821a80032bfc000c00300032bb4000c001000b0044002cafd000b0744002c2f3000b2c04002c237000b12c4002cacf000b0014003c00700130604004c19500130024005caf30017112c005c00b001b00dc006c211001b016c06e400b95fa002e567800b95da002e036800b86ee002e17b800b829e002e266800b93fe1182004cafd00132bb4004c1d100132c04004cacf00130bcc004c00900170d74005c06d00170134005c445001716ac2ad400995fa00262588009806e0026108800981ea002608c80dc800f0014003cafd000f000c003caed000f0004003c1d1000f2c04003cacf000f0bcc003c4b1000f0044003c513000f2bcc003c007001305a4004c03700130844004c02d00130dac004c0f500130464004c46100131324004c9c307a9001e576800783a2001e580800795fa001e567800785e6001e1ae800780da001e0848007809a001e2d58007829e001e21e8007898a001e0ff80da800b000c002caed000b0004002c1d1000b2bf4002c011000b0014003c2f3000f08dc003c4b1000f241c003c917000f2bcc003c1bb000f2b84003c44b000f2c04003cacf000f028c003c049000f2bd4003c36f000f1334003c9ff000f00c4003c595000f084414f400595ca00160c580058006001600080058aba0016235800585e60016149800581920016068824480032bf4000c001000b0014003cae5000f006c003c0d5000f2bcc003c9c3000f245c003c36b000f16ac003c681000f2bfc003c00d15c100160008005800e001669e800595d600161568005859a00161008005895a00166fa8005802200167be800595fa0016001800595da00167178005800a00261cc80099ad2002603580099abe00261d88009865600266e380098a0a0026257800995fe00262ae800985e600260af800982ce002600580099e3e00260c98009890200260dd800981720026021800981ee002600e80098182002612280099f1a0026226800995e6002673f800987420026032800984fa002602a8009960200260458009836600266e68009871a002629680098a6200260a6800989e600262ad800982d2002604480098a0600266da8009809a002619980099b8200267af8009812e0026030800989de002618f80098a0200262be80098db2002600a8009801e002600f800983fa00260d88009860a002628480098012004e18f801382d2004e12f8013869e004e4f98688801f0e9c007c24d001f005c007c00f0027004c010c243004301ec010c2490043119c010c1f702d50056058806280172bfc005cafd00170044005c00100172bac005c00500172b84005c02f00170084005c02300170054005402395b2008e0128023945e153a00ac44b002b08bc00ac4c1002b0dbc00acaf5002b27cc00ac84d01f9002e001800b95da002e179800b846e002e2ae800b8042002e78f800b95c2002e6da800b9c5e002e69e800b95d6002e156800b859a002e100800b895a002e1cc800b80d6002e1d8800b9bea002e57e800b800a002e6b4800b9abe002e195800b9b8e002e282800b895e002e008800b80c6002e244800b802a002e649800b80ee002e000800b800e002e0fe800b8362002e133800b8dae002e6e1800b89ea002e281800b8666002e030800b80a6002e280800b8db2002e09d800b8286002e354800b805e002e579800b9cfe002e1a5800b809a002e739800b9d12002e011800b8b56002e013800b8016012a011cafd0047270c011caeb00470014011cd6900473df4011ce2f00470dac011cacf00473e34011cb010047023c011c0ab004700cc09c40218006008657680219e3e00865708021805200866da8021802a0086649802195d60086008802180c6008609d802182860086354802189120086017802180020086367802195fa008600280219ad2008600380219efa008671780219a7a00860b4802184ae008611c802195fe00867c6802195ea008601b802185e6008601a8021846e008601080238716008e011802b8db600ae579802b938600ae19a802b859600ae0bc802b86d600ae37c802b8f1600ae3c4802b959e00ae062802b9b9a00ae694802b859e023a014caeb00530044014cae10053018c014c1f1005304ec014c02f0053091c014c00100531b3c014c00700532bf4014c00300532bb4014c21b00530b04014c227005305a4014caf500532bfc014c03700530844014c2f3005308dc014c02300532bcc014c9c300530cd4014c2cb00530dac014c17b00532b3c014c975005316cc014cb01005302bc014c14d0053) (ReplayFast.packedGroup 1 0xae700032bdc000c0050003096c000cafd00030004001cae90007000c003caed000f0044003caff000f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000101001000000000101021001000000001101020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000101001000000000101021001000000001101020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000101001000000000101021001000000001101020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 48, 56, 60, 96, 108, 113, 120, 128, 168, 180, 188, 252] 0x1000000000000000101001000000000101021001000000001101020002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x60040)) (.fork (leaf 0x1161a7) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11d633270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc3d802fe)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3c841) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1e23b4588ad)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f19b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xdc5b1360)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1c237c6785f)) (.fork (leaf 0x1021f43a85d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762ac5188b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2644b887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd1d9c336)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b4758e3)) (.fork (leaf 0x19222443885) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb8d6a2d2)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x15a29451885) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xe75c7250)) (leaf 0x1e2384688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(filled h 31 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 12 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 2 4 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ba3546689d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1a22c44888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23c4748e5)) (.fork (leaf 0x18a29444885) (leaf 0x1338b6))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11a804)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xe0dba372)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1b634c2d853)) (.fork (leaf 0x1622b45282d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x124818)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x113189) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11d80a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x15229c51887) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0xeddd4254)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7c078)) (.fork (leaf 0x1d22a452829) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1e23bc768e9)) (.fork (leaf 0x11218d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xc7d8830e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12621441803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb212423809) (leaf 0x119882)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xdedb636a)) (leaf 0x19e32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1181df)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x18220420831) (leaf 0xa213424845)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x114197) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda19431825) (leaf 0xd45a1246)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x15226448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbb56f2dc)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0xeadce252)) (leaf 0x1e238468891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 13 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 3 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1fa2043e87b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x6a0940a805)) (.fork (leaf 0x15a2ac5188b) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xced96242)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23a4648a9)) (.fork (leaf 0x12e23c44887) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb65652c8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1c629c51883) (leaf 0x142854))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0xe45c124e)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x104e02262))) (.fork (.fork (leaf 0xca13422805) (leaf 0x19231444885)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1161f7)) (.fork (leaf 0x1b62744d81b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12581a)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15626c4788b) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc157b2f4)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x15229c43827) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xf0dda256)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 1 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fa3846e8db)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x6604c)) (.fork (leaf 0x15229c44829) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1e23bc5786f)) (.fork (leaf 0x15a2344280d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc5d84306)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x10e21441803) (leaf 0x108609264))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1e23a4688c9)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1ba2744681d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12681c)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x15229c14827)) (.fork (leaf 0x1121ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x16e2644b817) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xd2d9e33a)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x19224444885) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11c808)) (leaf 0x1111b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x15a2a452885) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xe8dca252)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 6 2 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 3 0 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3744e85d)) (.fork (leaf 0x10817b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x9211404805)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a62cc4b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xccd92242)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d2394648a9)) (.fork (leaf 0x3105209411821441004) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb45612c0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf21d434865)) (.fork (leaf 0x15a2944682d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13a26c4981b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd85a9248)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15623c4688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbf57723a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x15e2a453827) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x12b8a6)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 1 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23bc688b1)) (.fork (leaf 0x12223c46889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc958b240)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14a22442883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd216428849) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17e27c4d88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb836e)) (leaf 0x3a06c0d019231044048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x400708de1b834050060)) (.fork (leaf 0x1fe2043f87b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd55a3344)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19226444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbc5712e0)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3dc7787f)) (.fork (leaf 0x15a29442825) (leaf 0x1468dc))) (.fork (.fork (leaf 0x105177) (leaf 0xec5d1254)) (leaf 0x1131d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 10 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 127 [123, 119, 63] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 17 2 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1ec3685d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13225c49817) (leaf 0x127e48276))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xd0599244)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x14e23c43883) (leaf 0x134838))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xb7567236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0xe5dc4250)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1da394718a5)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x105e04406))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc74879)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0xdb5af35c)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15a2744688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc257d23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x4e01c)) (.fork (leaf 0x16e2bc53827) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xf1ddc256)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 2 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 12 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 5 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 18 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f636c6989b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf35df258))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc3)) (.fork (leaf 0x1622a453889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3c47786f)) (.fork (leaf 0x15a27446885) (leaf 0x11de34466))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0xc4581300)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12621c42883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1de2bc5588f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x13a26c4681d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdcdb2362)) (leaf 0x3883906a0cc19031461044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1fa2043e86d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13225c43817) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd259d338)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63bc758e3)) (.fork (leaf 0x19226444887) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb9d6c2d6)) (leaf 0x3643c85d0b416628849032))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16a29451885) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x129822)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 12 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 2 6 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fa3746689d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10a20c02803)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1a626c4b893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x121812)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x18a23442805) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xb3d60234)) (leaf 0x1e22c454891))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x110a1f)) (.fork (leaf 0x1c629c528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12789e)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d639471863)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2c45682d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xd7da8248)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x11e23445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb215429845) (leaf 0xbe57523a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0xeedd63aa)) (leaf 0x1b634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 66 [70, 98, 2] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 1 1 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7f07e)) (.fork (leaf 0x1d22c454829) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1e23bc748d1)) (.fork (leaf 0x11718d) (leaf 0x139842))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x120810)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd214424845) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b736c)) (leaf 0x1d2324638c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x19231c24847)) (.fork (leaf 0x15a2ac5288d) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd4da2246)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1922a44c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbbd702de)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x12a824)) (leaf 0x3a03c0688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 10 4 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1c237c6d85f)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd212414809)) (.fork (leaf 0x1762b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13225c49887) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x122814)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a454869)) (.fork (leaf 0x18e23c44887) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11b806)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1c62ac51883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1288a0)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x105603404))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x19a31446885)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x17626c4988b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd219424829) (leaf 0xdadae24a)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1e23bc758af)) (.fork (leaf 0x1962ac4788b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x42004)) (.fork (leaf 0x15e29c51827) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0xf15db256)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 12 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [81, 87, 19] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x73)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x114a27)) (.fork (leaf 0x15a2744680d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xc6d8630a)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de39c718c7)) (.fork (leaf 0x11621441803) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xb212423845) (leaf 0x1e23b4688cd)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xde5b524c)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1141df)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b4558a5) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1141f5)) (.fork (leaf 0x16e25c49887) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xd219431825) (leaf 0x123896)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19226444885) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbad6e238)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x15a2a452825) (leaf 0x14585a))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0xe9dcc252)) (leaf 0x1e234464891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 6 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 13 2 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 3 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1151dd)) (.fork (leaf 0x1021f43d86d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3a05406805)) (.fork (leaf 0x15e2b45582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1a62cc4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xcdd94242)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23c4748a9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb55632c4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xe35bf24e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d638c51863)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x131832))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1da2b44682d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x10d1f7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd95ab248)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13623c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc057923a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf21dc34859) (leaf 0xf05d9256)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 1 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 4 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3846e85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1a22444788d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xca58d240)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x18a23444885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19216424809) (leaf 0xb2d5e2ba)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1fe2043f83f) (leaf 0x130830))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1aa34c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3605009912c25044018) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd65a5246)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x10e189) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbd5732e4)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x10c177) (leaf 0xecdd23a2)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 10 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(bitC h 58 0 5 (by decide)),(prev h 17 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x13e23c0f80f)) (.fork (leaf 0x15a2ac4582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x128649490))) (.fork (.fork (leaf 0x10115f) (leaf 0xd159b244)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1161e9)) (.fork (leaf 0x3185309611021c41006) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb8569236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xe65c5250)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1ea394718a5)) (.fork (leaf 0x1021fc3e879) (leaf 0x106605408))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1622b4548a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x105169) (leaf 0xdbdb035e)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a24446885) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc357f2fc)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1f22043c869) (leaf 0xf25dd256)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 18 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1be36c6989b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x43)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3c4778af)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc458123c)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1021f43c841) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xdcdb224a)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1fa2043e875) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1a624c29813)) (.fork (leaf 0x1762ac5182b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2644b887) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xd259d244)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15226444887) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb956b2d4)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15a29451825) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xe7dc8250)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 12 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 2 5 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2a04c02803)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x340580a012223044010) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xcbd90240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18a22442805) (leaf 0x10be10266))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11a884)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10f1fb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12781e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3783f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1ca38c32863)) (.fork (leaf 0x1622b44682d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e2744d893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xd75a7248)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x117189) (leaf 0x11662526c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x15229c51827) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0xee5d5254)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 66 [68, 98, 2] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 11 2 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 3 1 5 (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e07c)) (.fork (leaf 0x1622a444829) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1e23bc768d1)) (.fork (leaf 0x11518d) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xc8589310)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14621441803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb214424845) (leaf 0xb0559232)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdf5b724c)) (leaf 0x19231c43847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18220420821) (leaf 0xda19426845)) (.fork (leaf 0x1622b45582d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x115197) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea19431825) (leaf 0xd45a1340)) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19226448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213424811) (leaf 0xbbd70238)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x16a2b452885) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xeb5cf252)) (leaf 0x1e238468851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(inc h 0 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 10 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11e21c07807)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x13e2644b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xcf597242)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e23a464869)) (.fork (leaf 0x14e23c44887) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb6d662ca)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x128820)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d2394718c5)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x15a29446885)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x158900)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1181f7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12589a)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19626c4788b) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ce2a453827) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0xf0dda3b2)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 1 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 18 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c23746d89d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x78070)) (.fork (leaf 0x1622a452829) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xc6585308)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14622c42883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1c2374688cd)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12689c)) (leaf 0x1131c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1101df)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1161ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1ae2644b817) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x123816)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15226444885) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11c888)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xe95cb252)) (leaf 0x1e2384688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x3b83f06e8da1a83304e05c)) (.fork (leaf 0x1021f43d875) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11221404805)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1a626c49883) (leaf 0x124e42482))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xcd593242)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3105209411021441004) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb4d622c2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1c629451883) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1021f43c875)) (.fork (leaf 0x1da2b45282d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1762744d88b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd8daa248)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e23b45686d)) (.fork (leaf 0x19623c4688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba15429815) (leaf 0xbfd7823a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16e2a453887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1f22043c877) (leaf 0xefdd8256)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(low h 110 [109, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 1 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 4 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 18 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1622444788d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xc9d8c240)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18a23442883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb255d2b8)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231844048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1fe2043f85f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1da2b45588d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd5da4346)) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3103205409011221842008) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xbcd722e2)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1ca2d452885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x106a0b) (leaf 0xecdd2254)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 47, 127] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x12223c0880f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x128649276))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xd0d9a244)) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1131e9)) (.fork (leaf 0x14e25c47887) (leaf 0x10f617268))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xb7d68236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x143856))) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0xe5dc4386)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea394718c5)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f23d474879)) (.fork (leaf 0x17626c4581b) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0xdbdb024a)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x54028)) (.fork (leaf 0x16e29c43827) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0xf1ddc3b6)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 15 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 18 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x64048)) (.fork (leaf 0x1d22a453889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1e23bc6786f)) (.fork (leaf 0x19a2b446885) (leaf 0x11e635270))) (.fork (.fork (leaf 0x105159) (leaf 0xc4d82302)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d239c718c7)) (.fork (leaf 0x14621c42883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1fe3ec5f8bb)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ba2744d81d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xdd5b3364)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1c628c31823)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xd2d9e244)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x13224444885) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba56d2d8)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1298a2)) (leaf 0x1e2384688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 2 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x102a03) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5209404805)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1a625c49883) (leaf 0x124641274))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121892)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3105209411822042804) (leaf 0x10c611420))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xb4561234)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13be70280))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe1dbc24e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ca38c51863)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2b45288d) (leaf 0x188f0a612)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1762744d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xd7da834e)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x13623c4688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xbed7623a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x12b826)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 14 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 11 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d22a444829) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23bc748b1)) (.fork (leaf 0x13e23c4580f) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x120890)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23c4748e7)) (.fork (leaf 0x11a22442883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb155b2b4)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdfdb824c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1021fc3d877) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf21a42c849)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd4da2342)) (leaf 0x37c3f8600bf1742b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbc571238)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1ca2b452885) (leaf 0x14685c))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12a8a4)) (leaf 0x1121d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 10 4 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1fa1f43d875) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x1fa3e47a875)) (.fork (leaf 0x16e2644b893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x122894)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23a4648a9)) (.fork (leaf 0x12e23c43883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11b886)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xe55c3250)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x107145) (leaf 0x1d232454889)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23dc7a879)) (.fork (leaf 0x17626c4981b) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xdb5af24a)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15a23445885) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc1d7c23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4c018)) (.fork (leaf 0x16e29c51827) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1f22043c875) (leaf 0xf15db3b4)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 2 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 5 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(prev h 18 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf3)) (.fork (leaf 0x15229444829) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1161ef)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc758730c)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1de39c718a7)) (.fork (leaf 0x14624c42883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb214424847) (leaf 0x119802)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xdedb624c)) (leaf 0x1181c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x116a2b)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1021fc2083f)) (.fork (leaf 0x1622b45588d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1161f5)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xd3da0246)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13222442809) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xbb56f238)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x16a2a452885) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0xea5cd252)) (leaf 0x1e234464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 3 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021f43d85d) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x9a11406805)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1a62cc49883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xce595242)) (leaf 0x1fe3045f8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23c474869)) (.fork (leaf 0x11e22443883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xb5d642c6)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xe3dc024e)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1318b2))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x15229444885)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x112a23)) (.fork (leaf 0x1762744d81b) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xd219c24829) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc0d7a2f2)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16e2a453827) (leaf 0x148860))) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0xf05d93b0)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 1 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1a224447889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d239c648a9)) (.fork (leaf 0x11a22442805) (leaf 0x133836))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xb355f2bc)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x400708de1b836068060)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b45288d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd65a5348)) (leaf 0x1822fc58841)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x110189) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xbdd742e6)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0xed5d3254)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 66 [68, 70, 2] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x1021f43a86d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15e23c1780f)) (.fork (leaf 0x1d62b45582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1f23d45a875)) (.fork (leaf 0x13e2644b817) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xd1d9c244)) (leaf 0x1fe3045f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13222443885) (leaf 0x110619268))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb85692d0)) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xe6dc6250)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021fc3e841) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xdc5b124a)) (leaf 0x1aa31442845)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23bc7386f)) (.fork (leaf 0x15a24446885) (leaf 0x1388c0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc3d8023c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x5d03a)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x14a864))) (.fork (.fork (leaf 0x1f22043c859) (leaf 0xf25dd3b8)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 2 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(prev h 18 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ae2148b2e884b1094215c423163d109620f8425884a2c3a00ac41d0029107e20e841f883e2bf220ec41d085710c4574441d883a10ae1c4842b880a10ae569842b95aa10ae564842b959610ae55d842b954e10ae550842b94562a8a00ac0150857107c215c4250857008c215c4290857108c215cb8708572d84215cb6d08572bf4215cb0f08572c7c215cb2f08572d14215cb5b08572cdc59f4023804610ae2148b308047008c215c4231641008e212802380462c42212c41f084b10ac580441f883e10962188aea883f107420fc42515b110761c4841d883e2af21c4cab507130e2455b4015802a10765b08b6e802b005420ec42b083b008c20ec429083b108c20ec431083b2d7420ecb5f083b2d3420ec41d086f2bac21bcb01086f2c4421bcb21086f2cc421bcb3716851076212841d883e107656b841d95b21076565841d957a10760c48ab6802b107400ac429002b108c00ac023002b10ac00ac431002b109400ac41f002b101400acb47002b2d2400acb35002b2cc400acb21002b2c4400acaff002b2c0400acaf3002b2bac00acad7002b2b6400acac9002b2afc00ac015086f2a84553442b886210ae2158aec88632b84218c38b15c51076214841d883a2cca214cb250853000c593441d8846107620e8b2288472c54211c38d162d1076011841d883a2c4a011c437004710ac011cb0300472c14011caf300472bb4011cae10047008c571441d883a108e21b8b06883b108c20ec41d15e1108e214842388462b7a214c431085310a45634431887610c62188ab288773a0c21dce81153d10de20e843788562bba20ec423083b107456e44238852108e2118ac4885310c4214c429156110c674084319cfe2a72215c41d0857109456d441d8846107620e8ac2884710a4211c423155d10a673f84299cfa2a6a212c41d084b107c560441d8846107620e8aac884739f4211ce7b1531107e20e841f880a2aaa20ece7b083b39e454b44059cf2101673b8a9487fb0ff471d43ff9c720ff65068e368017002c69043f78016347a1fac00b1a390fce0058d1a87d3002c68c43e79a2e002e5018d1480130024005ca6700150f8600483e194ca002a003c009000f298c0054005800a001e530800687bf00141efca5f000d0ed600283b594ba001a1d9c0090767291c0054003800a000e521800680030004001ca4100050e460008391947e000a1c7c001071f28f4001438d80020e3651d8002871700041c5ca3700050e2600083899466000a1c3ca0f070f28145104385941a0e165018a1e870728141c1ca0f14390e065018381941a286a1bfc8c900150df6462800a86f7230c00543799182002a1b3c8bf00150d96449800a86c722440054361911e002a1afc88d00150d76445800a86b721fc005435990fa002a1abc87b00150d4e43c800a86a321dc005434f80160d3e4368008869b002c1a6c86b00110d2e005834b90d200221a4c00b0693219c004434780160d1e4328008868b002c1a2c86300110d0e40280068683200c003433f9002001a19cc7ff000d0cde3fe8006865f1fec00343278ff2001a190c7f7000d0c763fa800686371fcc00343198fe2001a18bc7ef000d0c563f5800686271fa400343118fce001a187c007061f1f94002430d800e0c363f180048617001c185c7e100090c2600383098fbe001217fc00705ff1f7400242fd800e0bf63ed800485f71ee400142f98f6e000a17bc7b300050bd63d8800285e71ebc00142f18f5a000a177c68b00050bae344800285d31a1c00142e78d0a000a172c68300050b8e340800285c319fc00142df8cfa000a16ec5b500150b6e2d9800a85b316c400542d78b5e002a167c5ad00150b362d3800a857f169400542bd8b42000a15dc59f00050ac62ce8002855b166c00142958b32000a146c59700050a06297800684f314b400342678a56001a11ac529000d08c62938006845f149400342218a3e000a0ffc51d000507be28c800283d3000c0f4c5170001078e2788002839f13bc00141cd89da000a0e4c4e90005070e2738002838312ec00141bd896e000a0ccc4b50005065e2598002831312c40014187895e000a0c2c3910011060e1c7800883030e34004417f870a00220bec383001105ee1c0800882db0dfc004416986ce00220b3c3650011058e1b1800882bf0d74004414786b6002209ac359001104ae1ab800881db0d4400440eb869a0022074c34b0011039e00480e78692002a072c00901cb0d1c00540e38012038e19f800a81c30c6c00240df862e001206ec30f000903461868004819f0c2c00240cd85fe0012065c2fb0009032617a8004818f0bcc00240c385e2001205bc2ef000902d61758004815b0ba400240ab85ca0012054c2e30009029600280a585c2001a051c00501470b7c0034093800a024e16d800681170014045c2d7000d02261678000810b061400040818306000203fc0ed001101b6075800880d703a4004406981ce0022033c0e500110196071800880c70384004406181be002202fc0dd00110176067800080b7032c000405981920002025c0c7000101260368004808f01ac002404580d20012021c067000901060328004807f018c002403b80c20012017c05f000900b602e80048057016c000402980b20002013c047000100960228000804701040004013804a0002007c0230001) (ReplayFast.packedGroup 6 0x2824067c2d5019f1f2c067ca07019f098c067c2c1019f033c16347798abe27da3bbc263140d0b563e782d585aa281a06ec0b501bb03743bbc02f07011dbe4fe876f83ea1dbe35a876f835e27fa3b3c97d14211d861808a108eaf1b243abc68b08ed07d60fa89fc8807100c508474793fa1d1e01d8747805a07d2390c5c70cdd1c4610b89fe8b431684509470f86621c3e195870f90aa1c363e38a08821f27ec087c10b021f043c386c9f50e13132c30c47078d361da2382ca150e0b2554382c73713dd1c0e13182c08dff16444fc46f3942225f205dc0bb13f11bae4fe86eb8d521bae3a386fa8dc7120c50946df85aa249214fc29f140d1b664fc86d98b221b6653c85928d9b120c12a46c991f21b2647883868d8b2154362c8570d8b2054362c839070507ce0f989fc8b1f27fc2c7c9f90b1f15ac2c7c58f0d8b072438e46c38aca1b0e2b58a188b1b177c2c646bf89f21afe2808a18889f284c227c3ad089d1ae650086b78d361d82356ca130d5b0eb422846a38d32282a34ac3d30d2b255434ac9fd0d2b087c0f8469394261a4e23f869388221a3e228868f94b6113a345c8ff0d1723dc1c3414f829e27ea344c8e90d131a6c337452793fa149e29386fa83e307c44fe445d88ba2842343c9fb0d0f1794343c68f0c41006e4fa801b945e006a229c4531425006e00d89f484eb282413aca0704eb1db413a467d8cfa36fa32cc6591c151a1633e8dc08d0719f46e146818cb2383233fc9f90cff202c33fc56d0b1d19f66dd867d87be36f232cce070cb30f84704465393fa194e11581f08c93284c324c419089d169631b85a48c8308ac320c9fd0c8308ac320c2230c8308cc320c9ff0c831aa437c45c38b86374231dc5c31ba518c62e18dd48c4f063c313c6a102a9187e2c589f88c2f27ec30bc18d02a9185623f861588d62852308c3df07010d5600383548c1b1a84491460b8e4227fa0fcc1f913f90cb6413832d94260cb61968a0887570ed41d5c3ab05d90dee337837b8cf20dee1bd85a48c0f0eb40e546058fa618163e582a7854e281a0a8c15113f5027e2b7809f813e27fa2f9c7611401179e49f85e38892284a152c2a5140d0a8e1518a068bb7113c50945c5927e112e2258a12836327fc0d8c9fd03631af40d8412f8bde04be09789fc8b8737342e1c0051b9d16de1b883548b6b260c50845b3924a16ce49185b386ba16ce1b383868b6320f41c145af901a16be41083828b5b27ec2d6c0f50b5b04640aa418f831e16b635189fa8b5728542d5c9ef0b5727b42d5c2e70b570bec50c45a9864216a62a385a9863616a64fe85a98456169e4f68a148b4b18bc1c345a18756112219fca15067f27a419fc33f13dd167e3538a0a8b3b2494505459b91f2282a2ccc31b0705165e41883828b2b0e0c2cac6ad0b2b14dc37c45278a4e16362f683868b0f18c42c3c63b070d160641885819016216a1e9c95f07a7255c1e9c9fd07a70f4c50a457f8822113a2bcca0b0af31f2c491457589aa18622b1c32d089115462ea85518b7e0e1a2a6c5cb0a9b16ec1c34413882615364ce8a148a5f0564297c15b070914b64fb852d8a6e156a23bc477142914ae1f083848a53282c294c8f9125500f64fb803d807a1552293c9fd0a4f177c293c6ab0df514963e5852588ae14961808a068a4327f4290c12503ed147e3b08a0085530aa4503451d9cea3a12000c0011b35146e0008d988a3300046cb451780023652215c42b18b514562158c588a1b10ac62b45098856315227ec42b18a513d62158c50802b00545f2443d887a2f42279c43d179d13c621e8bcc89df10f45e544ed887a2f2221dc43b175d13ae21d8bac89d310ec5d544e788762ea2272c43b174d008e0118b9c89c7008c5cd4425884a2e02270c42516fd107e20f8b5689bf107c5aa44dd966e2cea26dcb37167110a62148b2a897b10a4594442388462c6a25dc4231631107620e8b0a8887110c57c44b988862bda218c43115cd12de2188ae487130e2455d44b587122ae2202c405155112ce2028aa6896339dc54944af941e25aa252ca0f1291128e5028784894328143c1449d941e1b0a1ebca0d07ad09d65018274836328340d8449b8ece2802010c02113e912661e089fc892b1aa424ac6b5091f07dc4fe448d843e07da244ca0b09131f2c492415582aa27ea23dc5dd08f7179c1c344798f7e11e6480892c88eb01dc23ac55508df13344fa446b942211764aa897e88b7095c50044598bc611662f9838688af281c22bc7c708af1f4c22bca0908af098c14f44479416111e3e3844791d2248a222c007088b0e64222c3b706a900066c880018002364a215cc4d08570e446274023884a008e5c28023804610aa212c41f084b10942224023884a008e0118b5a883f2cdc20fc41f1679109620f8425884a2d02222cb59088b2d845b5441f883e11162148b2c883f107c222c4231639107e20e841f883e2c3220ec443083b107457d444395e6110e57a805380a6110e28689f880a7014c221c50913e9005621e8015802a2f4a21ecbc5087b0ecc5e34015802a10f65da8bc2802b10ec00ac015176110ee5d1843b871e2e9200ac0150877109421dc02308772e7c21dcba108772e2421dcb8b08772cdc21dcb3f08772d6c21dc42b08772e0c21bcb71086f29145b9442b96c22db2011c4250047008c5a24425884a)) (q (ReplayFast.packedGroup 6 0x15d62ba89fa8c7f18fc45ec633070d0f4e07983d382060e121e1c3c307a70f4c50843a3874622f61d283849177122c45dc4871431085e3e7821691730eec45cc3ad12f922de0e588b78c0e22de1dd897c916b01ec0e84407880e2842459c9fb1167186c459c2bf0c31063e505818f831e248a458c9fb115f1a8430c48ad9246282a447c66f111f19cc447c2cd111d1f864fc87e180a61f8628387e091571b243fb48a993f622a62e78886914f132c4fa48a589a222962618a189147255450a48a180a6228602b858a913f1a64491489d86c20e1a44dc0531137141444dc87d13e922663ee81d2891b12344fe4897878a102a449c21f04b1089610f8225844a224e50a889393fa224e4aa89ec91230b3c1c3488f86fe0e1a230ca1508c310444ff43cb8796118623089f0911b117c446ca15111b08b4221488b845e222e11a860a8df327f437cc6bb0df314dc37c48898b922226282866e80c7181c031c06303a1221e38489fa910b1f1c442ca09110b014443e488380e60e0243fc45f10ff285443fc3cb10ff08b44f6487d8f8e21f63ca887b84c628223a9c5670ea715b41c145d18ba21d4e2de86c88d4f068c3a9455f8d4e157e350825883ff27dc0ffc9f903ff27ec0ffc59103ff162c0ffc1c303ff0a540ffc1ff0abf28642afc4c30abf157c43dc1c10c351d4e07b81d2895712ac4fa422d845a1d4e3a989fc90f3284443cc37708011a7e34f8a0a85671734159c5c703950aae15582b38566285a43bc4f710ef19cc43bc66f10ef175c2c3487593ea21d600b887594460072271c4cb09c7133c271c9fb09c703ec2714873821621ce03a860690e315e450345598ab227da437c62f0ced21b62aa89f690d71f1c50548698aaa27da271c18d029912ce04d8380887b066c21ec1a7087b27f421ec9550877163437d440596c22da200ac015004710f4011c023080b2ed45e0438987121016202843b896210ee548843b951e10ee259843b954210ee5128aa2804710ec011c02309c71384271cb7309c72dc4271c4e310d32e24434ca451715219e505886798be219e34f8c5c8e9b1d34433c9ff10cf21a4433ca0110cf33c4433c22519dd1d36433874d942a1d36678874d8e9a33ba434ccf110d308dc677486799e2219e1198cee90cb36c4432c3b51b65218e509886390c621964fc88659bae21961988dd890c73764431c32d1bad21466ff8851800e3802426ce17109b002470c484b909621364ff884d9426213672c884d8826395a425ce591097108472b480f901e284a409ce451027391c409c813103f0f2c50a48139026207e40f8a109093066c0e844498776112241dc231070504a6505892c824304a4090c121142d1e4e69187938eda34923c8cd350f2334dc3c8c7930f231e4450c48378b8e18623f8c9550b69029605287f181461fc604987f090531ecc0a748278df227f2412c6970e41205e4ff88178e52205a411c00507051abe20486af8782110a0d7c6af035f06bc4fe481f9c8a207e1e18e46903b39ac736481b8782102240bc6a90c15204e722881387a6391a407ce3d101f0eec71f47b58d521ed210cc21913fd046e2ac89f6822f046c08bc117142d0a161428a16823b0474407c12d070920361cd83849013072c404c1d510130ee4404c19f07011fe63fc8a14900b2d2c402c5491699200e03e82ec90032f9c400c5ef17d11ffe2f58a18894f129c4fa47fd80ee1ff64fb87fd93ea1ff62a087fd897e15623fdc2230ff7087c3fdc2250ff728543fdc9fd0ff325543fa4443942a110e1e587f485530a84154ca29055110c621884428fef24ac50547f593de28523bdc0fb03a50a2669182898ef6349213ecd3504fb34dc13ec27d05130a2450b47f39256282a3f8c9f90fe31f3c3f8c3810fe301cc06047ef93fe1fbe0d287ef811a086a3f5c5370fd7151c1c1419193e228520c7c191031f063c50047e9942a1fa64f587e9950a27c23f3c92714151ea63d48a088fcb088c3f2c2250fc727ac50a47e181761ce603b89f48aaf155c4fb4237846e1ce23efc7cb10a91f7639787dd8e6e1f764ff87dd833627f23edc69f0fb71a6c12c47d98df627f23ebc83f10b11f564fd87d589aa18623e7c08d0f9f025c1c047b994221ee61e989828f6f23a43dbc7c7124d1ed64fe87b58e521bea3d9c1250f6704641c247b18ce61ec633787b186fe1542226c44d14251cc60cd81d2846f08dc398c73113fd08e62aa8239807a08e626c8a06846708cc11cc2390f63280439cc73913f9027e508809f92a6261a04ec09d013f027c1c0473f8e7e1ec639b87b193fa1ec608c87b1835607e23d7c11f0f5f048c50b47ad93ea1eb625687ad94e212a21e5c3cb0f5b259c4fe47ab925a1eae54089248f4327e43d0c051017907de4fe81f7835e07da3cfca0b0f3f1b24492479791aa0e1a3cac7c70f2b1f4c02ec2c1141100c64fa8031803a00c6152803180d200c60b48384801f27d4007c05d001f285c007c031001f003c00e478f82620e122c9c59313f11e364fb878d89aa15523c3c3a90f0f09ac2db478591d61e161cf87858e1a248a210c41b0843108450a441b933a106e509841b883627fa161c2c314110b5616a8785945200823c1c9f50f0701943c1c06d0f0707e43c1c02d00311e064c28a1087970f4c1e5c3cb14210b564fa82d5805e0b560228018819f) (q (ReplayFast.packedGroup 6 0x39a473644b1954212c248ecaa3096119f6550867c92372a8c33e463b8c76388a2e1c5c31bd9245e2e18de68a2b14546f2441d883a2d42202c41d080910c620e84309097395442549159ca6212a1fece3507f90ffe71983fe8cb337dc32c46319b5218c2000cd8f000124466c680008a37362c28d490f9b12146a28ccd870a31242e6c285188a2f360c28b49099b02145a47fc8ff1aa923de47b8d3c91ff23dc69c43e787ce34aa47bc3e71a4d002e689800a91df344400543f79a1e0fda476cd0d07ed0fd668583f491cf34241fa43f39a0e0fca1f4c8e707d1108e68183e887cf108c1f348e788463412286ccdf0a19239666e850c8a13336c28448df99b2142227eccd709f9237666a84fc89eb334c27a48d999a213d2276c8d909d9139666684ec8847108c27248d98846333a46bccb711d9234665a88ec919b32cc47748cb996223ba464ccaf11ed231e65688f6918b32ac48f48c39952247a460c8c11241137665289208847108c26e48c1994e108e2118c88917f3234211c42318e122f62118c74885731242154867989610aa26dcc4709b5219662284da897b310c25e4863988212f225dcc3f0975214661e84ba8973214425c44b7987212e2211c423096d214661d84238846307a426cc230847108c60248139812108e2118bea901f2fbc211c42317b11d362118bdc89e72efc27944f1977a13c2277c74d09dd12d65dc84ee8847108c25a474d88462eea275cb9909d51a165cb84ea89d32e542744683972613a2273c68309cd10a65c784e68847108c21446839722108e2118b74883f108c5bc4405883e101226fc4df0809108e5b1842388462d3a218c42316a50e261c484308a3b39c428e46819ce61472258ca8f096119f654884b087fb0ff445e43ff87fe204a1fec3fd117d0ffe1ff880e8cb31964462463b8c76213232cc659118d18ee31d890a8cb319f4340463b8c76196233ecdfd119118ee6fd88508c6318c446545c38b86233228ac51510c518c634186308b8719f431d45158a2a170a341c6831b9519f633e8dc88a2b14546e3468390ca1a0a33ec74d0d09145628a867c90cb36bc468474d9b5a235a28acdab10c90f9e68083e68a1b237c460450991ca236227ec8e711b913d648b891089db246c3a644e5921e1396665891489bb328c48e442b8856230a26dc51511fd12f628689088977142449244b989fa249a25bc867096f30dc27a44b5976e13b2214cb8d09c9107620e84dc8847108c26d441d883a10a2211c4b50979107620e8422896b12ec25acb09096b12e425acacd096d12c625a84b189622a92401c3bb14251abe3578a108f0701843c14239847227da2d9c5b314151b162c086c48fc325f450847b7876a200a3d5c50b0fc1089611182248c1b18345054787800e1e1a087c0fb021d1b363db8a0a8c2b1b3450045b7800e16da287c4830c2911e623c8a0a88af1f2c22b441b80a6143a200c40114210f2e20d83ca8ecb1eac505401b80360082037c00300dd086e10d89fe842b08544ff40ef876603ba238c47114291c9639289fe8d1b1d94500439187221a323b1c92d1415168e3b18a00871f0e3c2d1471b8e3627fa38ec71d13fd1c7e38f89fe858f0b1c50442a18542281a4b3c4011421257e4f48a148b2316444fc401d803a27d200cc01913e9054e0a989fa829b05344fd46f58dea27f24abc97f1421252e4c38a108e471c8c4ff46fd8dfa27f237dc6fb13f91bde37b89fc87af0f0c1eb48cf8012233a2dcc3b30b7114c60018530912b0f8444a447388e62852109c21313fd1e763ce8a069103001c44044a9895227d2257c3c3095d096e12d8a0084b3096450046218c4227ea204c409142125264be8a10928b2604508494384aa280212bc257140111462288a128c37186c4fd46238c4627ea30cc61913f5187630e89fa9283162c4fc44ad895a27d205fc0bf13f124a62aa89f68abb15744fb40c1818227e2162c2c514110bb61da82ec85970b2c50442c98592282205ec0bd13f1156e2ad89f6803f007c4fa4017802e27d2291c92914150e361c685228f371e6c50347998f32281a448c37f11211af60d086bd8d7a27f249fc9ff127f0b3c49fc2d70e4524de26789f685cf0b9c49bc8fb14311e9e3d38a08884311fc210c48308432854210ca11084325444bf44138842104e20989fe926b282c49ac699126b248c49ac7ab126b238c36449239416248a3f6c3b50fd924ce480893392062862498ca0b12631f2c491492b942224ae240892b8782101a448c3611121207e4fd881f8b1a18821e1c3c3103d0da61f0836891b718dc46dc8db0cf51dbe354876e8583014c160c50705810e261c48ace90cf219c630492790ce318a492c86718c9248665c8cbc923f32e465f491d997232ea48dcce119c9245e6708ce6922b3384671474d8e9a33d2488c74d19ed243e3a68cf290cb21946da486390c6376a428c8511c05242e7088e12909b213470d480f901e3902409c8131c9124264338c6691ff219c63448f799723302477ccb9198523b665c8cc491cf338467448e599c233aa46fcce119d923763a68cf891b31d3467d48d790ca36da468c8651b7123364318ddc9197218c6ef48c990a23812463ce111c2923164268e1c9187219c63548c18e9a33f2425c84b1cb9008e0118be2917f203c72148bd9026392a00ac01517fd) (ReplayFast.packedGroup 6 0x28be38986708983130450c48459bc221164228de282fb05f41644a2d80a628b60b8866e94571884515c8910ced289e28289f494431694510ca21070d28962cb85a694470274388475b8b4a1c7a2fec951129508b61168a148bef17f42fb42b59ad20ad615a8d668bc31c742f0c5b90bc3178436145538eb6154e2a984ae944327fc510c75314430e0c510c6c10e49287e50a8a1f8c16287e38f8a1f85b6265250dca151437159c50dca1b0ea5287650d83828b332fa42ccc11d17cd0a2e6a2828b9ab60a2e6bb828b921e0a2e6d2828b92d60a2e318828b9be60a2e48b828b9b460a2e485828b9ae20a2e6b9828b9ad20a2e6b3828b9aae0a2e15a828b9a7e0a2e1c0828b9a6e0a2e1458d3486830d042cc45f78bee0e1a50dc5971437254c2d345698ad2286e04e8a1b876a273a507c1a1141f066c3054a0d9c5228361d18e26940b27e4502c7530b25280e11189fe93e7255c4f9c31910b515c62b889f38ad20e0a4f8c9fb13e318844f8ca6f0c3527be50589ef8f8227be42c89ef85f61d8a4f6c85118ed27ae37a89eb846a1bea4f4c6591229279e69189e784ca34920aecc1d02bb057460d46a594161a9635289e78fa222b23ffc5e50ffd17ae2f285eb8bd61b0a24ac90b092b37cc24acda3122d07de24a81f783ee27fa4f2c0ff13cb03c44f1c7b313c7261c0a7464584c20d52321c6450c87190c1c349dd8cde27761bd89dd86a21d9a176c25f05d90aa61548a0693b3165c4d849d393f2274e282894093a31f0442a49cf8b2e216a4e6c4d71251272615289c981860a7a4e1ca15138708cc23849c1983a270631f8c1a9053289c414c107105103364fe80cd883203360cd80cd8e6203360ea80cd876e03361dc80cd8f6600b60fc802d891e00b601680cd819a0e024dfc037137f132c0a7453d959214f601b8aca8a6714cc29ec53d0705118639684618e7a1182142cbe9050b049c5f3415993fe05660ac82858356086a13dc27b050926f626689288b2f20e42cb498d8ab6020e043808381060e023c7c7c10f1f215c3c7c2fb125d04be097878e8b9f27ec2e7c5cf131926ee1dd85e2937328244dcc0550e0525ce33b897390de25ca4dbca11136f24ec3b349b592ae26d61b2862089f713ec4dac5870ce9229e03b88a7914e24a204ccb73013302645b842879a6e0a1e1438d34936707d44d9c16703f126c642d89b19516215a381c703141126be2e089af8bae1b22455c5cb115716ec4554985930a1fda2ccc22f0b310e861d085e2935b04941e949ab8f6607c24d4c955104d269e3f589a792ba209a3b5ca070ed713343b5c76b0f3126960ce81d4818327e4060c073018303044d2c04703a1268e0ce81d2934322ec364499f91a60e1a077c0f501dd26763d989fc932f0e1c4cbc6b1132f18bc3914995870e2656364899592a21fd24c9c265095126462838688931f03340fc498d93f6263626588b0931703ec0eb498786ea261e1b78384920b38a4482c9051c4d121e16c84878916121e16e8487890e261e45d898792660e424c2ca8d0b39260e1cc898184e20d524bfc7c5141125f6448852292f71b243f349798d921f8a426c8910fb1048650381218ed60486266884c822f045c090c121070925d62d9878092e718dc1c3496f8a6a0e0a496c1bf091d24366a4890d9a8a2436496890c92db151450c493792a22622486cd5f121b356c486cd75121b35c4486c90f121b242c486cda5121b368c486c96b121b245c486cdf30c6123fe39488ff8e6e118247bc7f711ef0d744ab48c5881a231620b88c1942a230639789fe917f1cec45fc72b08c1224e2088893942a224e36487f4909f00d44fa446f88de281a426c7c50f3100de01b884d926e27d2038c071109b01e41c043e987d235ba416cd531add204e6a98d6a901f34a469d44e59a523502211c4e508451d763ae88c48f17322c46244dd9916137225cc4b918e512de25b8c7289df13bc6104789980e30823c1cc07184d13b65ed8bec89cf2f6c5f944b589ce12d2214c42909690fa642783e7909a0f9e1f383e987d213b62768783905a1d76409875d901e12e625c875d8f1613be3c484ef89de1d723a6c06b0f0513be3a684ef89de139e20f84e6883b224c50043898712107226fc38909bd10161c48404917b0e244ba484f871223fa426c38911ed0f9e1c483e687d30e241f444ed871213b2416c3891181204e1c488be901f0e2445e44b9871212e23c5c38910991e261c488128ebb0e24407474d87121d32277c38909dd139e1c484e688630e24218441f8712107a363c38912d9154e3ae89728a27213c4164427909e144a212c84f0aa50f76486878a87b725bc3c443a7934a1b1a11fc23f07b909de1d3827687b30f6c1ec430787b60c1a19ec42706791016202842492eb10145bd496d880a25d226fc4df12d910c62188b76883b10745bb497588622df24b6c41d16f9107e20e841e9097212c7324915922a39921fece2f07f9196671683fc8c63196471245c38c62170a4b5c6311bd500066bd8000922335ec488492d9af22442493cd4d1ac524966a58d6291df35346b2400b801634ca46bc8ef1a65143646b850c91cb235c47248d191a22392490cc831935219e6418c9c885730cc21546859866219a00ac015183113ae00a8c1689c313842754425884a1a12218c43116c9107620e8b64923f)))) (q (q (ReplayFast.packedGroup 6 0xb74160c4a90583014c160c65b058313dc160c2c107230b141c8ca190723097c1c8c0df07230e441eec5f507bb12b42ad42dd94120b7650382dd959e0b764fe82dd862a0b7613282dd85960b7625182dd83020b761ee82dd8f660b764c382dd929a0b7624782dd82a20b760dd84a48237282c08dcac1023723a408dca090237281c08dcacf0237285408dc9570237217c08dc6df02370f0c08dc46b023727f408dca1302370cac08dcab9023727d408dc44b02370b7408dc05302370b0408dc2c50237097c08dc0df0237060408dc7b30237046c256c08303e10b7650582dd95820b7647482dd94120b7650982dd86560b7655c82dd93ea0b7646a82dd91c60b761c382dd8b820b7625682dd85ba19e2569c3dd15a725342524acf82060dd61ba8644956b1e2425b4ab193ea2ac65098ab189062ac65058ab191d22ac65048ab188fe2ac650a8ab191c62ac646a8ab1832a2ac65608ab189962ac62e48ab188422ac64ab8ab18c4a2ac61c38ab185a22ac642f8ab185b22ac65038ab18dbe2ac62558ab195a612b2546c0770395167e04a859f93f6167e2cf8a8d93ee2a365058a8d95822a365098a8d88fe2a362418a8d942a2a364ab8a8d951a2ac65048ab186562ac655c8ab193ea2ac62658ab18b921862528c4d514a3281c528c4cb14a12a2e5098a8b89062a2e1dd89488d8f2d84363485f9226217a528c9f514a301dc3d7c4d70f5f132c3bfc9f50eff098c00b457788b21882169c2c305a7294416242d188fe0b465588a14812b0254168ca0b05a32b04168ca1305a30b44169c3ad03410b4604a82d194220b4650582d194260b4656082d19172068650981a18e1e178a04aca0b012b284c04ac47f012b120c04aca15012b2a0404ac0950343096c0d0c85b0343255c0d0c9db0ed102564fb8095941602562bb809594260256560809588fe02562418095942202564748095941202561958095957202564fa809591c6025646a80959502025611680958842025655a8095870e02564fe8095876602562e080958452025610f809593fe02562d280958342025604a82d1899a0b4650382d185a20b4e42a82d38fa60b4e3ca82d391720b4e16282d384c20b4e22582d383020b4e4c382d38f6626fa168c05305a3015c1bd41a19422068650981a19582068620981a1889622e204aca15012b284404ac8e9012b282404acab9012b27d404ac5c1012b27f404ac8e3012b235404aca81012b2a2c04ac843012b20fc04acacf012b014c04ac505012b13fc04aca1f012b09e404ac723012b02fc04ac0bb012b121c04ac0950343026c0d0c59703430684168c07b05a312ac168c31505a31dc4168c11b05a31dfc168c7b905a3281c168c08305a30b04168c1f305a30b4c168c2d10f5d2ae63ef8ab995722152569c26505812b464a58ad193aa1d92567c9f5159f12b4567cacd090d26564ca8a14959b1f441c648eb91f21fd22bbca0b0aef27dc2bbc9fb0aef23ac2bbca810aef23a42bbc8d50aef284c2bbca090aef0cac2bbc4210aef15342bbc6190aef1f542bbc4cb0aef281c2bbc9f50aef221442a428196e60a062bb8b7084f31c7c13cc2790e45099e13382818502182a512ca07144b1f0c3b549eb942a27ae4f58a24958b2b144ff4ac780ae05e2562c5a50e452b0e2fb86fa958323ac50549a581e6269255fc41311192af60d08abd8d9e0742119c32b141108b6119822c957723e455dc9af06f52ae64428a06956f09945034ab5942a1172559c41308952ac63e58ab190be1222546ca0b151b2a34558c98510bf275442f4aaf878e123a556c671155b29f43394aab8a0a2aae2e9866e9553059c1e94a7f86e629fa553c9330fe9075607c81d4954b27e4552c50512812a8e4fc8aa38a0a2502548c1c3143112561d1847681ef03dc4d142b79a920ade6af82b792220ade42282b79bde0ade6a282b795220ade6ad82b79ad20ade6b382b79aee0ade15b8495921e12561c284959b4a12561438494954325dc37d4a9f90b22a7e4e58762952337bc5484a9d82b6086254dc265110104361ce810c94071bac5014a559a6e295652a8d349533348c54cc2731a4925ae1158256892b34fc24ac96b092b355c24ac631092b35cc24a456f96e615be2b78b7093db23644f6cc2513db230c4f6c9ed191d2a5e1df8380952b378454acde315270cd4549c333070104361b8810d875e04360868644952321144864a599ad2296652c8d66951f0dc41c24963942a258e1c389638d92258e4b187f495171f8c545c91310bd124633e8491892212c2544c10103952a166918a858eea3492151c77311010a8615082a394a20a8a50bcd69142f359c50bc2b9142f0abc50b4a7f86da0e1253cc0fb039529de53b87e2932f265c4ff4a7786ba169a53acbe914eb11645f34a69845627f2522ca450c15299e1ae86ea850734dc141c2831a6929963e387a694c70ec417644938cfa124e24984b094c328b4530c66f14bf162405d4a458176291652280c494bb0dac1c24a538d921fda51dcc8f1475293e0d281d09497210c1c74a479262281a521c223142929066b48a41856e359a51fc745147b255437d45e1859e178616c85e09477230c46c4a3987660e8a51bc10d0709051e14f8147828e0e12519c459146700240974a27945a289e0288a278ba627d2082c105144f0404513ca270cdd) (q (ReplayFast.packedGroup 6 0xd458fc263163f01dc00b4b1d94162c763e588ac86c70d7c1b1c3630fe92c6e6058b1b981a2c6e6008b1b850a13b258cc6c514292c5e1ac8b17857e0e1a58ac8a50aad2c4e2ad8b13831224a2588c32d10a906663cc819983321e72587c18d12852ad65098ab586461922063c967018f031c204409d96e602765b8809d8ade027604e89fe8a572704295cb050a5513d646c84f589ea2ad66648ab589ba2ad63188ab495d318ec71544f189e22ba2037c00d00dd2c3613989f48c633074318c6391835170e6d285c38b8618c648b86308c3b186c30eca7d0c39128e50384a39412128e13284a2961704045464a998f662a660ce848e93cf2a644f3c9e713e92c2603a83808c6337cc3184b0797d22c1e2fb8be6860f0cac22a40db860e036a360c959131108be4ff822f8b4a08be4ff822f8d8208be38e822f845e156a582cc1d160b306c581c639160705944ff4b0193fe2c064ae8b0192b62c063a98b018b4a204a57fc22f0ab92bf61e3840895f71f2c5054af9873e178a57bc7cb14152a460e08a91927e2a4638e8a9185622a4257acdf315eb0ff457acdf10c750b8e4fe82e38d521bf216fc2df05c70b8c33b497f873e25fe4bf8a0a904714e44114af18e522bc63978af09047152c411c82301052bce3e58a0a8fa71f4c5054af1942a2bc649589fc95df1ca4577c72f15db27f4576c3c1142920361ca880c95d72504575cae30b2526f615889bd8cde26f633b89bd83922862486c7a913e91c264fc8709940a1c2640a894087f30fe43b344778e1227ea0b6ca1502db284c0b6c40d02db11dc0b6c16d08a11b1e50986c7881a1b1e1c984528a7b1a6c50544d7937a27da215c10b15190ade6e282b78a7a0ada1f3c53d07cf3714486428b9b8a0a2e29e828a821304241f3c4d707cd005600a842a8d0b0054342438989ae0e2226fc4d709bd10c626b8430883f135c20f44f389ae1b1a273c10909cd12d626b84b4880b101427948bd89ae22f21f4c10907d3135c1f4475d82121d7626b875c8b8737142e144ed821213b2318c53d0c6118ee29e863a922f371448b45159b8a1452277c4d709df042427744b989ae12e608484b895d304245ef4ae782122f82011c02317f52b9601c861895c708bc570c33707050fae1e183eb87d6255a22cc58d08b311642464adb95822b6e1cf8ad58d3e19da565c3bb1597104c2ed49758b2e25d61c189759336169a1a9c60d06a70d4c4ba4ac993f22b263a9859095671f0c42e4a8595aa284a52cc7c71415292631a8a498c522862119c0530467141c119c2330175287e1e18a1f92aa11da417c3ad03a51ea63d489f6902727fc409c71f10272a0c38e47a9899624a2320c7eb0c830e0c320c95d0c8111ce50a847388e211ce23987a9826a1ea620683848673217419cc7a906730c6c19cc33907051db618d876d85761db61c1876d905e28622aac9f70aab132c2aa46bd940e1af601086bd80321af601b86bd8eda1e62078c0f10d7b03fc1c244eb8b9a204a270c0610709121e508848790f2121e1818486886f0d0442d41a7834e10de35e89fe802b008c00ac4eb002b300c00acc01002b005421bcbe7086f29245f4440589ae10162028437971610de5c48437886e13822e6cd7d0b9b29646bf453d9c4214f65608e1e8047008c084c5cd021327d4084c53d021327ec084cbd7021304245ea45cd97ae17362ec8bd48a7b2f5429ec5cd17ad135e4fb84d79596135e56484d78a7a135e26b89fa802b2fe400a44e1917a13824f3c9e7143f2a14503494d94162536509894d91d22536504894d9582253650f894d8582253250fca0b143f238c50fc8d5143f025450fca81143f284450fc22d143f284c50fc47f143f2b6c50fca15143f0cc450fcac1143f2acc50fc46b143f27f450fc21f143f27fc50fc5a5143f22e450fc767143f112c50fc313143f104c50fca1f15c309e41c14adf897e286250fc32f143f0cdc50f4add876e2b3a559ca1515672844559ca13156720e4559c9531567027c559c5a71567200c5594adb942a2b6e1a68adb91f22b6e4a88adb8f3e2b6e429895e944328844ff4a5f80a6297a56cc4d512512b5e4fd8ad789962b5e2e4861895ab0eb42f14a3582a628d651a815495731674558c9d510ad2a2e397876893e3254c4ab494d875a253645c8a1091a7295c204489d833a0e123c3c8d30f0f22744c24095941602565608095812a1e1e474878794261e1e504878785821e1e1d6878787761d9a16cc2d909551ce65a5873981062d32377ca130ddf104c22845f585822822168c2d11411167e07c81d6895b044c3c3448786020e021fdc5c907f71ce415943dd9a460f761368d24872327ec1c8c6210723186c1c8c9f1072317341c84217842e27fa1c8c9f50723014452842dd8dde0b76519848e85a3014438142c194260b0619585e2832b1ca43b4411b87f61d9a04ac9f7012b025408dca0b02372b0408dc59f0237284c08dc4830237063408dc8e90237282408dc47f0237285408dc32b02372ae408dc9f502372a2c08dc44b0237238c08dc8d50237065408dc243023711ac08dc9fd02372ac408dc42102371d9c08dc95702370e1c08dc3c302370b4408dc85f02370ecc08dc5c10237281c08dc59d02371b7c08dc7d102371f0408dc11b058300dc160c4bf0583216c160c8430583276c160c4870583) (ReplayFast.packedGroup 6 0x8c2eccbf50bb3279c2ecc9fd0bb317645fec2851801279e1ee89e78046279e5fa89e78bb21e4e4008c0285131e4c144ca070513279c144c28914111a16616868497f727d45fdc4cd17f71dcc2534bf9829a2fe62d68a7e97e7208c0f844058c26101601b814c87bb2ed4202428985120f761ee89f4923b200c228491b93fe246e354891b8ea6182a008c91d0023004448d45b19bc216c62d88de28afb15f44ff4a559a9229566af8a559ac229566a78a5594aa350a57ccaf914252fbe1cf82c0919f23cc467457593f615d634c85758b8e15d2586ca0b161b0ddc586ca07161b1f7c586c32d161b2a14586cac1161b14f42bc488380f6220a24ac49514291dd63ba8b0c97db066c3bd4beb95822fae1c98beb8cde2fae2838a0897cb175c33742cd8cde0b3616686729533367c54cc7d31b390596462816582ca086244ac373112b27f444aca9914fd0bce179889497c724ec4404be187862f864aa840297bf098c1644bd586ee2f525eec1d7077521c634f887186ee21c25edc39307092f6607c838494ef2b04377475b93fe1d6e53b875b94361d6a5eacbd514152f5e350876897ab1f2c503417d82fa01725e9cbd117a729cc4b94bd18ce62f463378bd186b21692410c9f910432504410c8210db12f3e4a08bcf86262baa267c9f7099f133c49444d989b227da5e6c69f179b1a6c4a14bcb9a7e2f2e4858bcb9aba35c22bbc57713f52f262088450978f1cbc3834a038456280a5e2c69b0ed127b64ff89ed998e27b631889ec974327e45d0c8191741190611586418c8227f251ec9fd147b0d2c51e434393fe0d0e2d2834386862b125e1c7cf178310643884bbf88262efe208860a977b014c5dec505109f213c3bf4b4588262d12568cad110ad2eee3e3885497730c8457148a3843e228e11188a3914627f25dbc37f176f0df43914bb38c721c8a410c8210ea52ec64fe8bb1891e2ec63d98bb1825e1882514c021145328a400c43bb875a0eee1dd876690f7014c43dc23310f7142c43dc9f510f721ec00b4baf8a1628221a1c3430e492eb64fd8bad8f6628d25d5c76917571a345d5c69f04b916d62da8bab87862e9a5d4ca11175325542da4ba793fa2e9e4c681f4970b2e142ed4ba593f62e9601a8b58970f2e1c08e4b1d8ece2c761bb8b1d963a281a5d1c0531747015c4a044cf899e2e8e26c8ba393ea2e8e01a8a069743142c4a04b9f94162e7e47c8b9f933e22b24f4ca1513d3247c4f4c90513d12e760cd8b9d90922e6e45a888287b328241ecc17f07b30614169423d87b208f24bfcac112fd2c3e5878a009733103c50a433191c619da196c32d06630cc44fc4b9794162e5e0c68b9795aa2e5e4b98b5c972b059c0a84b9381e62e4e0d181d69723222c1c14b8f93ee2e3e3f5855a971b15045c6c53b0d7d2e1e00485f6970b117c2044b8393f62e0e0a78b8382aa2e060798a7e96ff1ecc5bfc11d0df52df64628b7d91fe26725bdc48316f71ae450545af8b5e250205cc05301711a26285868896f3208c0fa4b7783c6164a5bac2ef14312b0e56189fc81730cb405cc0b912812dbe10d8b6f83061c425b6c21916db038410d4b6b9aa22dae52a8d4e96d31fac5b4c9fd16d3208c5b4c7b303f12d9e56082c096cb2c9405d4b6394262d8e5658b6394b61bba5afc22d04ad2d7631a8b5d94922d761738b5d8f7e148a5adc9fb16b713345adc4cf16b7281c5acc37702992d5e0eb8b0980fa2c225aac9fb16ab18645aac69f16ab1a844a14b5388221fe251ec95b0a4d23065608b42825b103c096c419118104960968125824a28f25a8c0df05892a1e4ff8a878b4a2a1e3a98a878e4a2a1e543871c846714141194b4f8b4a19c24b5c47f12d52d2623f8b4989062d2622e8a14968f29640c74b4588222b125a1ca0b16871f1c306497f92fe22b2573c39f14112b861988094952323a45054a7d93f229f61968ac894c327dc530c5470ab5178657089fe857f0afc2f049bd8ebe26f2167c2cf152108be1a4822e8c770cc453043fd8c760ff2011c023182917660118c12880b101457341158bb2045608a89f486630cc4509497592ea285216ec3c305b91e1e4708786819b105c06649e593ca27ea455ca7d11552cc65988a0a846708cc4fc410581f60412513c69f144d20a641489fa92f725ec50546b78d6e280255ec8031579298e1818a62947f28fc4fe45a9845a16a21fcc80307f12b761cc8adc946b28d44fd4a2d8d3e28b24c2c9851415124e24989f4968324f43f64b3f81a2114259ec41508a92cee1e48380967324f459bc95513112cd61e383849667105c228499f91c2267a598c7c71663248c598c8e116631b244c2480f9aae203e6ac880f901e354241acb31140116c641a85b096631a8428f479393ce1e4e3c98a08965f206442a436f824a0dbe1b78150965b2804596c7290d192cae4fb8b2b89aa24a251cca390d1521b626a886c965331b4594c1a718dd26ae4d589fc8c3b18744fd4b27899a2c9e26c801a901f353c407ca55101d2c960298b2580ae19ba51eca3d13f92b8653b8ae18b4e2b862d28ae192a62b82047c08f0965146e28d8b258b862c966d18b2592162c9628c8b258b9a35b24dac9b512e52c8e0808b23822a1882590c2bf16430b3c33b452b82c214aa4d4c9a913f92b8638f8ae184f22b8258fc9f5163f040458fc051163f))) (q (ReplayFast.packedGroup 6 0x154c3aa4ae38d062b8e3288ae3917a2b8e5a68ae398822b8e5718b7295a3282c568c7cb15a130166638c0597ea30166078c05985e30164ff8c058c6230166148c0589b6301661d8c05992e30164658c0591be30164768c05986e30163288c0589e230165f88c05981630166128c05897a301661e8c05992630164638c0591ba30164738c05987230166a48c059abe301600a8c0591a2301646b8c05924e30164228c059bde30164078c0587e630166168c059a8a30166288c059ab630162118c059aee301626e8c05800230166028c75896e31d66ab8c758f1231d669f8c7589da31d61418c7598ea10a24f3c9fb13cf28044f3c18d13cf279c640c1d9146931fe34f867498fb2e9450342c58fa60b12148c29106d131ee1c9844a8573282415ccd7f0573285c1f342af865a215208bcd69022f359c08bca41022f0ae408bc2af022d0a2e6bf828b92220a2e506828b8cb20a2e504828b952a0a2a63cc68309e131de48a881c94e31e74538ca710f3531a615a83e68f23040c3c8c3d30f231ecc3c8c3cf091d16c654a85b1876a16c2328c4df18d115ee503857b998e15ee5fa857b981e15ee617857b93fe15ee318857b985215ee26d857b987615ee64b857b919615ee46f857b91da15ee61b857b89be15ee341857b89e215ee5f8857b981615ee612857b897a15ee61e857b992615ee463857b91ba15ee473857b987215ee52a857b802a15ee468857b91ae15ee6a7857b924e15ee407857b87e615ee616857b9a8a15ee628857b9ab615ee211857b9aee15ee26e857b800215ee25b857b8f1215ee276857b885215ee1c4857b96e615ee5b8857b8af619462b9879085471c8c151cac505471944151424b846e092e12585a28517315c145c28b070931d6624838898e729b42254c43988613b254ec43108510e7620b8a9c872f0e741cbc3970f6503fe4fd80ff829e03fe0a680ff81fe1eca28ac9090a2931663c18c5990a2316661f8c59991e31664618c5989fa316627a8c5991ce3162638c161070929360f88a4d949a07ca5b2c32b16c931b62148c6c98df01241c04c6d884631b62768c6d94521372635c4f118d31a0c634c4e918d32e2c634c56f0711242e4858c3298cf10a42764c659582319647b897298c71a6441b4c61806a115a62fc4d51251317634b8a8a984f2f54456426f940e09be1378c2786060a7a535cc27141520ae225882b94d61132289c5131055315e6bf8c579412315e0738c579482315e5068c5698b72d2c62dc8231699314e3c48c5387e6314e25b8c53985a314e26e8c539a8a314e2118c5288070f24201c3010805078e0f1867298b330e462cc3f318b3350c62ccc2d18b3356c62ccd3f18b335dc62c42a9940e0aa618082a98552100a57ac91715eb145457a4c599aae3012627cc4f0ced315e1f3865898ab26645624c539ac231462728c519aba31461448c519aee3142008c01113e9269e4fe89a7934e0e0a628c0010a35313e53d86788afb15f41c14c4d9aae313628a8c4d9ada24264848bf685c7209c171c36505c5312e46e8c4791ce30e2321cc1d0c87190c60d4791940e1e466a787918f22311a51dc85114770fcc51dcc3f147531265b98c49811e2dc2623cd5b17fd31164288c3e96532374594c8d91653239c594c3f3165330e45944c43871210a2295cc1d0a5714ac60d4c41969631062a58b4c97b30fcc61644d389a60e325dac11317b12ca661683e6953315f45b84a298f1212da4b4ca2913e925864fe89618fd625864b4882691d72854475cac511d7258447549ed806a05321fece3107f9248656589948e431a64390480f965227b2144c289101d13c65da84f089eb2ca427a42b795320ada145ca99051504265948109976a04261448108896b2ed425a4429976a10a2005c28900150fa614483e996520fa65da83e889cb0a24272475d96521d765da875c89df2ed427748d78512235a25ccbb509732ca425c44b7965212da00ac01512432ca449048679652219e00a8866987f2ca463b4c2d851234b25fbca991b41008e0118c2c87bb0f745fb4c2f804630ba61ecb2918f530ee5948c7e98730a246974c37851234c2619ca991b4530c654c8da497eb0f745fa4c279c6227a2611c03502a12ff66ad8bfd9a7e2ff66bb8bfc984303d4610c10707090eae18183aa983f130c60fc4d1183f171c60fca490ced1e1e456878791661e1e3c3861a91a7234c20348178822205a2becb730afb02642be4c1988fe285216ac9f505ab011416a43ab84d20eaa154c0cb0551305e5778c178a5e27fa31dc69f0c7520de41b89fa982b0cac3d04bcb93ea2f2e1358bcb820e005a4b2ca1512cb1d144b2c9650b4d170e2eb85c38b820e1a1f3ca9907cf35241f3cd4507cf35841f3cd7507cf243c1f3c00107cf170c1f3c3e71797368c5e5cb6b1795304e1e0848e98131ecc4c748af915e27ea5cdcb9b03a1301e11b85a28f2f238c3cb498f931e123a602cdef180b211428d4bff9a7e2ff66ab851b9532146a4f3ca0113cf063412d451b9ae6146a342c8050d0b1ce44fe443b887627f22f4c1270bd317a44fd44b3883e12ce1c484b3896212ce5b984b396e212ce04e84b3808a12ce25989f885430a8450345d98fee176616686c8802b008c00ac685002b00542ecc63113fd005601180158d0a005600a85d982ba30d2011c3dd0047) (q (ReplayFast.packedGroup 6 0x6fe58581bf941606fe3cb81bf892606fe27981bf876606fe46a81bf93ea06fe2e181bf958206fe47481bf941206fe19581bf889606fe20981bf8d0206fe23f81bf9c9a06fe73081bf94d606fe6bf81bf950206fe00a81bf93ee06fe50a81bf88d606fe4ab81bf93fa06fe65081bf850a06fe46581bf97ea06fe28681bf842206fe56e81bf837e08c64ff8231998e08c61bd8231872208c646f823180a608c6282823199fe08c6005823191da08c65c58231986e08c6341823189e208c65f88231982208c6614823190c608c661e8231992608c6463823191ba08c64738231987208c66a4823191de08c611882439946090e3b282439aa2090e3ca8243856e090e1328243985a090e1f98243901e090e60582439806090e265824385b21892118c35104632854118c85f04632754118c9d704630c4c2f041bf88fe06fe50a81bf88d606fe4fe81bf843e06fa108c9110423271c50341bf8b0a06fe39881bf882e0f4a04ac0950de5049e1088384812b244404ac9f7012b0acc04ac93b012b24f404ac6d1012b1b3c04ac9c7012b281c04ac095024f0714093c8a7024f01ec093c1bf024f156c093421195ba2822093c421024f11fc093ca15024f27c4093c46b024f0844093c9fd024f08b4093c243024f087c093cac5024f0d0c093ca35024f27fc093c999024f0e0c093c12704631694118c387046308c42dc40959222025623f8095856602562108095938e02565038095812a091e16782479252091e2ad82478312091e12382dd94160b7638782dd8d9e0b7636882dd92760b761dd82dd942a0b7616e87af8fee1ebe3b287af8d221ebe34e87af8f821ebe3e387af94121ebe58f87af95ba1ebe2b987af97261ebe2c287af870a1ebe20b8c7a8ae727fc2b9c5a50ae719c42b9c4f70ae728642b9c74b0ae70a3439242dd93ee0b7648882dd88fe0b7650a82dd94160b7623582dd93fa0b764ab82dd85660b7621082dd938e0b7650382dd812a0b7616782dd8ab60b7612382dd8e1e0b7636882dd927a0b7649d82dd87760b7647882dd938a0b764ea82dd93ae0b764cb82dd93620b7642b82dd8b0a0b760cd82dd94120b763e982dd92320b760eb82dd84220b7659282dd87a60b7612f817c859f282c167c70f059f1b44167c93b059f2854167ca0b059f11ac167c957059f27f4167c2cf05bb1fdc16ec76505bb1a7c16ec69b05bb1f1c16ec25b05bb282416ec21f05bb2c7c16ec9ff05bb08cc5a742cf93aa0b3e42b82cf85ba0b3e48c866e812b27dc04ac911012b282c04ac70f012b1b3c04ac6d1012b24f404ac93b012b11fc04aca15012b2b0404ac5c5012b15cc04ac095059f01ec167c1bf059f156c167c2cf0f5f091c4a642cf942a0846235821187d608465bc89fc812b0acc04ac911012b27dc04ac9c7012b281c04aca0b012b23a404aca09012b2b7404acb1f012b108404ac797012b2a0404ac70f012b0254108c247042324a4108c55b0423131c108c41304230ecc108c4210423282c108c76504231f04108c211059f27fc167c417059f16141c242118b4a08461bd821180a608462828211892e084605e82118b72084610882cf927e0b3e17482ce812b244404aca0b012b108404ac797012b0ecc04ac2b3012b02543d7c94d0f5f27fc3d7c4170f5f0e142c2c47f0b0b28542c2c46b0b0b0fac2c2c9fd0b0b066c2904573922615ce558895687231a6c54542df942a0b7e3a287f885bb297c42d42b393ee0ace48882b388fe0ace50a82b394160ace4fd82b38d320ace22382b388420ace4ab82b388d60ace56b82b38ece0ace50482b393fa0ace4fa82b390060ace19582b380ee0ace1c882b3957a0ace15982dd8faa0b7630c82dd940e0b7626182dd89a20b7616e82df83a20b7e0cd82df93fe0b7e4ee82df8f5e0b7e3fb82df8cee0b7e16f8573920215ce4e2857393ae15ce0e48573943215ce30585738b0a15ce2b98c148f5f282c3d7cac10f5f221455c42dd92220b7623f82dd942a0b764fb82dd93f60b7621082dd94160b7634c82dd95ae0b764fa82dd80ee0b7622382dd94120b7602882dd8ece0b7640182dd88d60b764fe82dd85660b763ea82dd940e0b7630c82dd8f5e0b7608982dd957a0b761c882dd87d60b764f882dd92ae0b7649d82dd927a0b760dd82dd94660b7616e8ae1891a2b861238ae1929a2b865438b6495a72bcc4564acf991230da04acae1012b0254567ca81159f238c567ca5f06f5213e4fa884f80a2213a2feca110bf9128e18a84a395a6128a4e3c483138f255c4e3c47f138f28544e3ca0b138f2bcc4e3cab11945244650089118a3e244634d8a0a875f0ebc56745cd938e2b12000c911000300042e6c5cd1ae931a65048c699afe31a2411c8230ab93026029805c842f27f410bc219042f085c604c17f181132be1c98a08995b18fc10c4cab941632ae3e588ac9953111c5044a539416294e4378a52994f30946224ca58f822862382c1150e0b08cc337437986ce0de61bc870499471f2c3b24c9d941632763e5859c92df19cc4b7ca730ced150e2a1896e9937201c64dc81107052fce3f58bf2991b07042ab49f193e22842629c9d91411190e4ff8643998e190e3218c5391b2314a645c32d14bd322646f88ec947730b451dcc25147531b61c48c6c990b27544d84c83876e072a28ac5151be131d65988a088aa7) (ReplayFast.packedGroup 6 0x11fc16eca1505bb30d416ec68105bb328416ec24305bb230c16ec21d05bb1c4416ec4fd05bb18e416ec8e705bb19c416ecc3905bb13dc16ec50705bb352416ec24705bb0f6416ecd5f05bb0e2416ec3d305bb000416ec42905bb0a1c16ec4ed05bb316416eca6b1cc1085e48882179416085e0bf82179946085e5038217837e085e1598217812a085e40182179616085e4fa821788fe085e50a821793fe085e2d2821797a6085e34f82178d32085e10b82dd822a0b762e182dd83a60b7651a82dd80120b764cc82dd834e0b7603382dd85be0b7638e82dd930e0b764fe82dd880a0b765d682dd95ba0b7650482dd95fe0b765dd82dd9022276210bc911042f11fc10bc9f7042f0acc10bc1bf042f05fc10bc095042f282c10bc253042f328c10bcd51042f281c10bce4d042f0b7410bc21713f90b7650a845c84a72854129ca0b04a71f04129c83f10ad085e50582179006085e585821793ea085e4ff821797a6085e34d821799fe085e6438217986a085e34c82179806085e14282179942085e2d282178ce2085e28282179716085e27b82178d3a085e3488217942a085e3408217842e094e03d825396c2094e1238253980a094e5358e60848f2d2c123cb4d048f14fc4b642179416085e40182179616085e4fa821793fe085e5e982178d36085e67f8217998e085e6438217986a085e4e082178d32085e6018217850a085e5fa8217981e085e614821790c6085e61e82179926085e463821791ba085e47382179872085e011821790ca085e61d8217992e085e00a821791ca085e46b8217919a085e46f821791da085e61b8217924e085e2d282178ce2085e28382179412085e56e82179afe085e34e82178d22085e50a82178d02085e55e8217934a085e5b08217842e091e328824789e2091e5f882479816091e407824787e6091e6168247856e091e5358e60842f2d2c10bcb4d042f15142b9417f837e05fe159817f922205fe04a817f900605fe585817f93ea05fe4fb817f88fe05fe50a817f941605fe726817f8d0205fe480817f920605fe4d7817f848e05fe003817f927205fe1ab817f88d605fe730817f93fa05fe650817f94d605fe129817f848605fe10f817f833605fe424817f916a05fe10b817f8d3e05fe34d817f8d3a05fe48c817f84b605fe167817f816205fe050817f90ae05fe225817f8e2205fe10e817f906205fe0bf82dd85b20b765b482dd89ee0b7656f855c842f27f410bc677042f111c10bca09042f0cac10bc44b042f2fac10bc21705bb1ecc16ec63905bb263c16ec7cf0439094e488825388fe094e50a82539416094e4fa8253935e094e48182539202094e4fb825393fe094e12982dd8d3a0b7648c82dd859e0b7616c82dd89ee0b7650c82dd897e0b7625582dd890a0b762cb885685b327d416cc67105b3129c16cc4bf14910b3e421885684a727fc129c28504a727d4129cc8704a72444129c9f704a711fc129ca1504a7282c129cc3504a719bc129cad304a7111c129c50504a7281c129cd5104a72824129cd7f04a72e2c129c253059f01ec167cb61059f316c167c391059f33fc167cc05059f229c60142538cde094e28282539716094e488825395a6094e6a88253940e094e6438253802a094e663825391a2094e61a825393fe094e31882538046094e43282539876094e64b82539196094e46f82538016094e142825397ea094e4fb825388fe094e50a825396ca094e4d2825384a60b3e5b082cf99fe0b3e47682cf986e0b3e49382cf859e0b6627882d997e20b6660882d998520b6643182d9987a0b6664982d9918e0b6646e82d991ce0b6661c82d9856e0b6661682d987e60b6640782d998160b6660182d9899624a2167c651059f2b8c167cb4b059f2d34167c539139d091e50a82479416091e40182479616091e4fa8247990e091e36482478926091e12382cf88ba0b3e40182cf96160b3e4fa82cf935e0b3e4fe82cf84860b3e10f82cf83360b3e42482cf859e0b6634f82d98d360b6648c82d984b60b6605882d981420b6605982d990aa0b6642b82d98e220b6618982d990620b662d282d9894a0b6633882d9929e0b662838512859f19dc167c9731959091e61a82479382091e011824790ca091e61d8247992e091e27982479416091e50a82478d92091e4d78247802a091e42282479bde091e72682478d02091e4ff8247998e091e2d2824790de091e47282478ce2091e34d82478d32091e48c82478a0a091e283824799fe091e601824788d6091e5c582479412091e6bf824791ae091e4fe82479942091e3418247850a091e465824789e2091e5fa824791be091e5f88247981e091e47682479816091e6148247986e091e6128247901e091e431824790a2091e1f98247987a091e61f8247985a091e6498247991e091e46382479186091e46e824791ce091e61c82479a92091e4778247859e091e12382d994d63982123cd49048f0f9c123c643048f0ad4123c4ed048f091c21442cf957a0b3e42b82cf93be0b3e4e58ac4837f24440dfc421037d091e03d824796c2091e342841e848727f4121c21f04871064121c41704870334121c19b04872e74121c3d304870f542904231981628ea108c803094506fe04a81bf990e06fe61a81bf86a206fe4e081bf804606fe43281bf987606fe64b81bf856606fe48881bf9006))))) (q (q (q (ReplayFast.packedGroup 6 0x237c10ccb6104331dec10cc18d043328d410cc1e104332d2c10cc651043313c410ccbf10433302c10ccc25043312f410ccc3d0433324c10cc8c70433237410cc3f7043330dc10cc1230433047c10cc845043337bc10cca0b0433072c10cca8b043333fc10cc9e70433239c10cc0d30433035410cc0a1043302cc10ccc3904332dc410ccb8b04330e2410cc429043313b410cc789043312ec10ccc3f0433323c10cc8c30433236410cc3f3043330b410cc2b90433296410cc6cd04332eec10cc8110433276410cc9b104332e7c10cc9cb045d060e04a818393f6060e0c681839006060e215818381f6060e4fb81839582060e336818386a2060e509818388fe060e505818391d2060e504818380ae060e1958183958e060e22581838306086610c826195e609863ca8261940e09861308bac812b244404ac0950b7328442dcc483142516ae2d685ab97f216ae53f8828894b12942d5c41f143115f62be89f48b0b04045d2457d894a06f22b9c9fd0ae71ecc2b9caaf070902564888095812a1b8a2a5c54b070514d66a485359abe14d60008535941a14d632c85359a8a14d662b85359ab614d61c285359aee14d61438bfe8a273784289cde30a27211c289c841143113d61da84f3969613ce5a684f3988213ce29c83828957001c4e04095812a284a249c5870925129627b84a58c6a19c2251cb0b09472a34251c9fb0947177c591449389ee19d2245c7370ed112164218485907e121650c848585ca16aa218c6131251107e25f841f8a861572140cb7105030a042be43e793ea0f9e23f83e7942a0f9e50583e795e60f9e5fd83e799460f9e23c83e78f5a0f9e16789a0871f03cc4d142d998ce1e22159cb610861094e4028ca0848f0324150421993ea086650a8219941608663cf8219859e086610c82478422091e25382478952091e25f8247898e091e24582479266167210cc9f50433282c10cc4cd0433328c10cc7ad04332b3410cc9010433240c45d4095812a1f8210bc1b7190106f64fa81bd859e06f642a81bd90ae06f641f81bd943206f625f81bd8aba06f60de82178a6a085e25582178622165a0dfc9fd037f16940dfc63f037f27fc0dfc21f037f066c0dfc243043105fe61a817f97ea05fe607817f985205fe431817f987a05fe649817f918e05fe279817f8d0605fe278817f97e205fe605817f984a05fe428817f987e05fe647817f918605fe27e817f91ce05fe61c817f856e05fe616817f87e605fe407817f89ea05fe04c817f953a13b204ac911012b108404ac1bf012b0acc04ac911012b02540bfc80302ff2c2c0bfc9f502ff321c0bfc9f702ff11fc0bfca1502ff282c0bfce4d02ff1a040bfc17f042f328c10bca07042f354410bc217048f001c123c359048f24e4123c357048f11ac123c7f7048f1d94123ce61048f27f4123cca1048f1a7c123c69b048f1a44123c69d048f1a64123c7c1048f1f1c123ca6b048f0a14123cc03048f2824123c32b048f091c129c07b04a72d84129cc5b04a7094c16cc24305b3087c16cc19b05b31cc416cc44b05b303cc16cc39305b30f4c16cc7b305b3261c16cc9b305b326fc411425399fe094e48882539416094e65182539aa2094e503825393ea094e4fb825388fe094e50a8253986a094e4ff8253980a094e5c582538166094e28282538b02094e12d82538952094e16c8253845a094e42182538aca094e4af8253871e094e4a9883a848f33fc123cc87048f30d4123cc03048f0a14123cbf5048f303c123cc2f048f2194123cc3b048f325c123c015048f232c123c50d048f235c123cd7f048f2824123cb0b048f27d4123c849048f2694123c9ff048f331c123c631048f237c123cc29048f23b4123c863048f30dc123cc3d048f249c123cc93048f231c123c8dd048f239c123cc39048f0adc123cc2d048f0fcc123c80f048f302c123cbf1048f13c4123cb61048f1944123cb4b048f2d34123c24704a714fc129c4f705b1085e48882179416085e0bf82179946085e5038217837e085e1598217812a085e40182179616085e4fa821793ee085e23f8217942a085e10b825384a60f9e08a83e791560f9e2e183e783960f9e39883e783a60f9e00483e793fa0f9e0d183e7930e0f9e3fe83e785ba0f9e1f3841f8d3e107e267814c87cf282c1f3c96f07cf21dc1f3c7e707cf18ac1f3c7d11949094e488825388fe094e50a825384a60f9e4fe845c87ab13dc1eaca1907ab12fc49442dd8a76156a129c21704a70264129c8bd04a70254129cc8704a730d4129c9c104a7008c129c86504a730ec129cc9704a72444129ca0b04a705fc129cca304a73544129c1bf04a7200c129c01504a70acc129c47f04a72854129ce4d04a70a14129c21f04a72124129cbf504a71fdc129c69f04a71a6c129c69104a71a74129c69904a7096c129ccff04a7094c16ecc0305bb02c416ec0a105bb02cc16ec0af05bb303c16ecb8b05bb30a416ec68305bb218c16ec4f105bb30f416ecbf105bb324c16ecc0b05bb233416ecc2505bb143416ec85105bb235c16ecc3f05bb323c16ec8c905bb142416ec8ed05bb30dc16ec92705bb117416ec28505bb026416ec8bd05bb1a0c16ec4f105bb2fc416ecc0b05bb244416ec80305bb1cc416ec19b05bb2d8416ec21f05bb354416eca0705bb2c2c16ec9f505bb321c16ec9f705bb) (ReplayFast.packedGroup 6 0x277603d89dd80e6277623a89dd940e277650589dd93fa277634d89dd8d7227761c889dd8ed2277650a89dd845a277609689dd918a27761c089dd931a27761e889dd9356277656e89dd9412111a4e0ca13117126ce50589b3942626ce38789b3801626ce2ed89b3942622e24d2c69f029d13962f184e5889a13960dc84e5881a1e42144c4e50511009e01380bc871b13fc1c6453d8a7a309a4d1c0770f41234e31588d293431334494497985ba29224b6ca0112db002c4b6c22b04b11ce632887398af2281a04dc8bd0137137c04dcb7301372dc404dc09b0e7111b66bf846d941211b6718846d9bde11b628e846d9c9e11b6328846d92d211b6236896d8a6a31da4b5c9f712d7132c4944969942a25a615b8a6a92c330944b0c78312c32c144b0c59918cd257e26689288aaf15042abc4bf0aad1dae3b589f4929f12543fb4909843e301a030c0610435145e3a885178e9e2292275c90909d713ac28b493f87861942270c9ff09c30f24270c3c709c31f3c270cb6f09c3138410d49118fa62152487c9f711db135449448e7914e27da470c3cf0709234e1c088d3952a31a2098c131091d045e6bf81179412045e08b88d382d2234e6b888d39a6a234e48588d39a7e234e48b88d39aae234e6f988639ada218e28a8ae88a2f145c5fb44db985e136a011c02310c522ee617886287bb0f74608486587ba303a273cbf5181d12d625a84e6885310a427345198a3230ca1fac3f51871136e26d8c3a90c7219461d44bd897a30f2278c863187913a627484f0915f1a64457c69f02a922ae34f8b9690ef0e7c63242bf85ae0afa2ecc5d91415217e5d5825690a31f7c50546bd92d21af23c3c7871415107e20f89f68f231e444fe42a985522842420c30b12c120ee4558a0a8b7316e450545858b0a27ea16ec2dd13ed20ae6518a0a8807100c5084829982a27e2411c34514791ebe23f8bc88f5b25ac500477b89962d6a388c03515c908461ab82108dc729344fe46839056284a202c69f080919464698a1085ab00bc16a464390062d8a224c32d089116e647088ac8017282c005c5b900171a6c005c00b0a3d18ae503862b9aa218ae1418bfc876303ec1d8c07b07630ec40e545e1991e17866058ca68017284c005c00b0bc3120c3b345b9942616e650085b9801616e624187668a3713d434244ed9abe13b652a8d508977282425dc05709770f64563449b897630fa248cc27115d0fde2cb897887e724cc0c843e7865a112a005c00b13ed098650a846a843325444ab400b8016086604a821990060866215821993ea0866265892883c3243c61841bd91da30da0c1c9fb0307074c0c1ca350307069c5bf411f93aa1d8a005c00b023f1ae4505400b812a002e401800b93f6002e07d800b8016047e215811f823e060e0c6818393ee060e4fa818396b624a2091c49113e9047e235811f942a047e23f8a1280170254005c00b023f198408fc51f023f047c091c4831425047e08f8123942a048e23f8a12823f025408fc00b023f198408fc66b0431002e0c1800b8016047e500811f8d36282a005c0950017060c005c69f0017200c005c9fb001710ac005c9f5001703ec005c9f70017002c08fcb5b1251002e005811f942a047e23f8a128017284c005c9fb00170254005c0fb0017200c005c9fd00171cc4005ccc700173284005cc870017300c005c28500172fd4005cc0f001730bc005c9ff001718c4005cc290017136c005cc3b0017325c005c8cb0017237c005c1830017282c005c69b001733fc005c8ed001730dc005c69d00171a44005c9f700173934005c66300171994005c69f00170054005c8d10017002c08fc42b023f1dec08fc1cb023f2d8408fc681023f11fc08fc3e7023f281c08fcd51023f28d408fc9e7023f249c08fc11f0247048c0dec1e1037b034c0dec0d5037b02840dec0b3037b2d2c0decb71037b2e2c0dec651037b0e240dec4f1037b10a40decbf1037b2c6c0dec4ed037b30940dec789037b12f40dec4bb037b30f40decc3f037b324c0decc8f037b231c0dec8c3037b23740dec8d9037b239c0dec3f3037b30e40decc2d037b06f4130ca6b1cc106f66a481bd9abe06f66a281bd9ab606f66bb81bd800206f66f781bd908a06f64fb81bd857206f628d81bd94b206f66ab81bd837a098669f8261871609f20c1c18304c3147c130ca1504c311fc509422f941608be3e588ac830727ec0c1c095030703ec0c1c803030727f40c1c731030727fc0c1c183045f2804117c72f0935060e0c1822f8906284a0c1c9fd0307060c10cce4d0433025410cc9fb0433063410ccca10433321c10cc015043303ec10cc803043327f410cc7310433331c10cc8d10433300c10cc28504332fd410ccc0f043330bc10cc9ff043318c410ccc290433136c10ccc3b0433325c10cc8cb0433237c10cc00b04331dec10ccb6104331a0410cca130433398410cc47f04332b4c10cca6b043314a410cca070433354410cca350433078410ccb4b0433194410cc4f104332fc410ccc0b0433309410cc4bd043330f410ccc930433231c10cc8dd04330fdc10ccc370433249c10cc9fb0433025410cc0fb0433200c10cc9fd04331cc410cccc70433328410ccc870433300c10cc28504332fd410ccc0f043330bc10cc9ff043318c410ccc290433136c10ccc3b0433325c10cc8cb0433)) (q (ReplayFast.packedGroup 6 0x3984013c5e3004f05ec013c3d3004f009c091c1d1024722d4091c073042d009e50a8027908a009e5c58027998e009e6438027986a009e27380279852009e27880279926009e463802791ba009e62380278046009e64b80279196009e46f8027837a009e00a802791a2009e46b80279aa2009e4938027940e009e6bf80279412009e50580279426009e38780278016009e28e8027836e009e0cf8027842e009e1da802784be009e5318027804e048e72681238fa6048e535812390ae048e0bf81238246165a10bcd7f042f352410bcd5f042f0a1c10bcd43042f356c10bcd77042f078410bca0b042f285410bc905042f002c10bc51d042f247c10bcc87042f005410bccc7042f234410bc8d7042f249c10bcdef042f282410bce31042f026c10bcc79042f2fc410bcc0b042f203c10bcbd9042f34fc10bc969042f0adc10bcd57042f393410bc659042f35cc10bc3c7042f102c10bc84b042f242c10bc301042f0ffc10bc917042f0e0410bcdf3042f0ad4431404d940e0136504804d93fa0136207804d881a01361e9804d8f2201361e7804d836e01360cf804d8ca6013610b804d87020136176804d84be0136013804d8fa60136147804d8fce01361d28368804f281c013ca09004f0a94013c27b004f0134013c0270591085e503821784fe091a090c9fd0243170c090c1cb0243074c090cb0b024327d4090c39102432804090c9f70243282c090c8a702430a5c090c121042f1ee410bc22b042f085c1b1ca1506c71a7c1b1c18d06c723a425f429786c60a5e4fe82978b860a5e4fb829783a60a5e585829793ea0a5e1c8829794020a5e5048297852e1c6e0ec871b8e361dce12087738ef624a238dc00b0e370e4438dcb670e37072c38dc9f70e37229c38dc9430e3721c438dc1510e3700dc494429794120a5e1b1829794160a5e4fb829794260a5e387829793fa0a5e2e1829783960a5e453829780f60a5e0e98297833a0a5e2a2829787220a5e005829784b20a5e22d82978d3e0a5e057829796ce0a5e1178297984e0a5e503829795ba0a5e2f1829782f60a5e3d98297870a0a5e0a88297878e0a5e01b829788160a5e4d582978aba0a5e14d8297852e1c6e041868d81be0b221b1c9fd06c7284c1b1c5c306c7072c1b1c9f706c7229c1b1ca0b06c7074c1b1c1a706c72c2c1b1c9f506c715141b1c39106c728041b1c24306c7104c1b1c68d06c71eb41b1c22d06c708ac1b1c24106c707641b1c21706c705541b1ca0706c700dc1b1c7cb06c71e6c1b1c79906c715741b1c85706c70d8c38dc7710e371dcc38dc3410e3706fc38d47ad87221eb667f87ad94261eb62a287ad94021eb62e187ad84861eb666387ad99421eb664387ad93fa1eb614287ad83961eb64fb87ad914e1eb660187ad89ce1eb603d87ad96c21eb604d87ad8d1a1eb605987ad97161eb663c87ad97e21eb660587ad98561eb626d87ad992e1eb646587ad91be1eb60de87ad9c9a1eb60e987ad833e1eb60ce87ad802a1eb646887ad91ae1eb600587ad8a3a1eb612c87ad8d3e1eb60c687ad986a1eb640787ad89e21eb65ec87ad99261eb646387ad91ba1eb662387ad9a921eb647787ad8f721eb650487ad9afe1eb65b387ad845e1eb650387ad9aa21eb656e87ad8f5a23864b48e608f730e443dcc00b0f7309643dcc69f088d1eb64fe87ad881e1eb620687ad87021eb63d987ad930e1eb61e887ad82a21eb632987ad806e1eb6041855c8d1b3934346c9fd0d1b0a14346ca130d1b170c346c1cb0d1b27dc346c8a70d1b300c346c4e70d1b01ec346cb610d1b026c346c1d30d1b0674346c3910d1b33fc346cca10d1b321c346c0150d1b1514346ca010d1b090c346ccc70d1b2344346c8d70d1b002c346c51d0d1b250c346cb0f0d1b116c346c7ad0d1b1a7c346cc350d1b076c346c94d0d1b2854346c6310d1b008c346cb4b0d1b08bc346cc290d1b325c346ca070d1b3544346c4f10d1b232c346cc930d1b237c346c8c70d1b06f4346c8dd0d1b249c346cc470d1b31ac346cbf10d1b302c346c80f0d1b2f64346c4bf0d1b2824346cd7f0d1b2b74346ce6112d112fe29484bf941612fe50984bf961612fe4fa84bf872212fe50084bf8f8e12fe2dc84bf837e12fa2e1ca130b870eb42e1c8030ecd15162a285c39426170e00585c39416170e38785da8ab32fcc2ae4545942615161d6854590061d9a119c2330a8b2f3433744ff95821132272c5a9172112fe36684bf91e212fe28384bf8b8619d224aca15092b238424a430787320c1a1c8c9fd0723284c1c8c9b307230e4425fc9ff097f106425fc417097f12fc272c0f309cb040c272c4e509ff08dc27fc21f0d1913964fe84e58f6613960cd84e58ae6139624784e5931e13963dc84e590062e7225fc9fd097f1cc425fc0cd097f0fe425fc909097f1014494439194160e46005839194260e464fb839193660e464e0839189ca0e4607d839182020e464fa839182060e4608a839193fa0e4634d83918d720e461c884bf932212fe3b484bf942a12fe50484bf8e5a12fe46284bf96ce12fe1e984bf8f6612fe33b84bf8cde12fe1e784bf8ca612fe27f84bf8f1e12fe52484bf897e15162a2855889cb10cc272c43509cb282c272c69b09cb1ae4272c39109cb1da4272ca1509cb08b427249c1936627064fb89c1942627064e089dd8396) (q (ReplayFast.packedGroup 6 0x15f2019c39100672804019ca130067002c019c9fd00670304019c94300672d84019c09b006733fc019c5450067170c019c2430067331c019cca10067321c019c121006703ec019c631006730d4019c0230067325c019c8cb0067237c019c1bd00670054019c8d10067235c019c2850067282c019c14100671a64019cc030067139c019cc29006713c4019cc930067231c019c8dd0067311c019cd49006723bc019cdef00670354019c9f700672c2c019c11500672824019cb670067009c019c22b00672854019c04d00672114019c227006708a4019c103006703cc019c51d00671ecc019c3d30067261c019c14f006700cc10bc17f042f074410bc073042f02cc10bcb8b042f31e410bcbf1042f302c10bc80f042f2f6410bc2b9042f398410bca6b042f085c123ce4d048f3544123c3c7048f0a74205417f9afe05fe1c8817f99fe05fe509817f8a8a05fe500817f8b8605fe121817f998e05fe650817f990e05fe090817f81f605fe318817f986a05fe011817f992e05fe465817f91be05fe0de817f93fa05fe142817f941605fe0a0817f8d3205fe601817f89ce05fe614817f89e205fe649817f918e05fe46e817f988e05fe6a4817f93ee05fe585817f822a05fe005817f941205fe5b3817f804e05fe115817f942a05fe026817f87a605fe143817f9a8605fe6b0817f845205fe060817f928605fe06a817f844e05fe081817f8f6605fe079817f930e05fe0a7817f806605fe50b817f9aea05fe0f0817f802a05fe468817f91ae05fe477817f96c205fe6f7817f920a05fe422817f8a3a05fe48f817f9c6205fe0ed817f83ba05fe5a5817f98d605fe5f8817f981605fe407817f97b205fe15c817f9a7e05fe32c817f9aba05fe6b8817f921605fe48b817f9be605fe730817f94d605fe425817f9c9a05fe1ff817f881605fe574817f853a05fe6f8817f9aa231320a0c391028328040a0ca130283002c0a0c9fd02832d840a0c9f70283170c0a0cb0b028304840a0c115028303ec0a0ca0b028328240a0cb670283009c0a0c22b028328540a0c04d028335fc0a0c70f028333fc0a0c5450283090c0a0ccc7028332840a0cc87028318c40a0cc350283008c0a0cc970283232c0a0c8df028306f40a0c103028303cc0a0c015028323440a0c8d702830a140a0c51d028308bc0a0c105028335440a0cb8b0283249c0a0c14102ff0ed40bfc07b02ff22d40bfca6302ff076c0bfce4d02ff2d2c0bfc4df02ff31ac0bfcbf102ff0f740bfcc2902ff13c40bfcc9302ff231c0bfc8dd02ff311c0bfc17f048f203c123cbd9048f25a4730417f89be05fe635817f97e205fe606817f98ce05fe1c4817f93e20a020a0ca1302830e440a0c00b028327f40a0c0c10283250c0a0c9f70283170c0a0cb0b028304840a0c115028303ec0a0ca0b028328240a0cb67028328040a0c027028308ac0a0ca15028301340a0c70f028315140a0c14102ff02bc0bfc17f048f05ec123c18105a505fe4fb817f828205fe453817f980605fe039817f872205fe67f817f942605fe2a2817f940205fe2e1817f848605fe663817f994205fe643817f824205fe07d817f986a05fe318817f801605fe504817f96ce05fe082817f971605fe4fe817f96c205fe04d817f98f205fe142817f97e205fe1ee817f985205fe278817f992605fe463817f91ba05fe623817f845e05fe6a8817f961605fe08a817f804e05fe115817f942a05fe026817f908a05fe011817f992e05fe465817f91be05fe0de817f820605fe079817f87a605fe4c3817f9cc2085a0a0c9f7028327f40a0c3910283284c0a0c5c302832c2c0a0c121028304540a0c0fb0283002c0a0ca0b028328240a0cb67028328040a0c027028308ac0a0ca15028301340a0c70f028303cc0a0c5450283178c0a0c17b0283261c0a0c9fd028327dc0a0c5c302832c2c0a0c9f50283009c0a0c1d1028307640a0c0c1028326fc49440c193ee03064fe80c18722030650980c18b86030658580c18242030608a80c181f6030600580c19416030650480c196ce030650080c1804e030611580c1942a030602680c1908a030638780c199fe03062a280c18486030666380c19942030664380c18c62030661a80c18046030664b80c19196030646f80c1837a030608180c181e603064fa80c1850a030634f80c1848203060a180c1828a030611780c1820a030611980c1980603066a880c19716030606081419cc205062f1814180f60506273814182f605065b08141985205061e9814189e205066498141918e050646e8141988e085a091c9c907010136505804d93ea0136503804d899a013623c804d905601363e5804d845e01363cc804d85c2013634e804d8ee2013642b804d859e013641884a4804f284c013c00b004f0484013c0fb004f170c013ca0b004f2824013cb67004f1c3c013c391004f33fc013c545004f2804013c243004f331c013cca1004f321c013c631004f30d4013c023004f325c013c8cb004f237c013c1bd004f040c013c0f3004f27f4013cb0b004f0a14013c259004f116c013c7db004f062c013c193004f0504013c133004f050c013c145004f034c013c22f004f300c013cb61004f281c013cd51004f139c013cc29004f13c4013cc93004f231c013c8dd004f311c013c105004f2e2c013c04d004f2854013c845004f) (ReplayFast.packedGroup 6 0x3060d380c18182045e50a811785be045e3a281179202045e09281179206045e4948117898e045e4df81179492045e1ea8c7e8183009c060c9f70183282c060ca1301832824060cb2d01830134060ccff018302bc060c1d101830cac060c00b01830e84060cb0b018327d4060c1210183156c060c53b018300cc060c0fb0183176c060c20f0183331c060cc87018318c4060cc350183008c060cc9701832014060cb610183137c060cc6b0183040c060c5e3018305ec060c59901832fc4060c3dd018330a4060c4f10183324c060c8cd0183237c060c1bd01830054060c8e50183235c060c06b01833544060c92701830f4c060ca07018303cc060c98701833984060cdef0183034c060c0d50183030408bca0d022f0a1c08bcd47022f357c08bccc7022f33fc08bcd7f022f38c408bca0b022f002c08bc51d022f321c08bc69f022f1f6c08bc699022f25b408bc45f022f11a408bc463022f119c08bcc03022f327c08bc81d022f378408bcc0b022f231c08bc80f022f237408bcbd9022f311c08bcd45022f14d408bcd5b022f245408bc84b022f35dc08bce4d022f0ffc08bc1e1022f102c08bc11702830a440a740c181f603064fa80c19416030606081418fa20506263838c818327d4060c557018101ae2668928806727dc019c0270067284c019ca0900672cb4019c0af00672c2c019c9f500670484019c55b006714ec019cdef0067155c019cb610067282c019c04d006733fc019c00b00670cac019c3a1006718c4019cc870067074c019c1cb006701ec019c0730067229c019c0b300670284019c475006724a4019cb8b00672dc4019ca07006700dc019c4c700672b74019c1410067104c019c06b006730d4019ce610067178c019c17b006700cc0bfca1502ff0b7c0bfc95502ff1d140bfc90102ff26bc0bfc93302ff060c0bfc4f702ff292463f4033841e00ce6638033980600ce402803389be00ce6358033871200ce2148033981600ce6128033988a00ce6478033941200ce503803395ba00ce2cc803398ce00ce3c48033896e00ce3c5803391b200ce5ec803390ca00ce6148033897a00ce6498033919200ce46e8033988e00ce6a8803389b600ce64b8033802a00ce46680338a1a00ce46b803391be00ce0de8033924e00ce28e8033881e00ce019817f870205fe141817f82fe06fe1bb81bf877e06fe180840a82ff35fc0bfc80502ff137c0bfcc6b02ff300c0bfc86502ff30a40bfc4db02ff325c0bfc38902ff10a40bfcc0b02ff30940bfc4bd02ff324c0bfc8cd02ff237c0bfc1bd02ff31140bfcc8f02ff23240bfc8dd02ff311c0bfcd4902ff357c0bfc59902ff319c0bfc78902ff12dc0bfc78b02ff23640bfcbd902ff35140bfcd5b02ff35dc0bfc1e102ff2a540bfcd3f02ff355c0bfcd7302ff242c0bfc91702ff37cc0bfc01502ff14340bfc8d702ff249c0bfc1a702ff38c40bfce4d02ff05fc0dfc151037f261c0dfc46b037f06740dfc07f037f20740dfcc9f037f12c40dfc915037f0fa40dfc51507f905fe6a4817f9abe05fe0f2817f80ce05fe08e817f851605fe51f8c7680d72824035c32b00d70634035c39f00d72b1c035c4bb00d7138c035c06b130d050650581418742050622a8141872605061cf81418182050634f8141915e05060a6814180ce261a090c027024327dc090ca0b0243284c090ca0902430134090c0af02432c2c090c9f50243002c090c32b02430e84090cbcd02432c3c090c121028304540a0c23302831ff40a0c92902830b740a0c4c7018104865098121941204864fb8121804e04860058121941604860268121961e04860578121865604861d08121979a0486585812193ea04860e581218ffa0486494812185ba048626380c1941603064b780c1949203063e088ac815f284c45c40339aa200ce6a480339abe00ce00080339a8a00ca026c69b032900ce54a88d2804f284c013c391004f2804013c545004f009c019c9ff0067090c019c80300670eb44a440278242009e07d8027822a009e50980278b86009e585802793ea009e2a280278722009e4fb80279416009e01380338f8e00ce47480338066013650a804d897e013634e804d8d2201365dd804d93620136167804d900e0136408804d907e1292019c9fd00672c2c019c9f5006703ec019c5070067282c019c8e900670454019ca01006725b4019c40d00671a7c019c3d3006716e4019c67500670f840df40279416009e4fb80279426009e38780278242009e07d8027822a009e4fe80278b86009e58580278a8a009e1c880279402009e00580279412009e5b38027804e00ce1158033942a00ce0268033818200ce5b08033828200ce34c8033806602be03d80af916a02be17680af84be02be0ed80af83b202be5a580af89be02be0bf80af82f602be0c080af859602be14d80af8532053a019c121006703ec019ca0b00670504019c69100671a74019c39100672804019ca130067002c019c9fd00670304019c943006727dc019c5c300672c2c019c11500672824019cb670067009c019c22b00672854019c04d006708b4019c70f00671514019c2430067104c019c033015f0024057c17b015f0604057c217015f0744057c0af044f0b142be4217942a085e5048217834e085e39182178c5e085e4ca82179376085e440821784ca085e16582178fa6)))) (q (q (ReplayFast.packedGroup 6 0x1ae005806b93f601ae0c1806b984e01ae387806b818e01ae585806b93ea01ae060806b80f601ae039806b870201ae0da806b83a601ae08a806b875a01ae082806b80d6176a0daca13036b009c0daca11036b0eb40dac9fb036b2c2c0dac9f5036b002c0dac183036b309c0dac0c7036b1c3c0dac1bf036b076c0dac45b036b03040dac073036b01ec0dac381036b10240dac1b7036b07740dac929036b00dc0dac151036b019c0dac167036b19240dac1b1036b06d4105c23f04170f5c5c240c1875a03020edc1bf03b7284c0edc00b03b727ec0edc02703b728440edc3ad03b7060c0edcc2703b7031c0edc40903b72c2c0edc9f503b703040edc00b03b7284c0edc02703b728440edc3ad03b701ec0edc07303b70e040edc70f03b719240edc9ff03b72bbc3b441bf942606fe00581bf93f606fe01381bf942206fe1d681bf830606fe61381bf8e1e06fe06381bf93ee06fe58581bf93ea06fe53c81bf876206fe03981bf870206fe0df81db89c624a20dfca01037f0eb40dfc5db037f04b42d1418396ce060e4748a0880d70384035c06b017d05fe364817f912205fe16d87d8828302bc0a0c19f02830f1c0a0c38102430c0c20541178016045e1918117889e045e07080bc815f0c0444b406b80a619ba026c5c9009b141c3374033814600ce54a862a804f009c019c9fb0067282c019c6990067009c019c9fb0067282c019c9f70067284c019c8b900671c3c019c8a70067002c019c8b700670744019c1150067043c019c47700671864019c621006727d4019c4c300671344019c44700670494019c7f700671e3c019c2eb006700cc026c9fd009b128c026c06b009b0134057c0af022f19bc08bc2dd0d7d02be50480af824a02be4fa80af8f4202be10580af8cee02be33780af86fe02be0e480af8c8e02be20d80af884e192a035c9fd00d71344035c4c300d727fc026c677009b0b74524403393f600ce5058033914e00ce45b8033917200ce0e88033822a00ce23b803393ea00ce0898033801600ce3878033821e00ce0928033915a00ce3e98033941200ce02880338faa00ce503803384c600ce0be80338c3200ce3c780338fee00ce3108033833600ce019804d8dda156a019c9ff006727ec019c12f00670bac019c36100670494019c4d10067130c019c677006719bc019cb21006718d4019ca49006717fc019c6010067109c019c41b00671624019c55b00670aec42d40279416009e0268027804e00ce5098033806601ae4ff806b822e01ae208806b942a01ae4aa806b882601ae057806b801601ae3ed806b8ff601ae112806b923201ae418806b931201ae42a806b86262e3a026c9f7009b009c026c06b009b0134504406b942601ae005806b80d604864fb81218e1e048657c8121824a04861178121806604864ff8121822e04862088121942a04862948121804e04864aa812188260486585812193ea04862ad81218aae048629d81218a6e048609081418e9e05060a0817f90ae05fe4d8817f8fd205fe3e8817f8f8205fe4d7817f943205fe4c4817f89ee05fe108817f8cea05fe0e784a88283002c0a0ca13028301ac0a0c9f702831c3c0a0c125028300cc0a0caf9028327fc0a0c0270283045c0a0c413028310440a0ca1502832c2c0a0c9f50283156c0a0c529028314ec0a0c537028304840a0c9df0fed04862ab8121942a04864aa81218ff204862d38121920604864808121935e04860908596824b2b042f141219252048626381219432048624981219272262208bca13022f1c3c08bc00b022f01ac2ed40c18e0a072a057c6b9141501ae50988b8806727dc019c0270067282c019c033009b2eec026c807009b2044026c7eb0ab500ce7188033941600ce4fb8033804e00ce4028033942600ce6438033802a00ce0058033941200ce1958033965a00ce05780338c6200ce1d08033961600ce4fa8033809a00ce67f8033824200ce2ad803396c200ce2ab80339bde00ce2a380338a7600ce29b803389be00ce6358033806601ae08a806b81f601ae081806b986a01ae011806b992e01ae2ed806b8bc601ae209806b82f601ae2cc806b87a601ae5f8806b87ba01ae614806b89e201ae649806b919a01ae03580c1940e03066a880c1850e030606081178a1a045e0398117836e045e45381178166045e050811791ae045e49481179806045e5c5811796e2045e4928117806e045e26381179816045e1c48117984a045e6338117988a045e3c48117991e045e25b81179192045e3c581178a12045e27e8117837a045e6238117822e049650a812585be04964aa81258e8a0496499812592ea049631a812589ee049633a81259232049642a81258626262208bca09022f0cac08bc00b022f176c08bc5e3022f05ec08bc0f3022f281c08bc987022f354408bc3d3022f398408bc103022f33fc08bc51d022f103c08bc693022f16c408bcb9b022f331c08bc27f022f0f3408bc8d9022f0a8408bcbd9022f0c0408bc535022f393408bc915022f207408bc465022f11a408bc369022f04cc12c40c19426030650480c18656030600580c1815e03064fb80c1804e030650580c18742030658580c193ea03062ad80c18a76030601980c1822a030607d80c18bb603062f180c182f6030607980c180d6030650380c1930e03061e980c1882603062ab80c183a2) (q (ReplayFast.packedGroup 6 0x45e50381179aa2045e18181179892045e0df81178712045e1c0811789d2045e5f881179816045e615811789e2045e6498117918e045e2848117837a045e4938117822e082e3878648822f327c08bcc35022f002c08bca13022f009c08bca11022f0eb408bc183022f1a6408bc70f022f393c08bcc87022f331c08bc80f022f19bc08bc8dd022f2f6408bc053022f311c08bc96b022f27d408bc113022f082c08bc50b022d082e28e820b9412082e6bf820b83b6082e1c2820b877a082e4b48e6083bb135430c41bf93ee06fe0d281bf808e06fe4ff81bf8cde06fe02981bf817a06fe2c481bf8cee06fe4e881bf8ab606fe3148b8c836b284c0dac027036b28440dac3ad036b002c0dac967036b01ec0dac063036b07440dac1cb036b060c0dac06b036b1a640dac3fb036b1c3c0dac0c7036b10240dac19f036b0f1c0dac66f036b06d40dfc381037f06fc0eec9f503bb044c0eec20b070906fe02981bf809a06fe28281bf941206fe05e81bf83b606fe07081bf860e0e120dac303036b24c450340b3942602ce01380b3942202ce1d680b383a202ce00580b380d602ce34c80b392ce02ce38780b3818e02ce20480b3816606d64fe81b5832a06d64ff81b5834a06d632480c193ee03061c080c1860603064768a0681670f04059c19b01672854059cc5d13fd01ee509807b804e01ee508807b875a01ee215807b93ea01ee035807b93ee01ee265892880e7284c039c02700e72844039c3ad00e701ac039cb0b00e725ac4fa406b942601ae013806b942201ae1d6806b93f601ae585806b93ea01ae4fb806b80d601ce1bb8073940e01ce266892880d702cc035c07300d701ec035c06b01831a7c060c9f70183284c060c02701832844060c3ad018327ec060cb0b018327d4060c00b01831024060c0c7018306d4060c3810183074c060c323018303040dfc3d3037f10542ed40c182ce03064df8928816701ac059c69f016727dc059ca130167009c059ca1101670eb4059c9fb01672c2c059c9f50167002c059c1cb01670744059c06301670454059c1a7016702cc060ca0101830964060c22d018303040dfc377037f2f540dfca7f037f1d940dfca0b037f281c0dfca25037f21540dfc70f037f13340dfca09037f1e6c0dfc393037f0d7c0dfc455037f11240dfc413037f080415140c19416030605980c19402030600580c180d6030634f80c184b2030611680c193ee030650980c1804e030650880c1875a03060e880c1834e030620480c1878603060ee80c18fb203064b380c1818e03064fd80c199fe030653c80c1986a030603180c18396030658580c193ea030660180c1990e030638780c192be030650380c19aa2030618180c19892030606081bf870206fe0df820b882a176a0dfc103037f1a7c0dfc11d037f26fc49440c1942203061d680c1881203060ee80c1993e03065b080c193fa030640280c189be030606380c192ce030618180c18966030627480c190ca030645d80c1992e030646580c18206030600a80c1800603060d280c1809203064ff80c1998e030625880c18c62030646880c1896a030661480c191ae030660580c189e2030640780c1992603065ec80c191be030646380c1837a030646e80c1924e030662380c1818206fe1d685da8183104c060c87f01832234060c45f01832464060ca1501832154060c8450183165c060c8110183398423640b380d602ce34d8a0a80d7282c035c9f700d7284c035c02700d72844035c3ad00d727ec035cb0b00d727d4035ce4f00d7002c035cc8700d7060c035cc2700d71024035c0c700d71c3c035c1bf00d701ac059c0c1016701ec059c073016702cc105cc4904170e04105cb8b041722f4105cc790417082c10bccff042f085c114c1d304531924114c9fb045303cc114c10304530454114cc350453300c114c865045322ec114cc9704530eb4114c51d04530054114c9ff0453331c114c631045319bc114c8e5045330a4114c5070453235c114c4f104532824114cd7f0453324c114c8cd0453237c114c1bd0453076c114c3d304531664114c3bd0453058c114c3c704532fc4114cd350453327c114cc0b0453257c114cd470453231c114c80f0453281c114cd51045323bc114c8dd04532f64114cc47045325a47304217836e085a113cb950709085e4fd82179422085e1d68217984e085e4fa8217842e089e28382278d9a089e33782278bb6089e4d78b98842f284410bc3ad042f102410bc9fb042f27d410bca09042f24a410bc037042f133410bc151042f281c10bc067042f059c10bcadd042f076c1c2420b8182082e03d820b8016082e509820b804e082e508820b875a082e4fd820b8306082e613820b818e082e039820b8702082e035820b8142082e4fb820b8812082e585820b93ea082e35c820b8492082e127820b836a082e1058217978227fa105caef0ed1076e1c98b3c836b06dc0dac77b1251030650980c1804e030650880c1875a030600580c193f603060c180c193ee03060df80c1961603060e580c183a2030606081b5822a06d608281b58cde06d602981168183284c060c00b0183009c060ca1101830eb4060c18301831c3c060c115018327d4060c105018319bc060c053018302f4060c0470183121c060ca0701831334494406b837e01ae509806b804e01ae508806b875a) (ReplayFast.packedGroup 6 0xc8e4388323831a0c8e0a183238af20c8e3fb8323963a0c8e47b832392ae0c8e503832392760c8e1e18323978a0c8e447832393560c8e096832386460da6539836986d20a0e0438282874305ec1d0c9fb074327f41d0c0e907431ecc1d0cac1074305541d0c11507432f141d0c69b074314f41d0c447074308dc1d0c461074322fc1d0c7f7074323dc1d0c95707431d9c1d0ca0907430c841d0c9d70743154c1d0c93b10ed0e4607d89fa866327ec198c037066305ec198cac106630a64198c69f06630634198cbc506630c8c198c11506630544198c7b306630e64198ca09088d0c8e45f83238d3e0c8e0c483238cde0c8e0f78323937a0c8e3e088ac853327ec14cc14d0533053c14cc0ed0f65068650581a1942606861dd81a084d71ae450540f1941603c600580f193ee03c604680f1925203c626880f18ab603c60c480f1942603c638780f18d4203c6078826b8ece09ae2f3826b958209ae3c2826b8d7209ae5e2826b8b8e09ae45f826b8f1e26f2078ca1301e31c3c078ca8501e31a84078c00b01e327dc078ca1301e324a4078c4d101e3156c078c18901e32b04078c78501e31ae4078cbc501e3171c078c8bf01e31e3c4de408d94160236509808d811a03c61e783ba81830e7c63a408d941602361d3808d811a030639b8bc4811b284c046c3bb011b27f4046ca11011b0e84046c08d018327ec060c3a70183284c060c1a101832b04060c17b01830304078cbc501e314f4078c69b01e32f1c078c12d01e3259c078c9ff01e303c4135c39904d72824135c7c7115903c611b80f193f603c629e80f193ee03c611c80f18ab603c64fe80f18f6603c619180f1829e03c60a880f1931a03c629c80f1849e03c608a80f1876a03c605680f18c76273a060ca1101830e84060c9fb01830634060c391018303c414c408d874e023604680c18d2e122a046ca13011b0eec046ca0b011b27f4046ca11011b002c046c9f7011b0ae4046ca07011b0e84046c651011b0f1c046c3a7011b284c046c6a1011b2a2c046c9ff011b105c046c419011b0684046cac1011b0234060c40101830dc4060c7f701831e14060c6a501830e14060c5d1018323e4060c8f101830ecc060c49101830e1c060cbc50183130c060c33101831c84060c46101830724499408d958202364fe808d93fe023610f808d878e02361e4808d8016023615c808d940e0236060808d86060236494808d8aaa0236046826b835a09ae4c6826b93ea09ae10d826b83f209ae01c826b80ca09ae1c2826b81da09ae13583d590ea0f562e38176874f0e9c50543b18352167a1d3ca13074f0e9c1d8c3bb079d0e9e1d383b194260ec647f8bc487571ca45eb43a794160e9e1d383ab93f60eae50a83ab94260eae1d583b187620f561dd83cf94260f3e38785da876327f41d8ca11076310cc1d8cb0d10350eae50983ab877606821d3ca13074f28441d3c9fd074f28541d3c3c1074f0ae41d3ca07074f0eec32843a593ee0e9629683a58ab60e9642a83398a8e326a18ac7a7062b0c5419c43a18d72282a1c8c9fb07230db41c8c23901fd0a763fb829d853a261a1c6c395071b0e6c1c6cbad071b0e341c8c97f140d0e364fd838d8f660e3611c862686ff26fc253436980a60da643d80ba86c7104c5a9435f93fa0d7e4fb835f8a820d7e3bc835f832e1bf2191c9ab06471cfc59a430796c20c1e4fb830791860c1e3c5830799420c1e25b8307900a0c1e621878881372d8404dc9f7013722f404dc09b060f137c183ca9909e90bb64c689aa85c31f1445642df88c2229216dc3c7182d01e603c83aa85b327f416cc90917610b4e1d587ce85972c0c63842c5823a0b1600385f685732b644fb42b591860ad63c582b599420ad625b82b590020b62151c9fd0547020c2a742a184d21eda14ec3b30d910a6e47c8c9c853308e414cc69b0533309c0a642978c061bda148ca1505231ac4148c6b307ed0a3e50a828f87821d5a0bbc05302ef05dc337428b86fa15420d7c2b1035f27fc0d7c1af05171b54145c23505171d54145c49d05170e9c3ac428380e227d2140c7b513f909fe2ca89fc84cb29c4503425f835e27fa124c6e50ab504d64b38135826a101a123c0371251090e1e1824395de255a11fc9690d0108a64f48680842f2074340420b984627d20dfc049003d03ae61484da80f72fc41ee40739a8e01ce46e807391b201ce6af8073988e01ce5ec8073800201ce6a18bfc80d70c8c031c40f0bb5009e26a80278c32009e2e580278b1a1872005c06b0017002c013c6991415002e039800b8016009e03b802793ea009e56b89f6801701ec005ca130017009c005ca1100170eb4005c1cb0017018c005c0eb0017002c0dfcac1037f06d40dfc36b148d06d60df83848017284c005c02700172844005c3ad001706d4005c00b0bc506fe1c98ca8836b284c0dac32b036b111c50441178f0a282a059c19f167501ee505807b80d601ee473807b801601ee509807b804e01ee508807b875a01ee0c1807b80d601ee34c807b87f601ee4b3807b8e1e01ee204807b818e01ee039807b980201ee643807b802a01ee0e5807b83a201ee031807b80f602ce61a80b38166045e67f811793ee045e5b08117836a045e4fe8117993e045e40281179002045e26f811789ce045e45d8117992e045e46581178a1a045e46b811783ba))) (q (ReplayFast.packedGroup 6 0x167c2f9423b942a08ee4fe823b93fe08ee3a2823a84e72824139c9f504e709cc2504027804e27ea2eec8030ecd05061b58140890b1a7c39c42bf890a2852133c5dd057d022e18482668067022c019478b90a62a92027c04f001501ae0358a1283b70c7c0ed41dd83ba27ea3c2c9a313f1086610c8a108b5716ac4fd477385fa21020cac59f032905de56081768ee3200c37747598f5e284a3aac5c700151cfe513800a8e370234500470589be31aa372c361162d1ae624186b988fe1ae622e8a148d4b173c4fa469b8062054234bc3c30dd51a061b08a668ca72004329c59913f5192e432864b8f2601ea034c9fb00d328d4034c14d00d301a44c345ad93f616b601a85ad8b5a192e4c3814c8c8f08b4323c72f04b118be08a862f820218be4fa862f8a0a18be51785928c5716144fa462798c627ea30ec0530c3b0cb430ec00b0c3b1eac30ecc8b0c3b282430ec1c50c3b29444fb460d8202183601a814c809f014c027c04f0e41180e43a83808c0327ec300c6990c03171c40f42d390520b4e19582d28bc3317c4fb42b588520ad62f082b48bff1f043eb423f940e08fe6a8823e8bef0c042fbc3710815173e50485cf873e26e2098c9fd02630f1c09845c586422f3a2e1c0370b8727344fd45b1940216c611582588a33171c28cc1150a3320bc50944eb905a13ae28c84eb89d62bd22d7ca130b5f12442d7c1d70b5f0c9463745a38b26168e36c8c088b3f1a6c5054595865a16561958aa28aff27e42bfc81910a915f64fc857d8a1616ba2b9c76d10b9155e49e87f08aa727e42a9c6bf1281153e19685e28a8b284c2a2c3bb15f114f650e8a148a631bec298c1c11351061e2538187830e12a2264c9010ffd130626484c08a3b357428ecd5b0a3b2dac69f4515865a145640c851595ce113227ec8150fbd13d64fc84f58b2213d640a84a489db2844276ca7f09db2bf41c244e98c9e1c7a26dca8909b7274c4fa44d3863e115220ac3950829133619684cd8826176a25fc9fd097f087c06640639426018e23f806286630e645ed426793fe099e133833191160cc225ec9ff097b12f436243318ea60cc225ec267097b222c25ec567066112d650084b5831a0962259cba1141112c6192838088a7103c229c31f08a512964fc84a5870612964058ac88947206c508449d834e074a0eac38103ab2c240eac1a903a91246509849198e6178a23cc5e308f32be4236c8c11411119e3e38b2e849309244ab44659416119635084658c1a119617b87f688c7070c2c8445f8afe284a22dca1308b723fc2ed442f93ee10be27c842f971a2c521cec39d13fd027626f809d98f20276432809d98520276278809d99260276463809d91ba0276623809d97e20276605809d984a0276622809d991e0276461809d91b202765ec809d9a8a0276011809d992e0276465809d91be02760de809d802a0276472809d91ae02766a4809d91de02761e7809d80020276315809d98a2027604e8c6c885b0dc452e435b8d7e0d6e2168a1885f3281c17cca0b05f32d7417cca4905f3169417cc7bf05f30d6c17cc52305f30be43ce442d96ee19ea215c7f708570bdc45644279462074220ac393082b282c20ac689141110061fd84018fba075a170c8e905c10ffe3e683ff8a02134a1feca2313fd0fee1d68a1287ef2f6463443e986120fa61868ac887bb2c1c1eeca7507bb27f41eec28513f50f562828592879f352427643a7982627f2057c36b015d0e96397876887430d141d0c34b07430d344b14391843e15ca1c6c3410ab50da63be87ec86631acc29843238f96282a0fbca0b03ef238c65540ff825e07da078c3c30b4d0236509808d8016023604680f1812a03c607880ff81fe0c8e34f832386460cc6241833194160cc638783318d420cc61988369873e0da6504836994b20da61d2836993fa0da61c8838c86632844198c929066327ec198c0370663112c198c3f90663071c0a643238d72282a07fc0f101ff284c07fc08d01ff025407fc00b01ff147c07fc48301ff282c07fc70f01ff284407fc76701ff045c2e240f1941603c634d80f1801603c650980f1811a03c653680f1864603c624180f18ab603c607880ff93fa03fe49480ff941603fe12880ff942a03fe04a80ff951603fe4ff80ff882e03fe19880ff806e03fe1b480ff872203fe07f83a182aa0e864ab83a182320e864c383a1940e0e863e583a1956212221b4c9f706d3284c1b4c08d06d30c8c1b4c48306d324a41b4ca0b06d329b41b4ca1506d310b41b4c42f06d30ae41b4c4cb06d3281c1b4c9f506d3255c1b4c88506d316741b4c9d717890cc64fb833194260cc6046833186460cc6241833194160cc65368331942a0cc62168331885e0cc6005833193f60cc62e7833185720cc64fa8331940e0cc64ab8331910a2ae2191c6b9141503c650880f1942a03c620980f191fe03c64aa80f18a5a03c65d480f18b4e03c649e80f084d7277c2ce41a18996068601c89f4811b282c046ca13011b02340d0c3bb0343284c0d0c70f0bb503c620980f18b2e03c61a080f1902e2852046ca0b011b284c046c08d01e323fc5e2408d941602360d0808d82f60236509808d88720236560808d81e202364fd808d93fa0236135808d80160236046832392520c8e01b83238ab60c8e198832381d20c8e1d083238d3e0c8e1228323849e) (q (ReplayFast.packedGroup 6 0x13e369804f8776013e18a804f88ba013e0278175941605d61958175941205d6196817593f605d60058175830605d63c881758d3205d63d3817591b605d61ab8600809f27ec027c00b009f284c027c71b009f27dc027c3bb009f1174027c5e3009f2b04027c2b9009f281c027c55b009f14b4027c555009f2734027c547009f27d4027ca0b009f1c84027c04f02eb1e4c0bac1750a07005c281ca090a0709b4281cc9b14c911765bd845d88fe117622e8a14862b002c18ac9fd062b27fc18ac4cf062b1c6c18ac9f7062b1aa418aca13062b0eec18ac6d3062b0c54281ca110a0724a4281c93d0a07156c281c2dd0a070624281c7eb0a07140c293c50f0a4f284c293cacb0a4f149c193c855064f0c9c42b45278bc6149e560852793fe149e11085279416149e3e085279492149e39185278cf6149e11687da8a07284c281c32d0a070cac281ca090a072eec505431580160c564fe831593fe0c5626783158e360c56354831594260c561dd83158da60c562ad83158a5a0c562818315865a0c5619583158a4e0c5618a85738f22282a293ca130a4f120c293c1831415140e4fe850393fe140e00585038e36140e4fb85038d52140e50985038776140e24185038ab6140e2a385038a5a140e26785038da6140e54285039582140e28185278f26149e50485279416149e3e3852799360c52281c00b0a0727f4281c9ff0a07133c281c71b0a07284c281c4830a072a14281cac10a07113c281c17b0a071aa4281c3bb0a0708e4281c9290a071b4c281c08d0a0719bc281c6710a071a7c281c6130a0718dc281c2590a072e0c281c22d0a070b14281c6fb0a070f0c281c9770a071024281cb810a0729fc281c06703ad001634080059422001650580058d7200165098005899e0016005800593fa00164ff80058d5200162ef80058e3600161d680058f5e00160c180058c6a00163148005800a140e50385038e52140e5e685038cde140e4fb85038da6140e2ba8503811a140e1af85038ab6140e4a185038a6e140e29d850388ea140e029850393fe140e64585038bda140e00585038656140e50485038a06149e55985278eda149e4a388aa800b27dc002c9ff000b177c002c9fd000b133c002ca13000b1ae4002ca0b000b1a04002ca11000b002c002c6a9000b0eb4002c7af000b18a4002c635000b1c6c002c183000b1b4c002c729000b1944002cbcd000b0f0c002c66f000b1bec002c827000b1504002c537000b14ec002c929000b07bc002c08d000b2924002c943000b149c002c9fb000b21e4002c301000b1f04002c97d000b251c002c7eb000b15cc002c0050c77220c31d452793fa149e4ff85278d02149e00585278bbe149e38d85278d72149e50985279422149e26785278e52149e3548527904e149e29d85278a6e149e2a085279416149e1d685278306149e5e685278cde149e36985278f5e149e31b85278c52149e31a85278a4e19864a38661801619864ff8661983e1986268866191ce198664585728bdb2b2c52245738f8215ca2efc6810bbf28442efca0b0bbf1ae42efca130bbf002c2efc9fd0bbf27fc2efc7b50bbf200c2efc7930bbf28242efc7c70bbf02342efca010bbf18542efc9fb0bbf19842efca070bbf250c2efc7ad0bbf17b42efc5df0f73267c3dc46618cc227ea3dfc18108a101e619480788f731a7c45647b78d4224c23dac00b0f6b27f43dac9ff0f6b133c3dac6a90da51eae35486d28d03002c340c9fd0d0327fc340c6a90d03133c340c6d30d031ae4340c8030d03133c340ca130d03282c340c6810f571ebc3d5c7930f5728243d5c1830f572f343d5c67b0f571eac3dac79111591ebe0c187af979a19da3c9cbef14251a06509868187761a063c9868194161a0635c868193fe1a060c186818b4a1a065e68681811a1a0600586818d721a064ff868184ae1a0634087f68f2727f43c9c4cf0f2727fc3c9c00b0f2724ec3c9c6a90da51ae638d86b994261ae64fe86b88ef31a7c498466193ee198626a8928899f002c267c5c7099d0a5e14b8778899f1e4c267c4cf0cc30254330c6610f5f19ac456478593fa1e164ff87858d521e165db87858d021542267c9fd099f1e4c267c00b099f27dc267c9fb099f0454267c785099f24a4267ca61099f133c3d7c55b0f5f14b43d7c8550f5f215c3d7ca130f5f0cb43d7cc9b0f5f0c9c3d7ca090f5f1fac3d7c93d0f5f0eec3d7c5e30f5f2b043d7c3930f5f174c3d7c9f50f5f2c7c3d7c0770f5f281c3d7c1d70f5f2c9c3d7c6f30f5f08bc3d7c07f0f5f1a7c3d7ca7f02991e16508878580161e164fb8785822a1e162ad87858a5a1e16494878590aa1e1642b878586361e16196878599361e16193878594261e1650487858fd61e161da8785902a1e161d68785889e1e16542878582f61e162e9878593ea1e1658f878580ee1e163c287af940e1ebe59387af83ae1ebe07087af808a1ebe03f87af87021ebe53f80c687bb0d141eec34b07b914766a2851c8e531ca45af47ad84ae1a5e34b86508f43183c3cc4615831a18523cccb5913f51e4e005879394161e4e3e587938f8e1e4e503879394121e4e2e387938ba61e4e58f89fa8f230cac38647398b8e002a32bc5c70caf174c32bc9fb0caf27d432bc37718c10be632b82f884cf099c4ff45578aae28421ffc69d07fd0a6e14d8a0a8943) (ReplayFast.packedGroup 6 0x37613480dd8e6203760e580dd8eb2037622f80dd93fa03760b580dd81ba0856394821484ef27ec13bc277064f0c9c1a1c34306c3200c3b3434394260d0e50a834388220d0e35383438eb20d0e406834395820d0e1cd8343879a253a193ca11064f0454193c767062b200c18ac89904d109de2e389fa84eb02bc5474269942609a608a8269900609a61ac82698e6209a60e9826993fa09a613a8269941609a650a826984d210f213ac1170eb109a6478826986f21fda113ca2b0fed06ce00581b3936e06ce50881b3941606ce4ab81b38b6606ce3e381b38f2206ce50481b390ee179a055c22b0157088c002404f809e02ae0468a00809f284c027c9fd0a1d00164fe8005801600164ff80058d520016267800594260016002804f8e36013e1dd804f8da6013e02780ab812a02ae24180ab88ba02ae50580ab942202ae50480ab977602ae3d28314809f02ac027c9fd009f002c027c9ff009f1aa4027c4cf009f1c6c027c08d009f013c0d9c0050367284c0d9c3bb0367140c0d9c6d3036724ec0d9c93d03672e3c0d9c1b3044f256c113c957044f27f4113c9ff044f1c6c113c9f7044f002c113c0ab044f156c113c541044f1aa4113c4cf044f1b4c113c93d044f2e3c113c005044f24a4113c1ef044f170c113c2dd044f24ec113ca13044f0eec113c04f044f140c113c08d044f25dc113c327044f06cc113c34b044f089c134c82304d31bec134cac304d327ec134c36104d32f54134c9a50fed089e116822784b2089e34f822795aa089e3fb82279416089e31a82e6836727fc0d9c97303670d0c0d9c69f036708b412c402180a600860eb8021809200860238021804206ce28280bc815727f4055c9ff01570014055ca13015727dc055c3bb0157013c055c08d015733fc055ccc70157327c055cb6101572014055c7050157192c055cc35015722ec055c631015730a4055c4f101573264055c8cb0157237c055c1bd0157219c055c8d10157235c055c05301573984055ca110157393c055c929015709a4055c9fb0157300c055c0370157156c055c52d0157151c055c0ab036706cc113ca07044f3544113c377044f21e4113c927044f031c113c303044f3124113c389044f089c13aca0904eb35fc13ac2c104eb0e6413acb1f04eb0e4c13ac50504eb125c13ac49f04eb194c13acb8b04eb19f413acbf104eb319c13ac4ef04eb12e413acc0b04eb1e0c13ac49b04eb324413acc9504eb230c13ac8c904eb236413ac8dd04eb0fd413acbd904eb09d413bc0f304ef0f4c13bc3bd047d09d65098275858209d61c98275873209d61e1827593f609d600582758d5209d60a88275836209d65bf827580ce09d63a2827583ae09d650a827580d6220a113cc9b044f282c113c7c710a906ce4fb81b393f606ce29681b389ae06ce23a81b393ea06ce08081b3804206ce0eb81b380fe06ce50581b38f9606ce0d881b3941206ce64d8854836327ec0d8ca1303630b040d8c39903630e4c0d8ca7f044d02ae50980ab93ee02ae1dd80ab942202ae49480ab84d202ae4fd80ab806e02ae00280ab80a602ae32880ab880e02ae20480ab940e02ae1b980ab89ae02ae23a80ab93ea02ae08080ab804202ae00b80ab83ae02ae05581b180fe06c602481b1836206ce53f81b3836609d613b827584ea149e1c982c08a072b04281ca7b0be909a6505826993fa09a64ff8269801609a64fb826985ba09a65098269877609a60278269925209a60c182698d3209a63c78c1e809f24a4027c9fd009f27fc027c00b009f1aa4027c4cf009f284c027c71b009f0eec027c45d009f2824027c6d3009f013c134c86b0629013e027826993f609a64fe826993fe09a638d826993ee09a6265826993ea09a60058269857209a65038269834209a63548269821609a6002826980a609a603b8269802e09a613485038042140e50985038776140e22e85039412140e508850390d6140e328850383ae140e1e185038092140e2818527942a149e3a28527904e149e37c85278a8e149e64d88548a0701ac54b404f93fa013e4ff804f8016013e354804f899e013e509804f8e36013e4fb804f8776013e22e804f9412013e369804f811a013e002804f80a6013e07d804f831a013e52c804f896a013e494804f8b86013e18a804f845a013e0278503829a140e508850386ee140e1b685038ef6140e32e8503940e140e391850388ea140e3b8850383ae140e35e850380fe2032027c2b9009f1824027c697140d0016002804f9426013e267804f93fa013e02785038162140e38d85038776140e28185278bc6143a281c00b0a0727dc281ca130a0727fc281c71b0a071aa4281c0770a0727d4281c6d30a07239c281c9fb0a0724a4281c5c30a070714281c0b10a072b04281c5030a4f2824293c39f0a4f0e4c293c3990a4f0254293c66f0a4f282c293cacb0a4f1a7c293c7db0a4f22bc293c77b0a4f08b4293cb7f0a4f2844293c95b0a4f24ec56245038672140e3e38a0a867327dc19cc55b067314b419cc33910a91176005845d93ee11764fe845d942611764ff845d8d521176195845d8f2611761cf845d89221176241845d942a1176508845d8aae11763a2845d92aa11764d4845d94c2117629b8974862b002c18ac93d02eb0c9c5c7404f9426013e267804f8016013e4fe804f93fe013e354804f8e36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8e12282a3849e0a8e15182df811a27e2151c0530547171c151c9fb0547174c151c9f505471a7c151c22f0547281c151c03505470cb4151ca1305470454151c7690547142c151c87b05472824151c0b505470c7c151ca5b0547098c151c87505470074151c3810547171c151c9fb0547174c151c9f50547281c151c03505472844151ca1305471a7c151c8f705472154151c55105471f4c151c00905472724151c987054704ec151c3f9054701fc151c451054723fc4c74277815a09de10a827781ba09de1288277848a09de34f827784ee0a8e34f82a394160a8e00582a393f20a8e3b482a3865a0a8e42a82a390b60a8e3e882a3857a0a8e15182df89f20b7e2ad82df92520b7e0c482df82d61fda151c00b128109de456827784ee0a8e4fd82a394220a8e50982a38ed20a8e08a82a385460b7e3ee82df83a622e2151ca1505472844151ca0b054708bc151ca070547284c151c7c705472824151cadd05471f44151c7c10547002c151c9f905471da4151c7f7054722e4151c95705470bbc151c6930547116c151c6c705470f0c151c9f70547156c151c929054727fc151c9ab05470624151c321054714e4151c6c309e909de005827793f209de5088277941609de50982778b9609de3fb827788ca09de13b82a38e0e0a8e17782a391ee0a8e45c82a3911e0a8e2ed82a389f20a8e4fb82a385be24a213bc5cb04ef282c13bc5bb04ef1fdc13bc68b04ef172413bc9f504ef20ec13bc11504ed0a061ae878084ef0cb413bca1504ef284413bcb4304ef282413bc95704ef22dc13bc31f04ef0f0c13bcb0904ef216c13bc33508e1085650582158cce0856056821584a2085610a8269830609a60928269865a250210ac8030ecd02b612880ad815a08563338215811a08565608215928208561968a84815b284c056c0dd015b0944056c245015b1a7c056c215015b09dc056c0ad04d30eec134c5bf04d31754134ca0b04d30a04134c26905472854151c6c90fed0a06004828182da0a062a8852884d324a4134c5c704d327ec134c03704d3174c134c9f504d30454134c9fb04d30234134ca1304d32c34134cba104d30544134ca0904d308bc134c69304d3281c134c9ff04d3098c134c19504d327f4134c2690f6502b634f80ad842a02b604680ad942602b608a80ad905e02b630380ad87f602b6056828180760a063b4828197420a063ee828194120a061178281942a0a06503828186020a061c08281863e018a13bc08d04ef284c13bc11504ef0f8c13bc277050320bc140c76905032e84140caef05031f74140ca09050327fc140c693142909de2ad8277925209de0c4827787da09de1f18277811a09de4fc8277941609de08a82778b8e09de2e982778baa09de2df827793f609de4fa8277806e09de0a8827784ee0a0650a828192f60a065e2828184420a0615882818e760a063e082818d7e0a0650c828196ee19ca13bc55b04ef0f0c13bc08d04ef27dc13bca1304ef0f0413bc9fd04ef14b413bc54704ef15f413bca0904ef1a4c13bc9ff04ef0a0413bc983170d09a61cc8354842b282c10ac251042b091410ac69f042b22b410aca13042b045410ac7cb042b281c10ac657042b1f1c10ac769042b20bc10aca09042b1f7410ac3fb042b285410ac693042b27fc10ac195042b2bbc10ac9fd042b102c10ac16d042b067421641c18cae281a0b5c2f716e9037650580dd8d3e037612780dd848a037612880dd831a037606e816b82d6070650881c193f607064ff81c1822a070650981c1838208563e382158b7208563c3821594de08564fa821584ee08561a682158b7a08560058215917208564ab8215916e085610a826884ef16cc4ab41c1942607060c681c18d3e070612781c1848a070612881c181ba07060b581c19416070608b81c193fe070650481c184ee070630d81c1854607063e881c18f820702151c18d054727ec151c69f05470944151c0dd054705ac151c61b054722cc151c18f05471674151c35305470d9c37241c190be070639581c193ee070650981c18ece070640181c1889207063c981c193f207062c881c18ac207060e086c284ef284c13bc18d04ef27ec13bc69f04ef093c13bc24504ef094413bc0dd04ef05ac13bca0b04ef27fc13bca6f04ef27d413bc85f04ef1cac13bc27705471f4c151c7cb05470884151c7c10547281c151c5cf054727dc151c32d05471c3c151c9f30547130c151c3e9054727e4151c6c309e909de335818e84d327e4134c07d04d32c24134c3df04d327dc134c3ab04d324a4134c55b04d3217c134c6d904d3130c134c72f04d31cb4134c56704d312bc134c2a304d310944b842159426085608b8215967e11e20b5ca0b02d727fc0b5ca1302d727ec0b5c9f702d724a40b5c4d102d7130c0b5c08d02d727e40b5c3ad02d7045c0b5c76902d7153c0b5c72b02d716440b5c9d10d8503760c680dd93f6037608a80dd8d3e037650980dd81ba05ae0b58215942a08562e38215905e08563ee876882d705ac10ac69f042b284c08b416b942605ae208816b81ba05ae12886ac81bb063406ec9fb01bb171c06ec69f01bb063406eca1101bb27ec06ec0dd02d728540b5c76702d7045418a40dd8d3e037612780dd848a037612880dd831a037613b80dd9422037650980dd93f6037608a80dd882203763b380dd9006) (ReplayFast.packedGroup 6 0x23a4007ca09001f2354007c8e3001f2b04007ca13001f0094007c00f01070944041c24501071a7c041c12501071144041c32501070c7c041c769010723fc041c9fd010709a4041c577010709dc041c0830ab509de0f882778786255a134ca1304d30944134c0e704d32b04134c45104d31a7c134c18304d30494134c32d04d329dc134c02504d3003c134c2450429090e3ac8a14842b1da410ac8ff042b27f410ac8bf042b231410ac461042b27ec10ac9f7042b1ea410ac90f042b27d410aca07042b093c10ac4ad042b22c410acbb1042b134410ac4c3042b274410ac1a7042b066c10ac58f1431039e34f80e78ed2039e0738215811a27e2073c25101cf090c073c0e7042b121410aca11042b284c10ac025042b27ec10ac00f042b0854134c24f04d31ea44fa424f91fe093e4fe824f878e093e1e4824f95de093e4ff824f8822093e50a824f918a093e096824f9612093e5da8400842b037410ac451042b282410ac1730d1104c639a81318e7a2bb2073c24301cf0094073c9fb01cf003c073c25101cf1a7c073c8b101cf1884073c19701cf039c098c00b026327e4098c76902630ba4098c21502630cb4098c24f026304c4134c2950b21093e3e0824f925e071617d88588263002c2a940e78d3e039e01280e7801e039e31080e79162039e0cb80e78486039e50980e784a2039e0738131838a04c6134813183de04c6504813181ba04c6127813193f204c63b4813189f204c6174813188c204c63c78a1881cf003c073c93b01cf26dc073c98901cf1b4c073c3c301cf001c073c69f01cf0094073c00f01cf27ec073c62101cf090c073ca1301cf0944073c24501cf069c073c6db01cf2ec4073c13101cf039c13bc1b504ef114413bc8c50ed109a60128269801e09a634f8269968e09a63e38269945624ba127c793044d090e509824387f6090e45c8a10842b284c10ac69f042b178c10ac5db042b05cc10ac461042b119410ac6bf0cdd071600781c58d3e071633d81c591221fda067cb09151100965098025804a033e06781c59172071612881c58d3e07160fc88ac819f0094067ca13019f033c0e2c1c5042b02344fc41c5942207161fd81c584a2071612281c5849e071642f81c591fe07164fe81c588c207160e281f9958207e62a78854838b09440e2ca11038b282c0e2c18d038b003c0e2c69f038b19bc0e2c871038b1f9c0e2c4f9038b14040e2c4a3038b28540e2c55b038b24a40e2c1891265033e01280cf84a2033e50880cf87f6033e15785da804b282c012c251004b0914012c69f004b1f1c012c7cb004b2824012ca07004b0094067ca11019f2f54067ca11019f284c067cadd019f0fec067c967019f0374067c651019f1da4067c303019f23fc067c12d019f2314067c9fd019f2634067c7b3019f02cc0fc4025941600963e58025940e00963e38025941200965098025831a0096007802584a2009612280258d3e009604680258ed2009601280cf95ba033e06781c593ea071606681c5917203763478a12819b0404066c8ff019b04b4066c8c5019b033406ec9fd01bb27fc06ec8b701bb090c06ec07d05d9033e4fc80cf8ed2033e50980cf8a0a033e33780cf9582033e47180cf9226033e06e80cf91fe033e46280cf819e07164fe81c587a607161f081c586f607164ff81c5882207160cd81c5942a071629081c58f160f2a06eca1301bb22e422840cf93f2033e28280cf8cde033e47180cf9582033e33c80cf8ed2033e47f80cf819a033e4ff80cf86f6033e38480cf8e02033e36080cf88921bfa012ca0b004b003c012c08d004b27e4012c18d004b0944012c69f004b0094067c505019f27d4067ca0b019f003c067c08d019f27e4067c69f019f093c067c251019f0634067c025019f1da4067c7cb019f281c067c7c7019f2824067c7d3019f284c067c245019f098c067c035019f033c06ec41501bb0e6406eca5b01bb040406ec87b01bb0eec06ec5db01bb23fc06ec12d01bb27f406ec7b301bb03740e2c3c3038b071410ac2a5042b0ddc4ab41c581962c2206ec8ff1259033e3e580cf940e033e3e380cf9412033e28280cf80a6033e34f80cf8ed2033e3e980cf9426033e44d80cf819e037619280dd8776037622880dd91fe037646280dd81ba07160e2819393fa064e5038193806a064e131819390ea064e00e819386ea064e1c081938f66064e4e48193931e050e03f898681bb27f406eca0701bb00d406ec26301bb141406ec05301bb2ef406ecbcb01bb263406ec14301bb308406ec9ab015b058c1524025942600963378025877609a2007c251001f0914007c69f001f0374007c0ad001f0854007c277001f171c007c9fb001f064c007c18b001f0a8c007c00f004b23dc012c7b10fed003e012800f801e0b7e3e988ac804b02344fc400f80a6003e2e3800f93f6003e2e9800f93ea003e505800f845e003e503800f806a003e2df800f8baa003e509800f822a003e3b4800f8a16003e504800f8e06003e131800f8726003e1cc800f8592003e00e800f804a003e3fb800f8d92003e345800f9426003e08a800f8ece003e4ab800f9006003e1e1800f8bb6003e4e1800f91fe003e044800f9356003e007886885470854151ca1305471a7c151c2a305bf0cb416fca0b05bf22b416fc79112810a8e13b82a3815a0a8e10a82a384a2)) (q (ReplayFast.packedGroup 6 0x116005804593ee011601f80458906011604680458426011650a80459286011634f80458aea01162e38045940e01161dd8045860201161818045808e01160c180458bc60116516804582e6011605f80458c4e0116437804581c201160d08045899601165988045870201164fa8045941201160178045808a007e131801e811f002c047c03f011f120c047c08d011f084c047c943011f1a7c047c615011f0514047c5c7011f0eec047c183011f176c047ca2d011f22b4047caf7011f281c047c301011f0c0c047c0bf011f0384047c381011f00bc047c23305a9011e241844e807f0eb401fc0a5007f023401fc9fb007f185401fc483007f084c01fca15007f097401fc943007f1a7c01fc22d007f002c01fc183007f178c01fc5db007f104c01fc207007f038401fc54b007f0a4c01fca07007f0c0401fc303007f0e0401fc08f007f011c01fc02f007f00fc05dc415017702ec0f9caab03e727d40f9c2d503e712f40f9c03503e704cc0f9c33503e50a4e0c1829281df1ecc077c0ef09d9029604680a5890602964a180a58d3e02961d680a58306029605282d1940e32aa149c69f045d029624180a5875a029604680a593f602960c180a58526029612e80a593fe029616880a58402029620c80a59286029634f80a58602029618180a5814a0e0205fc00b017f140c05fc0bf13e9029605284db9106136e08281d685a3120c227429389060a4e12e829385260b4600282d184120b461dd85da85270234149c9fb05271854149c4830527250c149c21305272854149c25d052708b4149c21f0527149c149c573052716d4149ca0705270c04149c0bf05272b04149c8e905270b44149ca0905270a4c26dc05109b70b0c26dc4db018902fe50a80bf860202fe34f80bf801602fe05f85b98b7e16e62ea85b98d921fda05fc69f017f28b405fc66f017f031405fc0bf0b73142c2dcc5890b7301c42dcca090b7324442dcc0df17bd16d604685b5928616d634f85b5995616d620985b5801616d647185b591aa16d614d89968ae7120c227455793f6155e08a85578b7e155e2ea855782a2155e36485578f66155e3668cae8a971a7c2a5c00b0a97014c2a5c73f0a9705dc2a5c2cd0a9728242a5c5d50a971b242a5c7c70fcd149e04685278016149e4fa85279286149e281852795822a12281c5d30a071a7c281ca2d0a072aac05f44ef8766203214fc7d3053f1f1c14fc29f09df2a6c504427f845a09fe49d827f927a09fe13f8996819727d4065cab501970b04065c39301970144065c26301970e14065c8ad01971814065c0cb09cb0e04272c07109cb003400f44db81be01c226bc0391251133e3e384cf8a8e133e29b84cf99362152169c9f905a701c416944b9845a12e611584b9940612e6550893e895f27dc257c52d095f151c25243f38726115215fc071109d07260e482bf942a0afe2ad82bf92520afe15882bf83120afe0f782bf857e0fca251ca0109471204251c0ab04b1128629c854a893f280424fc59f0a3d126e43689f6893308b4272447992a6064223ac73108eb28c442443d587aa27e2238c3c308e30f044ab445d93fe11760058ac888b71284500442d940210b6111842d88fe0962130c48304c311fc130442594261096208842588fa11420afc14d02bf057c0aa430595e60c1623f8b1881b70c1406dc0db01ad10564ff84158d5210563a2860a8803302c200cc0d0803300c200c80118cd0fd63b783f58d5212621f6c7c307db206442a43e393fe0f8e5e18ba6879b251c3f643cb95f228221cdc9fb073705441cdc03712510de62dd886e86cf2b041b3c49106cf0cb44a043618d521272151c03712510976151825c86ab28041aac18d04b10d4e3e9835394260d4e2248854868706741a1c141070909fe10f827e866b05ec19acac1066b0ddc19ac483066b1f4c19ac7cb066b1f1c19aca09066b0e7c19ac33506872aac1a1c9f50687098c1a1c0ad18410cd63ed833592322afa193c0370f410b7e16f832786ee0c9e2418327875a0c9e2048327848e0c9e4948327875a0c9e16f8327801e0c9e241832793ee0c9e18a83278f320c9e3bd83278c260c9e4fa8327849e1da218ac08d062b27e418ac101062b27d418ac59f062b041418acaa305f70cb409242ed875a0bb64fc82ed8c0e0bb626d82ed8a9e0bb656082ed8b3e0412170c6b714150b7e2508a00843b1a7c10ec51f043b08bc10ec21d05bf282416fca0b05bf22e416fc9c705bf2b0416fc5630fbd08761708a0a842702ac12b40978726025e15780978d3e025e1e18097873e025e1d6809794b6025e1cc80979582025e4fd80978266025e0b38097823a025e3d98097870a025e032809780ce025e0eb8097812e084e4fc82139556084e4fa82139612084e3d9821393fa084e109821d8d5208765bf821d8e8a087650a8062842727fc3244097800a025e4418097812e084e20c8213843a084e3758212855f27ec157c14d055f2aa40a742a3801e095a010c0750041046e401811a84ef07bc50c41c5941607163e081c5838a167212fc6b504bd09a6209889284a327fc128c9fd04a3066c128c39d05b1003e0078a0a848b106426940ff93ee03fe4fd80ff943203fe45280ff991a188a073c9db1429020e096808391fe16d2012c0ff13f9003e007802587f60096007802590061d9a007c0e7001f) (q (ReplayFast.packedGroup 6 0x314026c00b009b0ae4026ca07009b27dc026c0bf009b120c026c1f3009b0134028c65100a324a4028c55500a31344028c69900a3045c028c78f00a3171c028c06f00a326c4028c85b00a30144038c9ff00e3307c038c66f00e307a4038ca5300e31624038c41b00e32f8c038c51100e30c44038c3db04e50146241805183e6014604780518016014615c8051940e014602680518ca20146037805190ae01463e98051818a014621c8051936201464fb80518aaa01464fa805194120146028807184c601c6164807181be01c605f80718d3201c63fb8071920601c62948071873201c608b80718f1e01c6494807189a201c626180718ab601c60a4807182f601c62098071844a01c603880bd931202f62d380bd927602f615880bd82d602f636480bd8b0e02f61d980bd8ce602f61c280bd8d7e02f605782d280e3171c038c95500e327f4038c19b176101be005806f890601be15c806f940e01be026806f8ca201be062806f8d3201be08b806f8b8e01be05f806f83e601be3c7806f93ee01be2aa806f93ea01be03c806f925201be047806f82f601be421806f983e01be4ff806f956a01be03780718b2e01c649e80718fee01c64ea898880df27dc037c55b00df000c037c52d00df14e4037c38100df27f4037c6e300df17dc037c7b300df04bc310404d85720136503804d809a01be03c806f8aaa27d2026c0c5009b120c026c1f3009b023c026c17b009b0ae4026ca07009b27dc026c04d00df27f4037c00500df2ad4037c07100df2824037c39900df1a64037c9cd00df1554037c52d00df27d4037c06f017b098c05ec0af017b0dac05ec163017b0b4c05ec2a5017b1f4c362407193fa01c63e3833880df27d4037c26300df0144037c48300df2ad4037c0bf00df0e14037c06f00e30c04065406f89ca27d2026c483009b023c026c149009b0314026c17b009b104c026c0bf009b0f1c026c3c9009b0134037c79300df0e64037c38500df1a64037c92300df1f04037c0bd00df002c037c9f700df156c037c92900df1554037c85b00df0aec037c9f500df307c037c9ff00df2ad4037c7cf00df06ac037c38100df2634037c07100dd02f63e080bd8f2602f634c80bd878602f600580bd857202f650380bd93ee02f642980bd90fe02f62d380bd8ab602f649480bd8aaa02f615880bd8dce02f64fa80bd983e02f602880bd84c602f64ff80bd956a02f63e780bd835602f61c080bd8e9a086a026c1f3009b2824026c207009b2044026c9d9009b2064026c3c9009b0f1c026c0c5009b120c026c1f3009b023c026c439009b002c026c0bf009b000c026c381009b0384026c699009b0304026c04d017b171c05ec9f5017b05dc05ec0770179030627780c0840f2824103c7c710a9023e2ed808f8f22023a0f9c48303e728540f9c14903e7176c0f9c0dd03e70cb40f9cbbb141105262418149815605262af8149818a0526005814993ee052605f814988260526208814993fe05260028149878205264948149822e05262ad81498f1e052660f81498562052616e8149851a052629f8149941e07d2062c483018b0eec062c5e3018b0b04062c32d018b2eec50440bf890602fe1d6818281771b7405dc6d501771aac13440a5806e02960d089fa811f0cb442a40478906011e38785e2807f00fc023c791008f0cb442a403f890600fe542803f811a00fe241803f928600fe34f803f958200fe01f8047940e011e3e588ac808b25cc4ff403f808a00fe4fd803f86ee00fe560803f811a00fe01f80478906011e1098047942a011e4a180478d3e011e12e8047845a011e4fb80478016011e023808f843e023e4fe808f97c2023e1d6808f8bb6023e43c808f8826023e294808f86c6023e112808f91e2023e418808f9072023e13f8988808f2b04023c3ad008f0234023c045008f27ec023c377008f00fc023c483008f084c023ca15008f250c023c69f008f0974023c22d008f002c023c5db008f21e4023c40b008f104c023c529008f0f0c023cabf008f23c4023c997008f24ec4c44045807e01162418045811a01161098045942a01164a180458d3e011612e8045845a01164fb804580160116022804793fe011e05280479582011e0478047940e011e02380bb882602ee21980bb915a02ee3e380bb8e7202ee50480bb8f2602ee3fb80bb91f202ee47880bb932e02ee05d80bf829202fe0a580bf90f202fe49d829e817719bc05dca1501771f0405dc00b01772d5405dcc1f0177210c05dc61d10b502962418a84808b120c022ca85008b120c022c25d008b087c022c9fd008b002c022c03f008b0234022c213008b2854022c943008b1a7c022cac1008b023c022ca07008b011c022c413008b10cc022c045014b21e4052c225014b2ce4052c831171d023e57b88ac808b0234022c483008b250c022cac1008b0974022c00b008b27dc022c69f008b081c022c8ad008b22a4022c7c7008b27d4022ca09008b0144022c077018900fe241803f811a00fe4a1803f8d3e00fe12e803f801600fe01f8045811e011602280a5843e029605280bb8b7a02ea052c08d014b120c052c943014b1a7c052c0a5017f084c05fca15017f2b0405fc931017f281c05fc303017f0c0405fc045017f011c05fc7cf017f030405f40bb93fa02ee1a480bb869e207a052c483150901164ff8045811e) (ReplayFast.packedGroup 6 0x215404bc175012f1f9c04bc3b5012f0c4c04bc933012f0e0404bc7ab012f13dc04bc7ef012f18f4339408f93ea023e50a808f9956023e503808f8826023e3e9808f811e025e04b80bb8fd202ee49980bb871602ee27b80bb84f602ee33980bb854a02ee0e7899281430f0c050c9550811025e2cb809790a6025e3be83cc811f1b243fb4065822a01964fb8065925201962ad8065942a019616e8065831201961a48065869a0196080806593ea019626380658926019649987f680bf01ac02fc9f700bf01dc02fc00500bf013402fc9fb00bf014402fc03f00bf24a402fc55b00bf285402fc4cf00bf282402fc48300bf02fc02fc06f00bf170c02fc24100bf0eec02fc04700bf0e6402fc39300bf047402fc13300bf017c032c065011f1d14047ca3f011f1f64047c3c3090901966558065940e01964fd80659412019655a806580ca023e0d8808f870a023e03c808f815e023e1c0808f834a023e44181d680cb0194047c067011f086c047c0a103ad017e026805f93f6017e028805f817e017e035805f93ee017e03b805f800a017e005805f9252017e2ad805f899e017e504805f8906017e2e1805f8776017e023805f8732017e1c9805f823a017e06e805f8826017e36e805f8daa017e05d805f93d6017e4a3805f9312017e242805f818e025a028c3ad00a3002c028c9f700a324a4028c5c300a30134028c06f00a302fc028c9fb00a30234028c4a300a32854028cc2700a3053c028c14d00a3017c028c48300a301dc028c00500a30964028c051011f2824047c22d011f156c047c06b011f151c047c047011f0374047c399011f0e4c047c413011f0e14047c3a1011f059c047c409011f0894047c955011f1fe4047c831011f23c4047c27f131101de035807793ee01de49480778b8601de0378077809a01de4fd8077817e01de0468077890601de03b808f84b2023e0f6808f984e053a03bc06b00ef00fc03bc52d00ef27dc03bc55b00ef151c03bc3bb00ef023c03bc06f00ef013403bc0bf00ef120c03bc24100ed023e241808f811e02f62f180bd858202f619680bd97762822047c399011f2824047cc9b177501de4fb80778ab601de37380778de201de2a480778a5a01de4fd807780ee023e1da808f8652023e2d0808f8bb6023e209808f82f6023e3d9808f811e02f60fd80bd878202f650a80bd8b2e169a047c1e700f308bc03ccc2700f304845034077801601de4fb8077925201de2e1807780ee01e60f2807993f601e6613807983760e6a03bc70f00ef002c03bc9f700ef156c03bc6e700ef1bc403bc54900ef14b403bc9fb00ef178c03bc5db00ef104c03bc17b00ef1ecc03bc1fb00ef0f0403bc3c700ef285403bc5a700ef0e1403bc59700ef0ecc03bcc2700ef110c03bc55700ef0e6c03bc6c900ef138403bc9470f5501ae1dd806b80de01ae05f806b995601ae241806b801601ae4fb806b807e01ae05f806b809a01ae4fd806b80de01ae494806b8b8601ae387806b8bc601ae2ed806b93fa01ae613806b82f601ae14c806b848201ae0c6806b80d601de50a80778ab601de0c48077940e01de03b807993ea01e626380798ba601e6294807980f2023e3d9808f82a2023e04780bd8376123a047c529011f27f4047c3c7011f002c047c5d3011f27ec047cc27011f01e4047c7b3011f0e14047c0f302a101e60038079873201e62498079941201e63e380798d9a01e6167893280ef120c03bc9f700ef02fc03bc04d00ef27ec03bc06f00ef24a403bc5c300ef1c3c03bc5e300ef176c03bc9fd00ef309c03bc17b00ef01dc03cc40900f30f1c03ccc2100f3054403cc7b300f30e6403cca0900f31f1c4564077890601de005807793ee01de01f8077817e01de026807793f601de0378077925201de2e180778e1e01de2f180778bb601de4fe8077984e01de0bd8077853201de1208077831a01de0358077942a01de294807780e201de03b807987e201e622b88ac80ef01e403bc00b00ef120c03bc40b00ef0c0403bc0bd00ef01dc047c101011f023c060c25f03ad02f64fe80bd93fe02f60cd83e2811f25cc047c93b0da501c62ab80718b7e01c62ea8071873201c6386879e80d7309c035c9fd00d701ac038c3c100e308bc038c40b00e3281c038c30100e30c0c038c38100e3067c5d3406f809a01be4fd806f93ee01be241806f8d3e01be028806f941201be1dd806f858201be1c9806f925201be2e1806f80de01c64fe8071853201c62d5807186ee11ba037c48300df1a7c037c3bb00df0134037c9fb00df0234037c4a300df2854037c0bf00df01bc038c3c300e32554038c40900e32f54038c11f10ad01be241806f809a01be4fd806f93ee01be1dd806f801601be296806f8d3e01be028806f941201be06e806f882601be494806f8b8601be2ad806f858201be1cc806f872601be046806f894601be50a806f84b201be116806f817e01be2d3806f8fea01be2cb806f923201be42a806f80de01c61898071862201c63d58071910201c64ff8071817601c65bf8b8280a30eec028406f811a01be251806f942a01be005806f8ec601be478806f91f21542028c05100df27f4037c7c700df0134037c9fb00df27dc037c48300df011c037c92900df1c3c037c5c300df176c037c17b00df0a64037c5ab00df0ddc3b540518f8e0ce2026c3ad009b)))) (q (q (ReplayFast.packedGroup 6 0x1623f800588220016002806b81c201ae34f806b819601ae007806b842601ae03580ab81be02ae2ad80ab93fe02ae05880ab881e02ae20680ab815603a622380e988e203a63b380e992ae03a650480e98bce03a637880e9873203a643b80e9935603a62e9828281c3284c070c0c501c311fc070c0ab01c3023412c40df8196037e11c80df9426037e20880df93fe037e06280df88fe037e05580df811a037e50580df8e1e037e12c80df8016037e50580df9426037e06280df807e037e50880df80d6037e23f80df888e037e3b380df843a037e50480df9006037e2f380df940e037e43b80df824a037e08a80df8ba6037e39f877e8197284c065c0c5019711fc065c9fb01970114065c32b0197111c50440c5811a280205dc9fb017716f405d404d8336086a022ca13008b0114026ca11009b1c6c026c04d1415030650980c18e36030602280c1942203060268a0a817f1edc5054097913e282a03bc39f08d901160228077811a2802022c0bf008b282c022c5db008b1a64022ca13008b00fc022c00b008b1d9c022c08d008b01dc022c17b008b2b04022c117008b171c022c045012f285404bc411012f27fc04bc0470365011600580458b8e01165098045807e01164db804588d6011610c804593fa011602280979426025e02b8097843e025e04b80c1828a096205fca13077501de0468076817b087c12e40bb85ae188203bca1300ef002c03bc5e700ef280403bca0b00ef00fc4a44071941201c601f807192ae01c63878071812a01c62e780718fa601c655886de80af01c402bc07700af1a6402bc00b00af00fc02bca1100af252402bc70f00af02ec02bca0900af255c02bc21900af26dc02bc0bd00af025402bc39f00af015c05fc0bf01831674060c48901831e54060ca070183098c060c55513e902fe01f80bf801602fe50880bf929202fe40180bf8e1e02fe4db80bf843202fe4ab80bf817a02fe04a80bf873e02fe22580bf882602fe47880bf93ae265a05ec803017b002c05ec5e7017b1e4c05ecac1017b019405ec9d70fed02ee01f80bb801602ee4ab80bb843202ee4db80bb817602f647880bd938a02f64eb899681771a644c2407780ee02ee03880bb8d32025e04b80bb8e1e02ee3fb80bb8b3a02ee56080bb8f9602ee50380bb910a02ee2aa89f4812f00fc04bca11012f002c04bc9b7012f23c404bc957012f275c04bc3c3012f174404bc621012f10f422c4077807e01de508807780e201de4ab807792aa01de4fe8077929201de4018077878601de387807780ee025e04a8097831a025e34c8097822e025e3aa80978896025e04b80bb843e02ee05e80bb93aa02ee42b80bb936202ee57980ba817b27f405ec21f017b025405ec18d017b045c05ec755017b261405ec4890177282405dca0701772b1c05dc375017708345d8409780ee025e34c8097812a025e01f809792ae025e3878097812e02ee4eb80bb930a02ee2ce80bb891202ee3e980bb940e02ee2aa86a4812f27fc04bc03f012f002c04bca11012f252404bc803012f1c3c04bc077012f025404bc699012f045c04bc44b012f104c04bc47f012f24f404bc219012f26dc04bc2911589023e642898480ef00fc03bca1100ef002c03bc95700ef255403bc9fd00ef252403bc80300ef086403bc9b700ef1c3c03bcacb00ef179c03bcac100ef01dc047c087011f27fc047c647011f10c4047c11700c9021e10f8087811a096203bc95500ef27f403bc00b00ef1a7c03bc13d00ef1fdc03bc8f100ef275403bc9d700ef265c03bcab500ef1a5403bc5e100ef156c03bc08700ef26c403bc55500ef281c03bca0900ef0afc4fa4071807e01c6038807793fa11aa038c00b00e300fc038c9fb00e30144038c06b00e3156c038c92900e30624038c23900e30634038c09500e31a7c038c07700e3200c038c18300e308bc038ca0700e30a74038c15100e31a7c038c9fb00e300fc038ca1100e30634038c09500e3200c038c18300e3002c038c8f700e31c3c038c5e700e301ac038c13b00e31ecc038c071011f0e64047ca09011f1f1c047c6cd011f13ec047c2cf011f24cc047c1ef0cdd01de01f876680df002c037c06b00df0254037c80300df060c037c04700df1b243fb406b942201ae49d87e080cb27fc032c09500cb002c032c80300cb2b2c032c18300cb2b14032c6cb12e5017e508805f869a017e1a5805f868a017e49085fc80a327ec028c03f00a32844028c23900a31c3c028c14d00a30554028c46b00a30fe4028c9fd00a30464028c7b300a3261c028c0e900a3281c028c9c70bc5011e2df886e807f01bc01fc04d007f27ec01fc0bf007f00fc023cbd5115900fe03b803f800a00fe035803f93ee00fe2ad803f890600fe01f80478822011e1dd804781ba011e2678a08807f0eb401fc04d007f017c01fc39b007f27ec01fc101007f01bc01fc04d007f27ec01fc051007f02fc01fc03f008f120c023c06b008f01dc023c005008f0634023c9f7008f017c023c39b008f2ad4023c929008f156c023c4cf008f2824023c04700cb0e4c032c065011f0454047c18b011f0904047c5c3011f0354047c0d3011f0f4c047c9f7011f002c047c929011f27d4047c4c7011f2854047ccab011f281c047c55b011f133c047ca09011f0374047c2dd011f14b4047c189011f02bc047c08f012f) (q (ReplayFast.packedGroup 6 0x1bc038c9f500e30444038c19b176101be350806f88ee27da032c0fb00cb0014032c6a100cb1da4032c06f00cb0454032c8b100cb1884032c2e900cb065c032c61f00c901be15e885a80cb002c032c1c50d7d018600280618f8e15fa02fc04500bf0f0c4ab4045808a282a02bc7c70afd01163508045822e01162418045809e0116022805787f6259a022c005008b002c022c057008b2854022c6a1008b1da4022c483008b003c022c04500bf2bbc02fc3bd00bf0f9402fc9ff00bf153c02fc85100bf250402fca0700bf017c030c10b00c314144fa405f8016017e029805f8a16017e0bc805f9412017e322852e808b120c022c04f0089015e2418057809e015e0228057800a015e00580578906015e35080578ed2015e39b805793fa015e08b8057874a015e4ff8057845a015e1e4805787f6015e2a7805790a2015e4a080578b22015e50380578ad2015e3ee80578436015e16d8057821a2eba027c00b009f282c027c04f00af119c504404f9416013e027805780a2015e50880578ece015e4ab805780ae017e08d805f8d42017e3b4805f90b6017e4e8805f93b6017e50a805f88fe017e002805f857a017e4fb805f9282017e2c8805f9252017e0e1805f914a017e45f80dc80af002c02bc39f00af1a8402bc76900af0cb402bc44900af11fc02bca1500af119c02bc9d700af122402bc59d00af281c02bc7d300af173c4864051801601464fe8051890601462338051941201461cf805180a2015e1968a8480a30014028c00b00a31a84028c76900a3119c028ca0900a30e7c028c22d00a31f7c028c85500a3216c028c9d100a3281c028c7d100a30af4028c9f700a31ea4028c92900a30c0c028c30100a32504028cba300a327d4028c4c300a31644028c1c300a321f4028ca1900a30c7c028c72b00a322fc028c38100a327fc028c1ad07f9013e0278051941201461cf805180a2015e50580579422015e35080578756015e245805793fe015e08d824280a3002c028c00500a3120c028ca0b00a32f5c028c73500a31ccc028c8ff00a31454028c9d100a327dc028c92900a32504028c4631149013e435804f965e002a023c047009f28dc417404d8d520742023c3fb0d4d01161fd840a807f00145c4400b93f2001638d8005800a002e50a800b9426002e505800b807e002e508800b801601164fe804592aa255a005c05100170254005ca0b00170014005ce61001738c4005ca13001700fc005ce4d001708a4005ca1500172844005c04f001701c4005c00b008b0a14022c08f008b200c022c93b008b011c022c0d3008b0354022c70f008b026c022c045009b179c026c5db009b300c026c17b009b24a4026c057009b0454026c0ed009b017c026c9ff009b3324026c099009b087c026c087009b14ac026c7db009b062c026c529009b08bc026ca07009b3544026c061009b0194026cb8b009b029c026c677009b18fc0264065811a019667f8065986a0196273806591760196433806598520196278806599320196472806591ae01964928065822a01965b0806593ee0196027806598f201965f88065981601966128065988a0196032866e80d7139c035c8bb00d730a4035c4f100d73264035cc9500d72334035c8df00d706f4035c86700d72394035c8d700d72494035cc8f00d72324035c30700e501864ff8061850e018613e8061870a0186048806183560182032c4e700cb22ec032cc2900cb13c4032cc9900cb3254032c8cd00cb237c032c1bd00cb01c4032c00500cb2854032c0f300cb0404032c9f500cb141c032c49700cb2824032cd7f00cb19f4032c2b300cb319c032c78900cb12dc032cc9100cb2324032c8dd00cb311c032c2b700cb2f64032c8d900cb230c032c2530eb9017e509805f9416017e01f805f9422017e005805f80a2017e04a805f811e017e002805f942a017e387805f9596017e49e805f9276017e037805f8d3e017e043805f8c8e017e02f806a808f002c023ca13008f282c023c03f008f2844023c08f008f24ec023c051008f0254023c005008f2854023c04f008f02f4023c25d008f2f34023c9ff008f08b4023c529008f011c032c06501571e443cf408f9426023e505808f807e2522028ca1300a3282c028c051011f281c047c071011f013c047c0fb011f1c3c047c071011f0634047c005011f2854047ca0b011f284c047c03f011f015c047c957011f0e54047c4bb011f1f1c047c11f136101ae1488ac480a301ac028c07100a30634028c00500a32854028ca0b00a3284c028c5e100a31f7c028c0fb00a3271c028c051011f0e54224406b941601ae509806b807e1d9a027c08f009f284c027c71b009f282c027c8e9009f2824027c32b009f013c035c07100d70254035c18d00d71994035cac100d708e4035c06b0157271c055ca07015702ac058c0fb097502ae03880ab831a02ae00280ab942a02ae50980ab93ca015a047c2e1011f023c055c8030157060c505408f8ece023e509808f807e282a038c071011f02345004071941601c64fd80718d3201c6509807193f601c63878071818201ae509806b807e01ae4ab806b800a01ae50a806b857201ae2aa806b940e01ae4fa806b811e01c2002ca0b000b284c002c0c5000b0014035c47f00d71c3c035c3bb0bb500160058005941600165098005818a001601f80059422) (ReplayFast.packedGroup 6 0x1c4039c32d00e71334039c12500e71a4c039c82500e719dc039c93100e7281c039c65100e70f0c0e44071941601c635080718ed201c639d80718e7a01c600280718bfe01c6589855280df002c037ca0b00df20d4037c04500df171c037c68900df2824037c6a100df122c037c9fd00df1da4037c72f00df27fc037c19b00df200c037c93b00df01c4037c48300df271c037c3eb00df255c037ca0700df1234037c9d700df276c037c7f700df216c037c8d500df0cb4037c57700df04dc0374071800a01c60058071927a01c635080718ed201c639d80718e7a01c62248071928201c62c8807190b601c62ff807189f201c61a08071914a1582032c00500cb0cb4032c66d1281017e0e9805f88a2017e377805f834e017e100872280af011c38f4051800a015a027c005009f002c027ca0b009f0114027c9fb009f003c027c9f7009f0144027c0fb009f0194027c05f009f27f4027c767009f1e64027c929009f156c027ca07009f013c038c54700e313f45754065806e24a202fc00500bf282c02fc05100bf011402fc9fb00bf03ec02fc00f00bf185c02fc15f00bf053402fc11900bf203402fc76700bf120c02fca7f00bf24a402fc55b00bf013c02fc94100bf0cb402fc44d00bf23143834051808a01464fd8051801e01464948051806e0146028805f8906017e4fd805f81f6017e586814c80a30014028c92900a3156c028c04f00a317144ab404f8016013e0f7804f8312013e505804f8b3e013e383804f8cda013e27c804f8fee013e456804f856205aa022c59f0089011e196804788261132022c769008b1d7c022c045008f011c027c8030ecd011e3af804780be011e027804793ee011e087804783a6011e3ee8047942a011e23f8047808e014619685e2808f0014023c9f7008f2504023c591008f0a54023c1c3008f19b4023c7f7008f10ac023c2ef008f22944944045800a01160278045890601161fd8045808e011602280518cd201462a78940808f017c023c483008f013c023c6ad008f23fc023c9fd008f011c028c0511415018622a806189a612c2023c3fb008f120c023c22d008f04d4023caf1008f27fc023c19b008f0e74023404580be01161fd804580c201164fe804581ee01162418045809e011602280658d5a0196462806594fe019631080658c3201960328071825e01c61b880718f1a281a032c00500cb0fec032c9fd00cb0114032c04f00cb120c032c6ad00cb2a14032c32d00cb1184032c8bf00cb1bbc032c3ef00cb08b4032c48f00cb066c032c1a700cb0714032c58f00cb22944fb4061890601861fd8061809e018647f845080bf017c030ca1100c30184032c3eb00cb017c032ca1100cb0194038c93b00e30184038c47f00e32854038c72f00e327fc038c48b00e3171c038c22d00e30114038c9fd00e32854038ca0b00e3066c038c48f00e304fc038c57700e323c4038c8d50fed019602f876680c30eec030c04f00c3111c030ca0900c3158c030c00500c3002c030c05f00c32844030ca0b00c3013c030c5c700c308b4030c7df00c3281c030c04500c30714030c9f300c31644030c94100c30a54030c1c300c31d9c030c91d00c324f4030c8c500c322fc030c8ff00c32b24030c57100c327f4030c15900c3261c030c62100c31864030c19704ed017e1dd805f9416017e02f806180a201864fe8061890601862238061941201862e38061809e018602280618ac601860e2806180c201964958065880e019650a80658262019639d806580ca01c650380718f9601c6135885a80cb0ddc032c62100cb1864032c19700cb00142a94061809e01862418061877601862238061941201862b1806180c2019602f8065941601962e38065845a0196022806587de01963ef8065940e01961b8825080c30eec030ca0b00c3017c030c9fd00c3120c030c22d00c3111c030ca0900c3171c030c04f00c30114030caef00c30184032c8c500cb0194038c56300e31f7c038ca0700e30dc4038cbb100e306741c24065890601961b58065940e01962b187de80c30eec030c48300c3013c228405f875a017e47f805f8906017e228804f9416013e3508116808b01dc022ca0b008b0114027c6a1009f1da4027c061009f2824027c065009f017c027c04f00e30cb4038c07100e7281c039c7a900e727d4039c03500e701cc043c8030ecd01ce1968073801e01ce037815680e31bcc038c7cb00e3200c038c85700e3255c038c49101cd01be1ba806f96fa112a027c005009f002c027c05f009f013c037c06f00e327d4038c505128101be3ef806f940e01be630885480bf013c02fc06f00bf017c038c7df00e3281c038c9f500e32154038c4d708ad017e032805f808a017e508805f8d42017e3b4805f80be01c6038807388921d9a038c47f00e32854038c7dd00e322e40e9405f865a017e032805f801e017e02f80718d4201c60308071941201c6037807193ea01c602a807182f201c63b480718b8e01c6038807388fe01ce50a8073874a01ce39b8073877601ce4ff8073889601ce4c08073841a01ce0ad82d880e30cb42a2406f8b9201be350806f88ee27da032c04500cb1d9c032c6a100cb1da4032c06500df0cb4037c0fb00df0454037c05f00df08b4037c80300df112c037c49100df2314037c8ff00df2854037c9fd00df0e94037c9ff00df))) (q (ReplayFast.packedGroup 6 0x1de4fa80778a0a01de1ea80778cf201de380807780ee020e4e3808388fe020e5038083942a020e12380838e6e020e3ee808393fa020e04689e280ef002c03bc00500ef27ec03bc10100ef27d403bc9d300ef0cb403bc59f00ef041403bcac100ef1da403bc23700ef01bc03bc54f00ef112403bc4ff00ef06e403bc3b9010501ce22d8073809e284a037c00500df27ec037c02500df0fec037ca1300df2dec037c59f00df1da4037c23700df01c4037c2ed00df2e84037c07700df2824037c92900df0374037c03700df2314037c8ff00df0534037c2af00df0f4c037c1b70a4100965098025941600965e28025804a01be22d806f88fe01be50a806f8e5e01be39b806f8b3e01be125806f801601be4ff806f93fa01be0cd806f88b601be5bd806f942201be23f806f942a01be2c0806f87d601be3b3806f83ea01be49e806f8942156a012c005004b0094037cba114110096012806f80de01ce5058073978a01ce2cf807380e6023e0478091801202464628091872602462a8809189fe024648e809185021fda047c025011f01bc047c5c7011f27ec047c239011f0454047c071011f0554047ca0b011f2f14047c073011f1774047c0dd011f178c047c8ff011f0e644ce4073800a01ce005807380de01ce08a8073804a01ce505807380e201ce1968073817201ce4a080738a0a01ce4fa80738b3e01ce2e380738a1601ce333807393f601ce3ef8073941201ce11c8073940e01ce47b807384c601ce2a88073803a01ce004806880df167c037c00b00df01bc039c9fb00e7282c039c5f300e7013c039c68900e72824039c76900e708b4039c3bb00e70094039c073011f2b04047c767011f0374047c125011f1124047c8c5011f04b4047c8ff011f02e4047c595011f0c94047c353011f1f7c047c9f5011f04040c9407380de01ce2f980738ed201ce505807380e201ce4568073801601ce0278073955601ce4fa807393f601ce3448073941201ce1dd8073820a01ce06e8073918a01ce47f807393fa01ce2d680738f96281a037c00b00df0014037c02500df2844037ca0b00df17cc037c76900df013c037c76700df24f4037c93b00df1a24037ca0900df0eec037c0dd00df1184037c8bf00df01bc039cac100e70114039c44900e7130c039c59100e710dc2b0406f812201be33b806f8fee01be2328072808b0014022c0dd008b1124022c461008b07142a9402580160096037802593f600965058025906a009602280258b8e00963448025941200963d4802593ea00961dd80258d4200963b48025804a023e12780dc804b002c012c06f004b27ec012ca0b004b20d4012c045004b0eec012c575004b281c012c7a9004b27d4012c5c7004b1a24012ca09004b0254012c08f004b1b3c012c6a1004b1da4012c22d004b1944012c989004b1884012c6d7004b009404cc8c501b9025613180958732025608985b6811f002c047c06f011f27ec047ca0b011f20d4047c045011f171c047c689011f2824047c7a9011f27d4047c575011f281c047c3bb011f1a84047c769011f08b4047c6d3011f023c04ac0dd012b093c04ac651012b24ec113408f800a023e4fd808f8d42023e560808f94ee023e224808f842a1142037c06f011f071c18a408d82ca27fa037c3bb00df002c037c08d00df116c037ca0b00df2f14037c59f00df01c4037c06f011f023c04acaab012b27d404ac8ad012b026404ac005012b002c04aca0b012b2f1404ac09b012b167c04ac091012b0254053c593014f1404053c16b0fed026e158855a8133026c4944095801602562cf809581220256555809593ea025604c8095941602565e2809588b602560388095852a025604a80a78a02029e3fb80a782d6029e494809b8986026e2628c7c812b08b404ac66f012b19cc04ac2cd012b156c04ac5d5012b0b9404ac1af0bb102460058091800a024627c809183c6164a047c00b011f08b4047cac1011f23a4047ca09011f0494047c451011f0cb4047c0b9011f1654047c31f011f0c94047c8c5011f23fc047c7df011f07e4047c9f5011f1f4c0c9406f941601be5e2806f812a01be037808f93fe023e396808f8e5e023e395808f942a023e494808f8ab6023e0c4808f800a023e005808f824a023e1b3808f865a023e4e886be80df0244037c45b00df01c4037c75900df2854037cb0d00df01bc04740958122025622d8095812a026e04c809b942a026e4ff875881232b04048c099012302444ff4099801602660028099941602665e280998b3e026639680998e56026649480998ab602660c48099915a02663fb80998442026617b80998d86026635f859281230254048c09114290256038809580de0256586808e80df171c037c06f0da502460058091811a024650580918822024604880958b8e0256344809594120372048c07101232c34047c23902990236027845a810f1dec043c037010f16ac4fa40778b3e01de613807797aa07e2038c69f00e3003c2f9406f801601be505806f906a01be350806f808a01be3b4806f8e7a01be39d806f8b8e01be038806f927601be0378077958201de41280778fee01de23280778cee01de27c8073912201ce452862480e3002c038ca0b00e320d4038c04500e3171c038c68900e32824038c6a100e31da4038c72f00e327fc038c80300e32844038c48300e3) (q (ReplayFast.packedGroup 6 0x1433f40db8a02002a06bc4f900150356002859081a7142c00540cd8b02002a065c81500150326405800a818b206400540c18a0a002a05fc00501ad02f62b5800a8163159400540ab8b06002a053c56d001502662b3800a811f00142c94077800a2502018c7d3006100f601e8a1280c327dc030c4d51251012e002804b8096018606480da807b282c01ec03d00c30eb4030c85500c3120c050403d807a018652c8a08807b002c01ec03d00c303ec030c82f00c3069c030c3ad00c3018403bc04f00ef120c03bc35500ef08b403bc18d00ef0e7c03bc0a100ef228403bc09900ef05e403bcbb313fd00f63e5803d940e00f63e8803d97aa00f6027803d890600f61aa803d814e00f601e8077843e01de4fe8077801601de002807793ee01de50a8077809e01de241807786aa01de11680778b0201de2ad807785ba01de5c780778a8201de0478077902a01de4a080778b2201de0e1807780ee2a9a01ec005007b2f5401ec7cb007b281c01eca59007b282401ec39f007b029c01eca15007b013c01ec483007b0d5401ec22d007b27fc01ec03d0157200c055c44901571dc4055c3e90157273c055c93d0157251c055c6510157110c055c59b015723c44cb403d8f9600f6503803d93fe00f6058803d97aa00f60c6803d815600f64fe803d81f600f6369803d877600f612f803d931600f652c803d941200f61cf803d8f9600f6503803d875e00f65ea803d93ee00f6241803d831a00f601e80bd925202f60ab80bd89c602f63d980bd93ea02f60ed80bd8a4a2c22058c0050163002c058ca5901632824058c39f016327dc058c04f0163120c058c35501630634058c115016319a4058c32701632504058c59301630cb4058c81501631a0c058c75301631574058c4130b5102ae35480ab81f602ae36980ab854602ae0a680ab8c1e24a2053c005014f013c053c483014f0d54053c18d014f10b4053c22b014f27fc053c9fd014f1aa4053c2a3014f03ec053c3bb014f055c053c14d014f0284053c5ef014f2504053c4b9014f19a436940a18016028619680a190320f2a04dc005154502660058099875a026607d809983a602660fe809981220266029809982f202662858ae680c3002c030c08f00c3104c030c04f00c3120c030c35500c30634030c3ad00c303ec030c4cd00c329e4030c1d300c300ec030c09100c3014c030c50b00c32824030c39f00c305e4030c061013307f404cc3df08b902460028940811f0014047c483011f104c047c3ad011f0bf4047c309011f0374047c57d141102361cf808d93b2282203bc3bb014101c6362800a80df002c037c8e900df142c337404d800a01362c5800a808b069c02640259426009603780259422009645c8025808a00963d4802593ea009601280718b3e01c63b4807180de01c6038807793fe01de23a8077849227f2038c06f00e30114038ca0b00e3255c038c76700e3284c038c45b00e3167c038c76900e32f1c038c72d00e31cac038ca1500e311fc038c07100ef01dc041c005010717142ad4077801601de27c8077914a24a2038c06f00e30114038c76700e3284c038c59f00e31194038cac100e311240e2406f941601be002806f80e201be1fd806f942601be0378077808a01de35080778be601de3b48077890601de542807788a201de1968077917e01de42a807793a207fa038c00b00e30fec038ca1300e30114038cac100e3282c038c6a100e317cc038c76900e3013c038c48300e308dc038c88900e327d4038c46700e302fc038ca0900e3281c038c0dd00e30e64038c39300e323fc038c24f00e304b4038c9fd00e301c4039c519176101c60a08071833a06d2037c06f00e30014038ca1300e32844038c3fb00e30114038c92900e30ae4038c61300e3281c038c51f00e30b7c038c48300e30374259406f801601be012806f808a01be037807187f601c650580718e0e01c611b8071942601c65bd807188ce01c6504807181ba01c63d480718f1a01c64fa8071940e01c656e80cc80df0014037c04500df1d9c037c95700df01bc038c10100e327d4038c4cb00e3274c038c3d500e31584038c313177101be002806f801601be2cf806f8ed201be11b806f88b601be4ab806f878601be3b3806f900601be012806f808a01be505806f80de01c6560807191d201c65048071942601c60e980718fba01c650a807186ce01c63ac807188fe01c6248807180a601c6282807193fe01c60b6807186a601c62298071864a01c64fa8071832a01c6487819280df167c037c76900df116c037c04500df1194037c7f700df0bbc037ca1300df013c037c92900df156c037c4d100df130c037c60f137901160028045804a01164fd804580de0116508804580e20116509804580e601162cf80458ed2011603b80458106011604680459742011649480458ab601165048045806e01160c4804581ba01160aa804582be01163b38045918a011645f804580ce0116022808f87320e12046c06f011b2844046ca131171020e0e988b880ef01cc03bc02500ef116c03bca1300ef167c03bc76900ef01c403bc06f00ef284403bc9fb00ef11fc03bca1500ef091c03bc7dd00ef053403bc3f903a501ce0058073800a01ce039807788b601de50980778b3e01de3b48077846e01de038807793f601de08a8077820201de081807781e6) (ReplayFast.packedGroup 6 0x72600581c98466072605981c983de072606a81c99426072622481c99582072619681c9889e072620981c99416072640181c98d9e072612981c990a6072657d81c9940e072612f81c98fb6072613381c98c16072636881c98cee07260e4808e84cf002c133c23304cf02cc133c1ef04cf0354133ca1304cf1124133cac104cf1b44133ca0b04cf200c133c6cf04cf0cb4133c44f04cf104c133c25304cf214c133cafb04cf281c133c25f04cf1f6c133c67704cf023c133c24f04cf099c135c3c304d707242d342678016099e11982678166099e0f7826781aa099e50982678892099e56082678da2099e50582679006099e3678267865a099e22782678826099e129826790a6099e57d8267940e099e12f82678fb6099e33b8267811e099e328826792ee099e0e485a684bf08b412fc87f04bf182c12fc2250ca1094e0f7825381aa094e05982539426094e50582538466094e22482539582094e1968253889e094e2098253811e094e18982538d9e094e401825390ae094e45682538c9e094e3ed82538e3a094e1278253843e094e50a825393fa094e296859683df1b3c0f7c0b303df08cc0f7c1ef04a70cb4129c44f04a7284c129ca0b04a702ac129c6d104a7002c129c44904a72b04129c66f04a719c4129c7db04a7094c12fc31304bf215c12fc3410ab5094e11682538d3a094e50982538826094e42982538f82094e48c82538fca094e3f1825393fe094e11582538162094e1af8a48832f27fc0cbc619032f18840cbc19704a7094c12fca490e4507be12f81ef90aa07be3e981ef928e07be49e81ef832a07be50481ef846607be05981ef942607be32181ef900607be06e81ef813607be4fa81ef80ee07be02981ef8da207be50581ef8fbe07be50381ef84c607be13481ef941607be3ef81ef940e07be32881ef878607be04d81ef93ea07be42a81ef90b607be17a81ef855a07be06d81ef81ae07be02981ef925207be58981ef807207be50c81ef83de099e06382679612099e3bf82678202099a134ca0904d30c7c34642679416099e348826793f6099e07f82678c42099e3fb826791aa11ea0f7ca0b03df1a440f7c85503df216c0f7c2f503df0ab40f7c0db03df035c0f7ca5703df2f540f7c68703df03fc0f7c1ef04cf27f4133c92b0fe9097e42d825f8682156a119cb7b1425002e005823396f6284a005c80300170284005c2330017002c12fc93d04bf216c12fc3410ab502ce50080b38b3e147a005c00b0167097c059c0770167198c059c51f016700f4059c9fb0167026c059c9f50167042c059c0d301672824059c8030167284c059caf901670c7c059c32501672cac059ca0701671944059c3c9016702cc5ab425f96f6284a005c6d10017097c005c0770017198c005c66d0017127c005c03d001707bc005c0770017036c005c9fd00171b3c005c35f001727bc005425f9426097e401825f96f6028207fc0ff04bf0bac310425b818a2eea0f7c1c303df07140f7c61903df18840f7c1ef04b7065c129c29504a70ba450c42158c8e08563808ad48033014c00cc0d30033030400cca09003327d400cc0dd0033103400cc40f00332c2400cc019042b0e1410ac3b1042b0e0410ac3b5042b08542ad401993ea00665848019822600661cc801984e200662d7801884a323ec128c2f30a45093e349824f832a2822125c1e50cdd002e368800b8d0e002e16e800a8493074c124c1d1049305bc124ca31049304344fa4247818227d2121c30d139d08fe401823f8d9e08fe24e8237834e109a09ecbcd027b04f411bca13046f120c3b341f9940e07e673081f9942607e650481f99afe07e656e823e827b284c09ec59f027b1a7c09ecbcd027b120c09ec47f027b096c09ec22d027b08dc09ec9fd027b087c09ec9ff027b285409eca11027b200c09ec699027b27ec09ec691027b2a0409ec0cd027b255c09ec951027b254c09ec243027b1f0409ec919027b091c09ec0cb027b214c09ec103027b1f8c09ec08f027b266409ec663027b193c09ec13d03f31c940fcc93b03f307e424e424790b6091e03b82479086091e58980e0848727fc121ca8104871d8c121c0710487215c121c0990487272c121c4e9011d08de5098237979a2d22035c0cd171d00fe01f806a800b00144a0400b800a002e1ad800a846700142c8422787da002a110c3050015086601f8400842b00142574213800a0f52106c03f0569081e44d800a83ff00143c541fd800a168a0fdc0050aa507e600281f98c5e002a0f9c00507d107b61ff800a83d313f400541e5885e002a0f1c00509e9022e045800a839f0014252409d8016027601f809c838f00fc1834105820a002a0ddc03f12c106e601f8c66836f00fc21441b3807e31e20d8c03f0af506be48d800a83572ef40054195800a2e820c9c75b0015062e0028bce8307001441040b98172002a0bdc005128105d65c6800a82db2a1c0054165800a29f20afc00515d50566588800a82af00144e9414f9602002a0a4c0050e1104fe0028ac8827b28840054137800a2502098c56f001504be082800a825b001455241219556002a08fc267001504760028a048237286c0054119800a274a088c5eb0015043e0028940821300fc084410d9112002a081c753001503de362800a81db001436c40e98d86002a073c0050b1d038635f800a81bf))))) (q (q (q (ReplayFast.packedGroup 6 0xb040a5c20d029730940a5cc45029709640a5cc8f0297052c0e3cc03038d0a6614c8076854f1364153c039140d051e153814782fa051a083c10713010b5e23a82d7848e01da16ac32d0fbd0b4e4fd82d38b9211da140c1d105030a040e941ef872607ba140ca3105010b4611982d1843e0962167c25b14150b361d68474841b27ec106cc0104190b0660582c1981a0b0660082c1850a06e215fc48314210af61d68a10856f1f2c03841e18d52078615a81e1845a07860f082b7856e0af610f82bd8c160af650982bd81aa0af61dd84cc83c318dc0f042b78d520ade15a82b7845a0ade14482b78aa20ade17182b793ee0ade3b982b78a6e078a144c6a90525078611681e18e4e078639281e19332290a008c3cf00230e24008c1b900231e24008c4b700231374008c42300233514008cc5100231474008c289002335cc008cd7f002335dc008c1e1002314d4008c01109d50ad6119825885672844159c3ad08110ac60538c86855f0abc158c387056323cc158c8f505590abe47d82af91fa0ab62a082ad82ea0ab6074808e853f05942ed429d899a0a76055871e810f00dc043c087053b26b45c14299866e023a14ac5c7052b1ac4149c0a70da50a4602482918076006a021c043074d0a3e5408670850f23bc143c927050f2dac6a342838206023a140c247011d09fe2a8827f8b7e09fe47c828e84a7231c129c8c904a7327c129cc9104a70a14129410989e627da008c011021109f63ba8ab681c3150c070c53301c109ee650827b83ce327a13bc233140109ce1c082739612293a138c4750e45002e354800b80161b4a135c9f504d7015400e42679bc6099e6f082678666099e4228a1483fb03540fec32d03f9097e584880884a706e45144233804a27da0f7c40d089907261388444835f00944fb416d80fe006a0b2c4131425053e186814f8616053e4ae814f94d214f2091c9ff0247040c091c08b03c5029e4fb800b814e002e0058956816702ac21b40a78166029e00580a79422029e50980a7927a029e49d80a79006029e053812393fa048e287812383de048e0d7814e814f002c053ca11014f029c091ca13024724f4091c93b024702cc091c6cf0247200c091c12302cb05b40b2ca1502cb11fc0b2c80302cb002c0b2ca1102cb24ec0b2c93d02cb029c0b2c12302cb27fc0b2c0b302cb08b40b2c02502cb1b3c0b2c1af02cb09640b2c69f02cb07240b2c95902cb0594119c12511ed07264ff81c98b4a072638e81c982060726190855a82db25440b6c95302d9048e37481238166048e1e18123845a048e0cd812383ea048e1278123942a048e2ad8123819a1282053c0b3014f200c053c00b014f2844053c123014f27fc053c1c9014f07bc053c9fd014f0f0c053c0a70467066c119c1f5046724f4119c24f04672854119c55b0467033425041ef92aa07be1278a148393002c4ab41af942606be40181ae8247002c091ca11024724f4091c93b02471b3c091c6d10247048c4ab41af8c8606be26681af941206be0698076824702cc091ca110247200c091c1af0247048c0e4c24f039328540e4c9510393254c0e4c5a50393040c39341238166048e50981239006048e20981238e32048e38b81238246072606a81c981da072610981c9938e072628781c9865a072650481c993ea072650581c9940e07264fe81c9889607261cc81c98726072643b81c98d32072656d81c993f607260808bac835f28440d7ca13035f02cc0d7c803035f06bc0e4c1c903df306409141af8c1606be56281af92b2040a091c80302471334091c9f3027d029e05980a78016029e50880a79426029e49e80a79276029e36780a78da2029e40180a78246029e0d780a79146029e4ff80a78392029e05381ef942a07be06a81ef88fe13320d7ca11035f02cc0d7c1af03df27fc0f7c22303df08940f7c7fb03df275450a41af942606be50881af816606be05381af81aa06be07681af811e06be30581af8e4e06be19681af941206be32781af841206be43b844a814f029c0d7c099035f040c0d7c641035f254c50a41238166048e00581239422048e49e81239276048e36781238da2048e4018123824606be4ff81af835e07be11581ef942a07be0e481ef8c1607be08189f0839327fc0e4c1c903df02640f7c71303df273c0f7ca1303df104c0f7c32d03df02ac0f7c44b03df2b040f7c08d0ce107264ff81c9811e072639281c98cb6072632781c98a5216920d7c9ff035f27f40d7c827035f1fac0d7c547035f06bc0e4c32f027d048e05981238016048e5088123927a048e36781238446048e10f8123942a048e4fe8123904e048e29881238a76048e3f581238a8e048e19f812382be048e06b812381b600864998a0a803327f400cc175104d002e119800b8016006605980198d9e00663688019900600660ca8019941200660f7801981aa00660478019865a00660298019818200662278019942600664fa801988260066224801995820066505801984a600663e9801990a6006657d8019940e0066131801984d2006612f80198fb6006633b80198032008632880218fee008649d80218e2200864488021945600865918021984e008603c80218042048a00cc267003327fc00cc1ef0033284c00cc08f003308cc00cc80300330f0c00cc1c900330ef400cc3bf00330f0400cc01913f9) (q (ReplayFast.packedGroup 6 0x4ae09b812b81aa04ae06b812b81b604ae336812b816204aa09cc173027305c409cc69f027327dc09cc45b0273282c09cc18d0273093409cc9fb02731e3409cc7a90273281c09cc9f502730b0409cc18b0273284c09cc989027304e40dac8b9036b28540dac0a1036b27540dac17b032f19b43fb418b82e6062e0b7818b93ee062e22d818b831a062e4fd818b8f1a062e503818b8ab6062e505818b82e2062e160818b8636062e15d818b9252062e268818b832a062e504818b8d3e062e401818b814e062e0c58197847e065e0e981978142065e06e81978dde065e06b81978cd2065e1078197838a065e0cb80d4830702840c1c0ed142505362e382928273063409cc173027305c409cc69f027311fc09cc9fb0273282c09cc78d0273281c09cc9290273156c09cc8b902730b0409cc4d10273028409cc2bb0273024409cc1c50273035c09cc669027319b4095c0ff0fed049e0628bba81db200c076c3ad129500e609c8039940e00e600d8039846600e6115803988fe00e608a80398e6200e60e5803983a600e64ff8039833e00e60ce8039829a00e60938039807203b650480ed81a603b60c180ed80c6184201cc22b0073006c01cc47f007308cc01cc1390073281c01cc1150073072c01cc731007327fc01cc1d30073067c01cc19d0073053401cc127007300e4076c07701db023c076c06301db0e04076c3df01d900e61158039803600e623f8039846600e62d88039827200e65038039822a00e60e580398e6200e64ff803983a600e60cf8039833a00e60a68039824e00e60da8039893a00e634f8039818200e632a80398cce00e64fa803981c600e601c812b8702018a071c0ab01c7133438e4039940e00e6131803981c600e642a80398fa600e642d8039952600e64948039807204ae4e4812b82560a463fb829193c211ca13fca0b04ff158c13fc20710a906d623f81b580c606d61c081b587be06d60be81b593ea06d613781b5941206d613181b58ab606d650581b5941206d634f81b5824a06d613f81b580a606d645681b58f2a06d61cc81b484ff01dc0afc0cb02bd09be069818284272b74109c385042710341f9417d870205f61ef817d81820522093c5b1024f1a7c093c1c7024f0ed4093c07d024f27d4093c9f7024f0b4c093c213024f1704093c5d7024f107c093c4b5024f02c4093c0bd024f282c093c125024f25bc093c5a5024f0f84093c8ad024f1fdc093c2e7024f1d5c093c7c9024f1034093414d8036053608a814d83a605360cf814d83960536398814d93fe0536119814d88fe0536115814d87a20536031814d87020536505814d824a05362d8814d8d3e05360e3814d876a053603e814d93ea05364fb814d85a60536109814d8bae053620f814d896a0536058814d817a05364b7814d8b4a0536456814d8fee05363e882e6827308cc09cca0b027311fc09cc5b102731a7c09cc2d5027304e40a6c125045d04e64018139875a1d9a076c0cb020502ce196817a8083282c020c29b00831e5c655401b8082006e2e3801b93f6006e00d80b386ee02ce50380b3827202ce11c80b3853209fa00dc5c70037045400dc9fb003711fc00dc233003708ac00dc355003704e400dc239003724a400dc55b0037062400dc291003727fc00dc14d0037101400dc0b300370a6400d40b3941602ce06980b381da02ce47480b3816202ce45680b38ce602ce3dd80b38f92292200dc1150037171c00dc9fb003708ac00dc5d30037010400dc9f5003708e400dc55b0037282c00dca07003702cc00dc14d003724a400dc4050037054400dc291003727fc00dc3c10037071c00dca090037098c00dc17d003701dc00dc08f0037006c137c0cb04df0264137c38304df0e34137c3df04df215c137c7d304df0eec137c26f05b3018c1c0417d941605f6029817d8cce05f6456817d941205f63e9817d8f2a05f60be82d987321eca059c9f501670cb4059c07701670354059c85501672eec059c0b305b3149416cca0905b30ed416cc263051504e60208139878204e62e3813993f604e623f813982720b6619682d990aa0b665ea82b2827304e416cc5c705b308e44fd4139808204e62e3813993f604e623f813982720b6616c82db95822a1213fc5c704ff010413fca0b04ff11fc13fc22b04ff174c13fc9f504ff175413fc5ab04ff002413fc40d04ff09fc16dc3230ec90b6623f82d984560b6643882b48273171c09cc1150273010409cc9fb0273282c09cc3c1027311fc09cc22b0273175409cc14d0273102409cc15102731a7c09cc3a902731ecc09cc0090273103409cc27f027304e43f9429180820a461e0829188fe0a4611582918baa0a462df829185a20a4620882918d3e0a4650582918eae0a4609c87f285170c7c145c0b90c0504e6333813989fe04e619680768083010409cc3bb049d01064ff8041942201062ad80418ece01064ab80418d96010649e80418106010619080418caa010632f80418cce0106081804191ee01063fb804185161c7200dc093003727dc00dc1c7003705ec00dc0cb00372e3c00dc01b008300dc020c1390ab1006e3a3801b8522006e00d8041808207d2160c85b0583215c160c32d10f90a66509821c841b0bfc106c30b041b0c3c0e741c78532071e17f81c78192071e06a81c78166156a0a5c8bd029706cc0a5cbf10297) (ReplayFast.packedGroup 6 0x9f404fc301013f244404fc101013f014c04fc1ab013f09a458440138ab6004e0d780139402004e0488013814e004e50580139286004e34f801393f6004e4c4801380ca004e190801393fe004e009809f8b8e027e0a6809f852a027e310809f8d66027e1b2809f83c6027e3cb809f8e162b52048c48314250236505808d8eca023641581c08103282c040c69901031fdc040c2f7012d01c61d68071884e20ba036ca0b00db22b4036c7f700db1764036c2f700db240c036c1c701c1010e1e080438f66010e02189aa80d31a7c034c8e311590196451825c80af030402bc8e317c900960608024808f1a64223402b846600ae500802b890600ae1d680dc804b0dec012c5c1002f169400bc7970ce5003e0078a0a8027282c007c00f00270094009ca0100270194009c2b50027004c00bc149002f046400bc195002f282400bc2fd002f08b400bc183002f284c00bc14f002f0e7c023401393ee004e03680138f96004e01280139402004e4fa80138216004e007801380ca004e4a18013856a004e0ca80139412004e02a801380ae004e1ef801380d2004e0ac801380e2004e3cd80138f3a004e26c801389aa004e13e8013802e004e00e801393f6004e0aa80139612004e009802b94c200ae0158081872e27f2015ca0900570164015c17900570204015c05d00570b0c015c02b055501c618b8071863a01c60c1886080af27d402bc02500af280402bc10b00af065402bca0900af015402bc06d00af003c02bc06500af0ad402bc22d00af284c02bc39f00af05e402bc63900af081402bc1e900ad01b6012806d940201b6007806d80ca01b615a806d93ea01b6085806d940e01b64fb806d832a01b6504806d80aa01b6034806d942601b61cf806d82f201b6102806d8c7201b6131806d845a01b602b806d861201b61da806d819601b60f1806d93a201b642a806d826e01b6058806d817a01b63e9806d8fa201b6103806d8cd201b6331806d8cda01b6163806d8e2201b60c2806d803a01b6145806d80da01c64e48071930e01c607f87f680af040c02bc057027d01a65098069861601a617e8069861a01a6504806980aa01a60858069845a01a61cf8069858201a641c8069863201a650a806981da01a611580698c8201a624e89a680cb0094032ca0100cb0194034c0a700d3284c034c483129101965098065804a0196500806580a201965048065873e0196038806593ea019602a806580ca01a623f8069942a01a64cd806980d2023604680918cc602463368091845e02463fb8091940e02464e582c0811b0234048c099011d02361c1808d81960242034c47f00d32854034c30d00d30bf4034c06918a501c60328071804a01c65008071829201c60288071941201c6509806985fa01a6186806982ca01a623f8069873e01a650a806992a601a64e7806981da0f9a032c06500d3042c034c0fb00d327d4034c7a913f50196012806594020196509806580ca01a64e38a0680cb0094032ca0100cb284c032c48300cb11fc032c08d00cb27d4032c06500d3003c034c06900e31a64038c44700e3045c038ca0900e30154038c17900e318e4038c50f00e31d9c038c9fd00e3200c038c23f04e101a60128069940201a65098069890601a623f8069811a01a64fa806980ca01a6007806993f601a601a806980e201a6331806980a201a65048069873e01a602a806980d2027e0bc809f81660f62038c9f500e327ec038c03500e3111c038c11700e32824038c05500e301a4038c17900e3056c038c63900e30f64038c72300e3110424e4065804a019650080659426019623f8065942a01963a2806593fa01962418065811a01964fa8065801e01960328071900601c621f8071888201c61db807195a201c6503807180e2027e223809f9412027e2e7809f8dbe027e4eb80ec80d327d4034c26300d301a413540718d3201c60288071975a01c6504807180aa01c61ec817880cb1d14032c9fd00cb284c032c00f00cb1274032c47500cb0654032ca0900cb0e7c032c05500cb05e4032c63900cb1c74032c09900cb01c4032c2b700cb1f4c032ca0700cb26e4032c2c100cb0cb4032c065013f277c04fc17b013f198c3fb408d942a0236509808d818202360a4808d80a2023606f808d861a023617e808d8a7a023615b808d81060236038808d811a027e4e7809f8e96027e503809f9202027e4d7809f8fa6027e48c809f8fa2027e489809f865a027e04f812b937204ae33d812b842204ae0c38a4881072854041c3830107165c23c4025804a27da007c277001f003c041c1730107020c095ca1302570244095c32d02571d9c095c4831509020e34f8083831a020e22380839412020e505808382e6020e060808381ae020e06d80838cd2020e336808393ea020e3bc8083831e020e3fb8083940e020e3e980838f82020e131808383fa020e05880fe801f04ac007c00f010704e4041c16f010705cc041c8030107020c0b8c0a102e3095c0b8c22d02e3017c0b8c65d0121020e50980838d3e020e505808388fe020e50a80838906020e0b9808382e2020e4e38083940e020e4ab808392a6020e0a4808393ea020e16080838106062e4ea8196829303040a4412b814e04ae509812b831604ae1dd812a8317284c0c5c4830ecd04ae0c6812b93f604ae34f812b8b8e04ae050812b838a))) (q (ReplayFast.packedGroup 6 0x2154039c49b00e72e3c039c87300e7042c039c07100e70154039c7d300e7281c039c3b500e7173c039ca0b00e7098c039c31f00e70b1c039c26b00e70e04039c6ad00e70604039c07f00e709d4292404390d62152018ca15006300c400dc32d0037032400dc0cb0037031400dca090037010c00dca13003706bc00dca01003711f400dc3ad0037117c00dc0a70037133400dc9ff003727dc00dcb8f0037156c00dc9fd0037128400dc4990037006c039c3f50da5010e5098043835e010e500804388fa010e1d68043950a010e57c804388be010e015804383de010e03180439582010e1cc804393fe010e03980438706010e04880438706010e1ef80439416010e5098043875a010e0d780439402010e4fb804380f2010e1c08043808602564fa809580e202565848095819e02560d38095833e02560e5809593f602564d3809593fa025608a80958102025634c80958e8202563a1824a80871ea4021c9fb00872e3c021c9fd008708ac021409187be02465608091940e024657d809190ae024604b8091862e02464fd809184ca024606789f480f3282c03cca1300f30eb403cc47d00f30c0c03cc2a100f327d403ccb8f00f31ea403cc9fd00f327ec03cc22b00f30f0403cc7db00f101ce5058073942601ce1d68073835e01ce500807388fa01ce04c8073850201ce0d38073977e01ce11680738fb601ce1178073940e01ce5c78073868627f2028c5c70da500c650a803181da00c650380319416004e0098031942600c60188051875a014623e8051821e01460598051882201464ff805180a201ce5048073881a01ce207807382ca01ce0d78073940201ce12080738d3201ce0e280738f5201ce4fa8073812a01ce0398091815e024607f8091950602463a080918e8602460738090815f284c057c3ad015f02bc088c38502230674088c0f9022301c4088c51902230d8414940af942602be1d680af815e04460a081119612044603881118a320446022829280e7284c039c3ad00e711f4039c9fd00e70f04039c34300e5043e018810f8d32043e509810f835e043e500810f875a043e23e810f84b2043e216810f8b62043e116810f80a2043e504810f8056043e0b2810f838a03fe4ff80ff93fa03fe34c80ff8f5203fe4fa80ff90aa03fe3e880ff81fe043e518810f9646043e022810f8222182a07fc9ff01ff27f407fc36101ff1c8c07fc35f12f103b63ef8a0a806300c4076c851140d00c64fd803181da00c601880ff8d3e03fe2c280ff82ae27d2076ca1301db0eb4076c47d01db2b04076c45101db2a14076c40f01db1034076ca0b01db1f7c076c8e901db281c076ca0901db0ddc076c3af01db0c94076c0e101db102c076c3c301db0ef4076c3bf01db0f4c076c38501db0e04076c1a901db20bc076c0a71311038618080e1870203860ab80e193ea038603b80e18202038603a81aa813f2eec5044031845e00c65038031941600c64fd8031984e00c65098031813600c64fa8031825e00c6087803180a200c601a803180a600c6504803182a200c60158031839200c61318031881a00c60188854802706bc009ca010027004c04fc4831425004e0d780139402004e0768013845a004e07080139416004e04f8013802603fe07f811793ea045e08081179426045e1d6811780e2045e09e8117893a045e22381179412045e08b811d80560476503811d82ca0476100811d86ee047601a811d93fe04760a8811d841a04760ec811d8c160476391811d93fa0476058811d8c5204765c7811d86be0476065811d93a207ea08bca0b022f06bc08bca01022f1f7c08bca13022f0cb408bc3ad022f049408bc13d045d03fe0d780ff940203fe04f80ff807a03fe06080ff81da03fe11680ff941603fe00980ff81fe045e19681178196045e5428117889e045e50981179582045e0b281178866045e09e8117915a045e3fb811790a6045e112811793fe045e08281178cde045e08e811780ae045e4b781178326045e24e81178072045e0a7884c81ff030409b40ed81da284a070c0e101ff284c076c1af01db2804076c48304b9038604f80e19416038602380e19412038600980e181da038607089fe81db06bc076ca0101db284c076c02b01db120c076c20101db0954076c145105d03860d780e19402038611680e1813e038650580e1808e038650480e18026038607080ed942603b624180ed805603b610480ed875a03b64a180ed828a03b624e80ed8c1603b639180ed816203b605e80ed8c520242070ca0b01c3011c070ca0901c3059406fc02b1425027e04f8a0a80cb1c8c032c67900cb069c032c0c100c9027e4fd809f835e027e500809f9426027e241809f875a027e059809f84ae027e009809f813e037e03880df8f5227d204fc1a7013d02ce06e80b3808e282204fca01013f08b404fc9fb013f059404fc201013f27fc04fc60b013f1c8c04fc0b1013f02f404fc62901231a64048c9f7012324a4048c8a501231e3c048c2fb13a1019603889f4802727dc009c55b002706bc009ca0100270244009c0a70027282c009ca130027095c009c25b00272824009c01300cb00ac032c16500cb16a4032c22d00cb250c032c3ad00cb2624032c21d00cb0f0c032c065013f281c04fc9ff013f048c04fc377013f052404fc0cb013f1fb404fc40b013f27d404fc17b013f) (q (ReplayFast.packedGroup 6 0x6e41d801b93f6006e062801b9412006e542801b8732006e1c9801b899a006e00d802b819600ae08a802b93fe00ae032802b845a00ae323802b8e8a00ae3ed802b90e200ae4fe802b845e00ae3fb802b8f6600ae503802b935e082a009ca1300270314009ca09002706bc009ca010027120c009c32d00272a14009c39900270e4c009c0cb0027068c03640079426001e0048007835e001e50080078906001e00980078056001e01e800780e2001e4fa8007810e001e1968007818a001e54280079412001e1c98007800e010e3d489fa800f284c003c071000f27d4003c069000f0eb4003c1d3000f001c021c0f30085021e50980878012021e01e808780e2021e4fa8087818201da034c0cb00d324e41b4403d805600f6009803d806200f60cd803d93fa00f64aa803d807a01a649c8988807b00ac01ec013007b282c01ec009007b00f4034c09f00d300ac034ca1300d301a4043c41701bd01a60048069802601a60158069800e01a60d1806c807b068c01ec007007b284c01ec1af007b280401ec483007b0cb401ec0c5007b2a1401eca09007b0e4c036402b807a00ae505802b802600ae471802b942600ae004802b875a00ae018802b835e00ae500802b890600ae4ff802b832a00ae504802b805601a61968069819601a600d8069899a01a62b18069889e01a61c98069810e01a61408069811e01a60d3806980d20236071808d940e023632781f6810f085408d4069941201a601e806993fe01a6505806991c601a60038069942601a61d68069806201a60d78069940201a62418069834e01a60328069845a01a632380698e8a01a63ed806980d2021e516808793fa021e02b80878fa6021e1a1808793ea021e131826880cb27fc032c11b0c1500ae505802b90b600ae015806480f327d403cc38100f32c240df406d806201b6066806d808601b60cd806d971e27f2021c03100870334021ca13008706bc021ca01008701c4021c9f500871ea4021cb8f008727ec021c39113f900ae018802b941600ae3ef802b940e00ae509802b875a00ae0d7802b940200ae241802b94ee00ae4e5802b8fee00ae34f802b8d3200ae096862a8027282c009ca1300270eb4009c031002706bc009ca010027120c009c01300570594015c4cd005729dc015ca9f00571f1c015ca0901bd004e50580139426004e0048013875a004e01e80138062004e0d780139402004e24180138086004e06a80138fbe004e2ff8013940e004e5dd801390b6004e42a80139412004e421801380ca004e036801393fa004e4aa8013966e004e03c801393ee004e43480138ab6004e03580138b86004e01580138026021e1088087876a021e20c8087810e02363fc808d82fe0236481808d922602360ba8674810f1504043c7d1010f1d3c043c6e1010f05d4043ca19010f1884043c1cd010f0ddc043c4a9010f149413940798fb601e648c87fa80cb00c4032c85500cb1f44032c85b00cb210c032c00900cb2c4c032c03d00cb27fc032c03100cb17fc032ca1300cb07ec032ca4900cb1d24032c69100c901b6509806d801201b61d682d68087284c021c0c500872824021c031008706bc021ca010087120c021c32d00872a14021c3930087282c021c03d00870eb4021c1250087032c021c0c9008727dc021c9290087156c021cb8f008727f4021c06d00871a7c021c6990087021c4fd4009814e00260188009819a00264c48009926e002659b800992a600264fe80098012010e3698043808601e64ea807990b601e60658079870601e611a855a8087029c021ca0b008700c4021c93700872cdc021c9fd00870024021c6d30087010c03cc98900f3254c03cc0cd00f3065403cca0900f3284c03cc82b00f31d9403cca0700f31f4c03cc7c100f31f4403cc30300f324a403cc55b00f3062403cc23500f30e0c03cc0cb00f32d0403cc0d500f301dc03cc27d00f3070c03cc28d00f3014c03cca1900f31a4403cc02b00f31fdc03cc26900f31e5c03cc0e1017500265058009806200262e380098ba600262df80098baa00262a8800993f600264fa80098f2e00263648009801201e611c80798b5601e634f87f68087029c021c03100872624021c3c30087282c021ca1300870eb4021c1af00872804021c4830087102c021c07900871b4c021c5bf008717540214079806201e60538079931201e64a98079926e01e6066807980f20236065808d8706023611a855a80f3282c03cc03100f3216c03cc85500f3275403ccbd500f327ec03cc69900f302ec03cc7970fed010e364808c807b284c01ec1af007b280401ec483007b00f4021c3ad014100f60d7803d940200f601e804393f6010e3d4804280e72824039c4d300e70c7c5a840558be201562f48a18808727d4021c04300ab27f402aca1300ab0154039c2cd00e7003c4ff4055814e01564fa805580e601565048055942601560d7805594020156021805593fa0156007805593fe01560cd805590aa015602a8079873e01e64fe8079843e01e650580798fbe01e64c48079940e01e61e1807990fa01e60fa8079863e01e6192898c80e721ac42a40438062010e021807392aa01ce05389888087284c021c031008706bc021ca01008700f4021c9fb0087120c021c3ad0087010c039ca0900e70e7c039c9f700e71ea4039c0cd00e72734039c9f500e7) (ReplayFast.packedGroup 6 0x4b40c5c11d03172fc40c5c23103f10576032815d90060576097815d941605763e3815d94121a4a059c18501671ea4059c9f50167200c059c0a7016711d4059c9fd01670574059c00701672554059ca1501671044059ca0b016505760328b48825f0194097c855025f0314097ca09025f0614097c007025f200c097c693025f285408bcab10ec9011e0978047822e011e50380478316011e50a804782ba011e05380479006011e5058047808e063e504818f95ba063e295818f86a2063e49c818f831e064e23a819380d627f20c7c699031f04344fa418b8466062e216818b8316063e34f818f888e282208bc803022f306c08bcc1d022f18cc08bc117031f063c50a412f900604be60e812f983604be31e812f8c5a04be319812f82c204be582812f941604be09781938f96064e4158193831e064e50a81938082064e48081938d92064e34f81938c9a064e34e81938c9e064e1ab819390ae064e42181939266064e0cc8193930e064e306819393ea064e26084a6831f08cc0c7c065031f10b40c7c69f031f08bc0c7cac10eb104be505812f825e063e0c5818f824e28220c5c0650317200c349412f960a04be60e812f983604be0b0812f940e04be4c3812f941604be053812f900604be50a812f93ee04be12d812f819a04be504812f95ba04be295812f86b204be1ab812f927204be097818b8d3e062e327818b971e062e4fe818b88ea062e3d9818b86fe27d2097ca07025f282c097c25b025f2824097cadd025f14ac097ca15025f0334097c939025f0d44097c803025f029c097cb8f025f27f4097c12f0e6106265038189806a0626067818984c62722070c169080d02a605480e1857a038619680e1830e03860b480e182e2038607081898f5227d2070cb0901c30754070c0e10709061e32881879416061e3ef8a06800f001c4ab4185800e1d9a0c1c007128905fe1e28a1082f30f1c5084173879228420b8c3bd142105a61df8a1082bf0c0c508415b86da28420acc373142105561e08a1082a30dc4508414f86ee28420a6c2bf00c9022e192808a828b0c9414541418d3e092202bc0571575011e0238a0a81b326844fb40bf81b202fa09fc067027f143446b413d80ce04f647288d68273019c09cc8d111ad04b626f81b2825722f40d9401380ce004a091c067159d04760338c4a8237001c3b340a5814a27da08bca0b022f1f2c49a41138f962152076ca0b01db27dc076c1ed01db156c076c0ed0227042c089c547022727fc089c1cf02270a24089c0cb02271754089c5bf022700ac089c2af0a4504464fa8111847e1c8a038c071070d043e4fd810f93ea043e1c9810f8732043e610869a813b019c04ec015013b331c04ec8d1013b235c04ec287013b27fc04ec631013b0274087c80f021f0fdc28d410b93ee042e29b855a81ff019c59440f181321c92076c24f00c9039e50a80e781ee039e48c808281c7001c071c76701c724e44da40e18226320a06fc0f901bf06745ee40bb8ca202ee03680f0815f090c09f409f9c9a027e0038e4e812f091c004409584ce31a2048c36f13f502361da8b8e81170cb4045c28b01172154045c7d31391021e00386f2804b015c012407d980601f64fd807d87ba01f6142807d993e01f6461807d991e01f6622807d984a01f625581ba80e31d1462a406980ca01a6508806993fa01a61e08069845601a62418069912a0aca02ecb2b00bb0174034c0a712910176034805d940e017602e8071941601c60328071942601c60038071890601c63288071878601c64fe807193ee01c62ad8071925201c616e80718a8201c62a3807180e201f606b807782be05ea038c4d100e32854038c9fd00e324cc038c6ef00e32854038c19100e31fd4038c83f0a2d0176032805d800e0176503805d94260176241805d8ca201764fb805d8aaa0176494805d83420176038805d819601760bd805d80ca0176029805d876a01764fa805d879201761e3805d89060176053805d895a01763f6805d90aa01763d1805d84da01763e9805d94120176163805d80ba01de145807781f201de1c2807783021142038c06500e3156c038c06900e3284c038c48300e32854038c0a700e301c403bca8500ef0cb44e74071846a0142036c06500db2844036c48100db0f043284069942601a6503806980d201b6053876680d301a4036c9ff084901a60328069800e01a623f80698ca201a61e0806993fa01a62e3828880cf08cc67f406584662802027c9fb009f013c032c4b500cb0194033c00f13fd01964fd8065831a01960038065844601961688065942a01964fe846a80870404021c14913e900f61eb803d847a08ea018cb331425006e186808a802714240de4009851e19e2003ca13000f0024003c3ad000f001c009c1150027074c009c1cb0027004c00dc01b0057199c03b401b8062006e505801b84b6006e504801b90aa006e3ef801b822a006e41d801b803600ae09689f48037281c00dc9fb00370ddc00dca1300372b7400dc7d3003700ec00dc3ad003706bc00dca010037120c00dc263003701f400dc0350037149400dc2a50037054400dc3810037019c00dc1690037076c1c240139426004e0048013875a004e0038013822a004e0e98013893a004e009801b8062006e505801b9426006e0d7801b9402006e241801b875a006e196801b824a)))) (q (q (ReplayFast.packedGroup 6 0x1a640c1c37903070e640c1c1970307060c0ccc5cb033320ec0ccca1503331fdc0ccc081033328e40ccc1990343066c0d0c1a10347005c0d1c95b000d06862e381a1822a06860b181a18caa06860ba81a18342068e1be81a39026068e07581a38822068e50f81a3893a0a5a0d0c5cb034315340d0c58d0343256c0d0c6f703432a0c37a419b91fa066e47a838683331a640ccc0b10333001c0ccc95b0333005c0ccc387033323d40f2418382fe060e04981839582060e50581838d32060e33b81838c52060e337818381b6060e0408183855a156a075c10901d70a04075c1a701d7080c3054071941601c60bf8071958201c634c8071821a01c64fa807180e203ae59180eb8dda156a038c0c500e32824038ca0b00e305fc038c09300e32b04038c69900e301c4075c67701d7065c075c00b01d7071c075c16301d7074c075c19d01d70cc4075c3e101d70184075c5a501d7281c075c0eb03072e3c0c1c55b030724e40c1c6f1030501c60bf8071812601c65608071818a01c65048071941601c634c8071821a01c64fa807186f201c60b18071832e01c608a80718b8e01c62e5807186c201c60e9807188ea01c60ce8071866201c61f0807180e2066650a81998332066e373855a83332d1406e40c581a60316062800482ff0e7c0bfca0902ff049c50540eb82f21942059c953000d024e04980b3873e02ce50480b3824e282a049c0b301272854049c9ff0127282c049c00301272b04049c6990127024c075c9fd01d703ac0bfc5c702ff20dc0bfc72102ff248c0bfc7c102ff1a1c0bfc0d702ff145c0bfc8a502ff05d40bfc84302ff292c0bfc0ab10b503ae50580eb8d3203ae05980eb942a03ae56080eb81d605fe2dd817f8b9605fe36487f681d727fc075c19301d72824075ca5b01d7282c075c69901d70684075c14d01d7000c075c19701d70774075c61901d7281c075c4cb01d71944075c9f501d70194075c33101d704d4075c17f01d7057c075c2730c91024e4ff80938342024e0a68093832e024e560809381d6024e0cd80938282024e4ff80938336024e0d08093829a024e0758093812606660c98199941206661cc81998726066650581998d3206660cb8199958206662e381998332068e56a81a3821a068e0b981a382f2068e4fa81a3870a068e16581a381be068e5b68b08834327fc0d0ca0b034302cc0d0ca150343067c0d0c0030343065c0d0c69903430b4c0d0c9f5034311d40d0c01313f9067e0538184816727fc059c1970167064c059ca090165066632881998572281a0cbc803032f021c15e41939416064e06281938f8e2152032c1a300cb03e40e9404f809e0192033c7db00c900460338010829708cc0a5418f83c2019201cc03900c90636119842c83170b44032416b938e019204fc09f03f100fe033803e82c709840324161844201920aec23306a9018e0318064827f019c5ec413380ce06c2097c09f045104b63ac8064821710840324109845a0192077c09f122903ae119841c81931f6c03240b38d26019204dc50f00c9024e10f8064809b08ac032404784660962017c47f00c900b61198942802b0634032400d8466095a004c95d000d000e5058003801a000e0018009824e002650480098832002642a8009882e00260048015805a00563e98015940e00560a78015829a0056026801581360056029801593ea005601a801598c200561318015855200560af8015854a00561c0801590ea0056610801582c6005632880158866005621a8206801b0024006c14d001b003400ac195002b282406e400d80120af2001c00900070534001c32d0007000c006c2bd0bb5000e0048003857a000e119800380ca000e2088003942a000e20c8003882e000e0b28003818a000e50480038192000e06580038012000e0168003940e000e0a78003829a000e05080038ac6000e24380038ca2000e06380039582000e1cc8003800600361e1800d81ee00362cb800d8fa200362d3800d90fe00360c8800d84b200363ed800d91f20036478800d802a00365c7800d8aa200364fe800d8242003656d800d89da00360d6800d93ea00360b0800d801a03ba00ac233002b002400ac14d002b096400ac003002b0e0c00ac093002b104400aca15002b106400ac165002b033c00ac015005f0694017c9f5005f2594017c751005f0744017c41f005f26bc017c16b005f00bc023cad5008f18f410d402d80ca00b6004802d829a00b63ef802d865a00b6065802d818a00b6064802d941200b601680478822011e20b8047942a011e15b8047808e02ce2b180b3873202ce05980eb8d3e03ae16880eb821627f2059c04101670ecc059c4ed01672e3c4fe404780120af2016c009005b0534016c2bd0bb50056032801593fa005625f8015833600564248015826600b2004c0870013029c004c04700130ac4004c803001304bc004c0b30013282c004c7cb00131f1c004cc0300132d84004c15d00132854004c0cd0013004c004cca1001327f4004c28500132fb4004c731001311d4004c115001303cc004c00913e9004e4aa80068013027c004c0670013139c004c0eb0013325c004c015001330d4004cc29001313c4004cc9300132334004c13f0013231c004c01300130a1c004c0c10013282c004c1570013023c004c0090213032c084c71502130424096ccc9025b) (q (ReplayFast.packedGroup 6 0x9401ccbd10073074c01cca07007327d401cc0530073098c01cc0350073007401cc07f00730cc401cc9870073024401cc189007327f401cc91100730c4c0354013800a004e4fd80138006004e6638013802e004e0278013810e004e1588013986a004e601801393fe004e09880138256004e43280138c62004e614801389e2004e64980139416004e12d80139412004e1cc80138726004e2cc801397e2004e6058013984a004e6228013991e004e4648013823a004e011801390ce004e64b8013827a004e46680138246004e1438013814e004e0cb801394b6004e56580139582004e50a8013802600e64fe8039994200e61c78039901e00e609f8039813e00e615b8039845e00e604c803981d6019a00bc005002f300c00bc9fb002f000c00bc9ff002f04c400bc12b002f219400bccc7002f065c00bcac1002f0b3c00bca09002f0e7c00bc393002f0e6400bcc35002f166400bc631002f008c00bcbf1002f30a400bc867002f302c00bc4f1002f309400bcc99002f311400bc13d002f325400bc8cd002f048c00bc287002f005c01cc2b10073029c01ccc8f0073232401cc11d0073026c00cc003003327fc00cc02f0033285400cc9fd0033328400cc38f0033203c00cc13f0033027c00ccaf30033058400cc1290033215c00cc30d0033026400cc9df0033272c00cc0430033283c0e94017829a0612002c6a3000b2b04002c197000b024c002c17f000b005c002c9fd000b001400cc0190073014401cc0d3007300e402dc05300b7042402dc2b500b7043402dc9f500b722b402dc7d300b7282402dcac100b724c402dc48500b7281c02dc17900b705cc02dc0dd00b7098c02dc33100b709a402dcb0901bd01460cc8aac8073005c01cc9fd0073065c01ccac1007305fc01cc0930073001401cc1090073006401cc2b50073067c01cc1410073067401cc8ad00731f4c01cc7f700730bbc01cc0810073282c01cc00d007300a401cc10d007327d401cc25b007324c401cca090073281c01cc0070073061401cca5b00730e4c01cc3990073098c01cc3c300730d7401cc9d70073125401ccbd10073285401cc40f0073014c01cc0d7007300e4028c3a300a30b24028c92900a31c44028c9c300a30224028c8a500a3051c028c05b00a302dc028c84700a30cec028c33d017d00660178019829a006650a80198fee00664eb8006800b05fc002c093000b2b04002c10d000b27d4002c379000b005c002c9fd000b065c002c005003300bc00cc14d0033282c00cca1500331fdc00cc0b30033067c00cc6c90033001c00cc4750033061400cc9c5003324e400cc23f0033040c30540059582001600b800593fa00160cb8005800a00662668019803201460558051941e01461408051915a01460cf805195f6014642980518176281a00cc32d003305fc00cc09300332b0400cc10d003327d400cc017003327f400cc19700332ab400cc66f003318dc00cc1150033171c00cc5cb0033153400cc1d30033127400cc47500330f8400cc19d00330cc400cca0b0033282400cc26f00330f7c00cc8eb0033018c12f4005800a00660bf8019812600665608019802e00664fe8019832e006606980199412006600c8051821a01464fa8051868e01461a58051834601464b98051822a01462e38051893a014623a8ac48033034c00cca0900330e6400cc3930033005c00cc9fd0033065c00cc01900a30454028c5c700a31534028c1d300a30f8444e4027814e009e02880278e16035200cc0d5003305fc00cc09300332b0400cc677003318a400cc0d7003322b400cc7f700330bdc00cc0b1003322944344017832e005e0b180178306005e0138017834a005e0cb80178126005e0bf80179416005e00b80198016006634c80199582006633b8019803201c60d380718e160a02013c093004f05fc013c0c5004f2824013ca0b004f1a64013cac1004f005c013c677004f18dc013c00b004f060c013c10d004f27d4013c163004f296c013c197004f1d14013ca15004f009c038c1cb00e301c407cca0701f31354494407193ea01c6328807182d201c65848062804f065c013cac1004f0414013c0f9004f009c038c33100e3281c038c1710ca10066505801982fe006604980199582006634c8019802e006633b80198c520066337801980e200663c78018802f060c00bc071002f058c00bc093002f065c00bc115002f171c00bc49d002f069400bc01702eb17940bac7410df5005e0cb801782fe005e06280179412005e50580178d32005e0b180178306005e0d280178b96005e03880178126005e560801786f2005e0d080178696005e31b80178346005e0ba8016834b0f0c0d2c651034b281c0d2c4d5125105d62e38175822a05d624e8175941605d634c817582ea069646781a591e60696178852282eb05d414b41a382ca03720d0c17f0343171c0d0c1830343065c0d0c115034312740d0c5cb034301c40d0c09303432b040d0ca0b03431a640d0c163034315340d0c58d034306840d1c1a3034b1bdc0d2c25102e9068e1ae87f68343172c0d0c58d0343171c0d0c115034312740d0ca0b03431a640d0caad034306640d0c43b03431bf40d0c3c3034315040d0c53b034319440d0ca07034307b417c41998e02023a0c1c17f0307024c0c1c07103072b040c1c0c5030728240c1ca0b0307) (ReplayFast.packedGroup 6 0xc00bc69f002f004400bc14d002f011c00bc109002f000400bc9fd002f013400bca15002f1bbc00bc279002f27f400bc0f7002f0adc00bc919002f281c00bc14f0d5d004600880178d4627ea008c69f00233074008c0010023000c008c19500232824008c08700230ac4008c0a70023004400bc047002f158c00bc771002f042400bc119022100460018011998e00460078011986a0046011801190ce004664b8011827a004609880118256004650580119502004634c8011980600464328011985200462788011992600464668011824600461438011813600460018011998e00464fe8011994200461428011918e00465f88011823a00466058018800b031c002c153000b07ac002c085000b059c01e4001802e0006002800193f600060008011832e004650580118022009650a8025824e00965048025872600961cc8025806600964fe802589da00961d980258f660096001802593fe009652d8025853e00961c78025804a00de1848037861a00de04c80378d6600de0a48037850600de38e803793ea00de327803781ea00de0208037940e00de0a78c22804b065c012c005004b27ec012c017004b0004012ca0b004b0044012ca15004b049c012ca09004b0e4c012c399004b00cc012c9fd004b13b4012c38f004b296c012c29f004b0394012c3b3004b0adc012c0f7004b281c012c7d3004b053c012c651004b0f0c012c037004b0644012c853004b07fc012c137004b27d4012c053004900de3e98037940e00de4fd8037873e00de5058037958200de48c80378d9200de09080378baa00de4fa803782ee009601a802480670014019c9fb0067065c019c0170067282c019c01100672854019c12700672824019c0010067000c019c9ff006700cc01bc0370073281c01cc14f0073194401cc039008703dc021c7d30087010c027c2fd009f032c027c149009f04dc027c9f5009f014c027c263009f02b40874043942a010e0668043939e010e2cb80438706010e26689648073001401cc9fb0073005c01cc1970073004401cca150073000c01cc9ff00731d1401cc1f30073026401cc6bb007313343054037802200de50a8037800a00de4fd8037800600de4ff80378e8a00de5058037958200de57d8037856e00de42b8037813200de35d80378c1600de4e58762806700dc494402584c6043a009c9fd00270134009c155002712140234011832e00460ca80119412004652d801180c600460088013800a004e4fd80138006004e4ff80138002004e0cb8013832a004e50480138726004e03480138512004e08a80138ba6004e4fa80138472004e009802582e200960b48025804a0cc2009c005002727ec009c1970027005c009c01100270004009c003002727fc009c19500272824009c393002701a4009c2890027174c009c9f5002708e4009c11500271944009c4090027281c009c15b00272bec009c3310027004c012cb09004b05b40eb401387be004e2ad801381da004e32f807680230014008c9fb0023000c008c9ff00230004008c19700230654008ca0900230e4c008ca5b0023005c008ca0b00232b04008c0dd0023018c008c16500230044009ca0700270364009c9f500272a24009cb0900270f7c009c16900270024009c0cb0027040c009c485002703ac02340118ca20046243801182e20046109801187a600460d481d280130464004c113001327d4004ca0700132a24004c075090d00060128001842e00060098001800a00064fd8001800600066638001802e00060278001810e00061588001986a0006601800193fe000609880018256000643280018c620006614800189e2000664980019416000612d8001941200061cc8001872600062cc800197e200066058001984a00066228001991e00064648001823a0006011800190ce000664b8001827a00064668001824600061438001814e000652d80019bde00067188001832e000656080019cc20006031800181de0006004800193fa00066508001809a00061c78001901e00060648001827e0006117800080130094004c21700133984004c0ef0013004c004c0050013005c004c04f0013021c004c0a70013282c004c25b00132824004ca5b0013065c004c063001327ec004cacb00130e64004c39300131664004c2b10013000c004c9ff001330d4004cdef001338c4004cc0300132b04004c80500130024008ca0700230a8c008c0110067327c019c04d00670e3c019c0c900670cc4019c105012100466a88011940e00460018011998e00464ff801182620046095801190ca00463188011985200462788011992600465f88011981600466128011988a004664780119192004608e8011804600464338011992e004609e8011919a00460918011850e00464078011827e0046000801181e600460e98011841a00460d48011811a00460be8011952a00465b080108013282c004c22f001307a4004c00900670324019c10301d5000650680018cb200066a28001879e00060008033940e00ce6a88033806600e629a8039819e00e66f080399bc600e64fa8039907a0522012c013004b0014012c9fb004b005c012c04f004b021c012c0a7004b065c012ca0b004b096c012ca09004b0e4c012ca5b004b000c012c9ff004b2b04012c0dd004b018c012c469004b0324012c529004b0414012c22f004b))) (q (ReplayFast.packedGroup 6 0x158c3ef4011941600460068011829a00465038011908a00460988011825600465f880119816004600180119bde00460008011824e004606680119412004604e8011856200462b180118bc600460ab8011815e00463f68011863e004605c801193ea004613e8011890e00460808011806a21d2006c2bd117100160088005800a003600680179412005e0698017952219ea006c2bd001b003400bc005002f002c00bc9fd002f053400bc001002f178c00bc32d002f055c00bc9f5002f005c00cca0b00331f7c00cca07003300d400cc14f0033098c00cc403003304040a2401780ba27ea00ac159020d00160028015801a00565058015804200563338015802200562e3801593f6005600a8017802e00665048019803232aa010c14d00430004010c01b00430af42f1401b865a05ea00cc5c7003327ec00cc5d3003327d400cc1150033053400cc0010033281c00cc0350033098c00cc0190037028c00dc14500370af42f14019829a00660008019857a00662f1801988a200660688486802f034c00bc8e90ce50036010800d822a0036008800d800a00360b7800d8cf2003600d800d829a003615e800d8cee003653b800d818200364fa800d946200360e8800d834e003638e800d81560036058800d820200364fd800d81b6003606b800d80a60036627800d9412003600c800d801a005e00b80258052009600080258bc600962288025864a00960688025804a00b64e6802d8c3200b603c802d89aa1dda012c9fb004b0534012c00d004b0af4012c621004b0094016ca15005b05a40c340258e8a009642a802593fa00960b980258ca200962038025940e009602580258f7a009602a81f08043006c010c00500430534010c01900430af4010cc1d00430004010c1cb0043074c010c49d004300ec010c021004b0594012c723004b1c74012c5e3004b0cb4012c0b5004b0344012c137004b0e04012cdef004b036c012c025005b27f4016c173030d00960988025825600965b08025829a009615e8025800200962f1802581a200963428025871200960db80258702009606380259cc200966638025990e00963a280258e82009610c80259252009650a8025842e00966128025881a009654a802582d20096070802581de00963288025815200960618025816e009650380259a9e00964fd80259806009669a802593860096262802582ba009609d802594160096718802581d2009661a802597ce00964838025988a00967148025807e1962010c2bd00430534010c00108a1006e0a6801b857a006e000801b803600860e98021841e114200dc2bd0037001400dc14d0037004400dc0010037045400dc16f003719e400dc0c1003727d400dca310037074400dc20f08a1006615e8019829a006600080198032006e10484508033042400cc2bd0033053400cc0010033017c00bc2bd002f001400bc14d002f000400bc115002f05bc00bcad5002f00b400bca77002f046400bc723002f08dc4fa4005829a00160008005808e00160848005800a005e15e8017802e006600c801b805a006e08c801b93ea006e518801b83a2006e377801b834e1c8a00cc0010033080c00cc2090033074400cc455003328c400cc32d003304644fa4017800a005e15e8017829a005e02380178212005e000805e800b0534002c047000b0424002c011000b001400bc9fd002f0af400bc18f002f002c00bc025002f1c6400bc785002f29dc3fb40058022001600280178032005e0a68017808e005e08480178002005e02680178036005e06980179412005e00b80218cee00860108033940e00ce15e80338dde00ce2b180338ca200ce42a8033941600ce1e1803392261fd2010c01100430014010c0190043006c010c017004319dc010c14d0043011c010c04d00432854010c18b00430424010ca0b00430084019c2b700671ac407840219416008614d8796802f27d400bc115002f171c00bc667002f005c010ccab140d006e0a6801b808e006e026801b942a006e008801b800a006e00c801b93ea006e33c801b811e006e08a801b8b8e006e04c801b802e006e503801b856e282a00cc0c10033174c33c4005857a001200bc9fb002f053c4f64005829a001602380058212001600880058002001600c8005942a001600b8005804a00164fe80058316001638f80058162001605e8005805a001609b800581b60016002801b93f6006e41b801b8986006e26a801b940e006e328801b8786006e01087f4800b006c002402d865a178a00dc00100b900160008005802200160a68005808e001608480058032001650a8005802e0016012800593fa00160c580058e46001635880058066001600d8005805a001602c80059416001601b8005823200164fa800581fa001615b8005940e00163288005829e001201bc32d006f0a7401bc1250cf500ce33580338baa00ce50580338d921fda012c6a9004b002c012c723004b171c012c00313f500660238019821200660268019831a00664fe80198d52006600580198e4600663348019899a04da00bc14d002f0af437740118022005e4018017857a021a008ca0b00231a7c008c011002f053400bc047002f042400bc001002f1a6400bc9fb002f000c00bc01700330064012c7230ddd0066022801986c2006608a801981f600665188096802f1a6400bc9fb002f) (q (ReplayFast.packedGroup 6 0x5601a8015832a00560ab801582f60056504801580a60056131801584fe005600e801585aa005642a801580fe005604580158fa600564c380158f7e0b1a005c00500170004005c0150017002c00cc6990033172c00cc5bb0033001c00cc5b300331f0400cc7d1003324a400cc0d5003300ac00cc4c3003303a400cc19b0fed002e000800b8022002e002800b830a002e3b8800b800e002e006800b802a002e0f9800b8d32002e388800b80de002e4e8800b90b6002e42a800b8fa2002e00580198032007e310801f91c6007e46a801f86ca007e2c6801f870e007e4fe801f88ea047a005c00100170034005c00500170044005c01500172154005c7d300171f7c005c15700172824005c26300170404005c1d30017002c00fc053003f081c00fc451003f0b1c00fc01d003f022c00fc1810285006633b8019800e006618c80198c3200660718019898600661c180199066292200bc00f00090056224818480270b3c009ca090027098c009c005002700bc009ca1500270044009c00d00270004009c11b0027058c009c10b0027001c009c0b30027045c009c9fd00271f4c009c475002707f4009c23f0027040c009c0cb002724e4009c85b0027276c2e64011800a004605381848013158c5044005941600160068005829a0016008800580a6001606980058002001650480058ac6001600b8005801200164fd80058d320016060800593ea001600280138caa004e01380138026005600c8015870200565848015802a074200cc009003327ec00cc0050033053400cc00d0033000400cc0110033034c00cca090033158c00cc0d500331c4c00cc701003302c400cc6990033195400cc6210033036c00cc0d70033006400fc651003f01845034019878600660b4801982e6006650a80198fea006626489fc802f000400bca09002f158c00b401593ea0056024801583ba005630c8015940e0056153801e80270534009c00100270c942f14011829a002e006800b8002002e0ca800b826e002e2b18a0880130034004c00900170534005c19500172824005c325001700042f14009801a00260a68009800200260ca8009941200262b18009800200260068009829a00260ca8009826e00260298009802e002600280098cb6002632a8009802a002661a80098022002600980098016002200bc073002f1f4c42a40098012282a009c00d00270534009ca0b002738c4009c013002f39840974015829a005600680158142005600280158cba04da008cb61002318c4008c0230023219c008c0030023331c008cdef00230534008c00d002304c4008c12b00230004008c011002b328400acc9f002b201400ac64b002b0a1400ac389002b30a400acbf1002b086400ac4f1002b309400acc99002b311400ac13d002b325400ac8cd002b048c00ac287002b001400ac195002b282400acd7f002b158c00ac157002b04dc00ac9f5002b195400ac015002f040400bc00b002f321c00bc38f002f074c00bcc8f002f13b400bc27b002f077c00bc8c9002f076c00bca41002f102400bc407002f052c00bc25f002f03fc00bc0b71bc100463188011804600464338011800600466638011826200460958011827200460088017850a005e4fe8017900a005e32580178712005e614801789e2005e64c80179196005e0918017850e005e31880178262005e0958017850a005e4fe80178c96005e614801789e2005e0db80178432005e6128017988a005e64a80179002005e601801784a6005e5f4801797ce005e2fd80178bf2005e0018017998e005e6f78017829a005e00680178002005e00280178c6a005e31b8017832a005e16280179412005e6bf80179482005e2b18017826e005e06d80178caa005e28980178016005e07f8017990e01f2008c63100230034008c14d00230004008c011002f300c00bc005002f065400bca09002f158c00bc157002f04dc00bc0d5002f009c00bc9f5002f193c00bc65b002f1c2c00bc701002f005400bc101002f2a2400bc1d3002f01d400bc0170033126c00cc9290033069400cca070033182400cc6510033079c3ec4017829a005e4fe8017833a005e276801783b6005e24380178af2281a008c0030023331c008c131002304ac008c07b002330a4008c4f100232fc4008cc0b00233094008cc4500233254008c8c700230474008c0230023219c008c13900233264008c8cb0023048c008c28700230034008c14d002337bc008c0010023004400bca15002f282c00bc0170033281c00cc879003301b400cc761003327f400cc80500330e2400cc1b900331e2400cc4b70033324400cc8c30033236400cc13f003324a400cc0a50033065400cca090033025400cc5630033055c00cc137003327d400cc0530033040400ccb090efd005e0088017942a005e00180179bde005e0a68017801a005e000801783da005e00280178922005e22880178c52005e196801781a2005e206801782ae005e09b80178d0a005e034801793ea005e32a80178202005e00580178396005e643801780ea005e54a8017890e04ca008c0030023331c008c131002304ac008c07b002330a4008c4f100232fc4008cc0b00233094008cc4500233254008c8c700230474008c02300233264008c8cb0023048c008c00d00230534008c0010023004400bc227002f282400bca0b002f) (ReplayFast.packedGroup 4 0x4fb8001942600060008003800a000e4ff80038006001e4fd8007800e00260a680098012002e503800b8326002e005800d9412003602e800d801a003e3b0800f82be003e007801193ea00461228272801f001c007c001001f002c007c14d001f064c007ca09001f158c08c400d800a00364ff800d800600364fd800d9416003634c800d801a003e4fa800f8b92221a006c005001b27fc006c001001b001c006c14d001b002c006c003001b27ec006c009001b281c006c05d001b04d4006c967001b0544006c065001b0e14018400b800e0af2004c005001327fc004c003001327ec004c4d51251001e0038009814e0612003c005000f27fc003c003000f0004003c007001322e4004c009001727d4005c475001727f4005c9550017285409640098f5227ea002c0050013281c004c00d00130004004c16b0013282c004c2d50bc500160028009801600264fa800994160026004800f805e003e0078011800a00460e38011942a0046006801180020046060801182ae00460a48011803600460658011861a0046225801182ca0046041801181ce015a004c00b001327d4004c00d00130004004c195001300240ab400b800a002e009800b802e002e505800b801600464fd8011810e00460088015801a0056080801583a6005600080158892)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x11000010201000000110020010010000000010001000000001120000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000010201000000110020010010000000010001000000001120000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x11000010201000000110020010010000000010001000000001120000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 53, 56, 60, 96, 112, 148, 160, 173, 184, 188, 216, 225, 232, 252, 256] 0x11000010201000000110020010010000000010001000000001120000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 108 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

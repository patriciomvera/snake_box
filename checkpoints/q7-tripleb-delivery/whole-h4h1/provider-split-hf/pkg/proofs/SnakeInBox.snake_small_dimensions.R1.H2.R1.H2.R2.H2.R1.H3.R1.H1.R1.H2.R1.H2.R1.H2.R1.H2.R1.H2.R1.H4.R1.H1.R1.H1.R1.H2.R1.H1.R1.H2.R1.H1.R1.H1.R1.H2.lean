import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ea1b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122894))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x10d18f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61b43582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e899) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0x11e23445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d459833) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x5)) (.fork (leaf 0x1622b454831) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a625449883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xda1341680d)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c43786d) (leaf 0x123896))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1111c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x16629451883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1de39c578a7)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844f899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x18624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x5b036)) (.fork (leaf 0x1121b1) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a839) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19416825)) (.fork (leaf 0x1ea2f45a895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac668cb)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce19c23827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822c4578ad) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da39462865)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434867) (leaf 0xba56d236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd214424809) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba354668c5)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21a433865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023f460881)) (.fork (leaf 0x1e22c457891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021c436851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x1722d4598a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45582b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1131a5) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1422744681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346288d)) (.fork (leaf 0xde19c2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ca38c52865)) (.fork (leaf 0x11218f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x20230440841)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744c821) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19623445883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1111d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12689c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61d439833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45a899) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1da1b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1121ef)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc2b837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc54831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c437831) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1111a7) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x132834))) (.fork (.fork (leaf 0x10218428821) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12222408809)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x17a2ec568ab)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1101d9)) (.fork (leaf 0x13224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61cc31833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1da3345688d)) (.fork (leaf 0x1111b9) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10f1a5) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2444788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239464869)) (.fork (leaf 0x13a26c4681d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 27 1 2 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4d88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2bc53827) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca31452865)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ec3582b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e821) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10f1dd)) (.fork (leaf 0x19626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x5702e)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234466851)) (.fork (leaf 0xf61dc39833) (leaf 0x12581a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x10216d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2b452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3946a8c5)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32849) (leaf 0x11b806))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43a86d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c457831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722dc5a899) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x73066)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e27c4780f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1622b41882d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c69857)) (.fork (leaf 0x106a0b) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021e434839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844e899) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea19431825) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d83f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x85)) (.fork (leaf 0x1822c456891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61d439863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d234464889)) (.fork (leaf 0xda1942682d) (leaf 0x120810))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10d1ef)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc33857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc78881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c437851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1cc32855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x18628c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x5d03a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x11718d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1b235c6a8d3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14227c4d897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da374668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d439865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844f89d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x14622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x5602c)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234466891)) (.fork (leaf 0xf61dc39863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394668c5)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631461883)) (.fork (leaf 0xf21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc48831) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c434851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1b23542c855)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x19222424809)) (.fork (leaf 0x1722d459895) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1f63ac5d8ab)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c48821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1c23746689d)) (.fork (leaf 0x15226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x72064)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3986b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc568a9) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da374688cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc53837) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e891) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x13623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043c841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x87)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45a839) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1131ef)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1141f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1f63cc5d8b3)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d638c658ab)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c23646b859)) (.fork (leaf 0x1f61ec3585b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c436869) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c629c51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1322240c809)) (.fork (leaf 0x1141b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21d432855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0x11d88a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844f891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x6704e)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1111a5) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c17827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17e2844f897) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3346288d)) (.fork (leaf 0x108a0f) (leaf 0x123816))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde19c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15629451883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x14624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x5a034)) (.fork (leaf 0x10e1b1) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1181cb)) (.fork (leaf 0x10616d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2d452825) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10f18d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238460881)) (.fork (leaf 0x1e22c4568a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61dc3a873) (leaf 0x124818))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x16625449883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce19431823) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b43284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61b43584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f821) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ba3546689d)) (.fork (leaf 0x1922a444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x79072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x101163) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec598ab) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe5e1d084be86fb0df47d6439586fa3eaa183c30716710e361c68b368727134c263439193962cf21c7cb290fca1794300411d96561f9435b8b2b0dc2047436f43898bc2169a1c2c4d309810c1e1828b8b060d0e067a884211ea50df67d381dd1f510d361a68b2886f31abc59987e50ffe179457f87ce86c71adc515435d8a2a289c35b8b32833f067c59643558212047c0d0434d8bfe2f0c2fe42039b82080c6e142fb85f62ce21a3c7ff0f9d0b261648b3684eb2cac3f286b704e90d062608b3e867f20c444d42759656158452086de84df09d413781828117022c2dd8b38867b04cc2054311965a1a1c37e430f86520c940c6419983322cb2186c60316510bf627684bc85f3242c17c42fb82be239417cc90f03410bde3038b2885eb2cc4278809303e50bce45a88b903110bc61b68b2882bf2ce4470815f11c90bbe3438b3109da2cf2176c2cf05aa0632175cfc91fb108861108e2285d3088471042e78442387a16cc2211c390b361108e1a83cf079c69a42c383ce34ca15dc1e71a610ae60f38d2e856b079c69641398272349a157c1391a490aae09c8d22855304e469042938272347a0f5c1eb1a110a460f58d06851307ac682427983d6340a136c1eb1a0109ae0058cf884d3089c6544267844e329a132c2271949098e1138ca284c307c4643421b843631da12fc21b18e9087e10f8c688467087c63341ed98b208cc0f68c4a84bb08cc623425b964e15fa12ccb230ad1095e340870284a70954160424d9c6a38dc123c257166d088670b80011c310866685866d1a1906560ca8b2c80532cd414c80290541080663f8c8103df16e45974095812a2cc20f5ccfd039a33fa09ccd1b1a3a04d609a868f166204e459e4135965a04d459841e99a162dcc68641e79a52075469541e38bda2cca05ecceb19d2330c5b78cc48017002c66c8ce68017091c05e82271956088c64e8221191a086c63e81e903ce07ac0f7820103c6002c7eb8fd51819002e0058c1a83c7078c6144201840230ca0f7c1ef188107ae0f58c5083cf079c63041e9843231ba05ec227044607c410d821f197e33046578ca91932326c6488c8918ee31a412681ed03d231246258c45187202f461b424d98b2184c62a4247844e088c0f88cd519ae330c662823d197632a464d8c8718fe2d9c640423d998a330c6568b6d195d08ce1198c35035e30da119c1e91871089e64f81d31941088e0f88221191507c6111822703e207b40f48c5b18ba31546248c4b188a30e405d8c36844f087c6354223843631e2110c221043e08646364221843631ea10fcc630006319210dcc71036631ca10cc1e703e2317a0f3c1eb03ce313a0f5c1ef03d630fa0f7c20103de30c2100c20104323f547e98c0a8433002c60c420183c6309a0f8c1e703da31320f3c1eb03ce30f20f5c1ef03d630ba0f7c1ef03e23f4c7e88c0883e3002c60b41ef83c630920f6c1e703d230ea0f3c1eb03ce30b20f5c1eb03da3f447e78c0683db002c60a41eb83c6308a0f4c1e7185607a40f58fcd1f96300a0f5c00b182107a60f18c1e83cf079c0f48fcf1f9a30120f4c00b1825079e61081e3964a3072005cb21181d00260048baf001507860048bad001507760048bab0015076e0048ba9001507660048b9f0015001e0048b85001500160028b5b000d07560028b59000d074e0028b57000d000e0028b55000d00060008b53000507360008b51000506ce0008b4f000506be0008b4d000506865938b23168d06365928b21168906265918b271685060e5908b25168105f6586800a82df2c2c005416d95d2002a0b5ca73001505a6538800a82cb2194003416390be001a0afc85d000d057642d800682a32164003414f90ae001a0a6c853000d052e41380028293209400141479046000a0a2c8210005050e40f80028283206c001413f902a002a09ec80f001504ee406800a826f1aa400341298d4e001a092c6a5000d04863518006823f1a84003411d8d3e001a08bc69d000d044e34d8006821f1a64003410d8cae000a085c655000504262ec8006820f175400341058ba6001a081c5cf000d04062ca800681ff164400340ed8b1e001a073c58d000d03962c5800681c7162400340db8b0e001a06bc54d0005034e2a5800281a3152400140cb8a8a000a05ec543000502ee2a080028173001c29f8004815b001c29e80048157001c29d80048153001c29c8004814f001c29b8004814b001c29a80048147000c29980008143000c2988000813f000c2978000813b000c29680008137000c29580008133000c2948000812f148400440818a0a002203fc493001101f6135800480f709a4002407984ce001203bc263000901ce130800480e30974002406f84b60012036c223000101ae10d800880d30864004406782a20012032c14d0009018e0a5800480c3043c000405f821a000202ec10700010156056800480a702ac00240418152001201ec0a7000900ee0528004807302840024037813e0012019c09d000900c604d8004805f01f4000402d80f20002015c073000900a60368004804f019c0024025805e0002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12be77f836f1df9116e76d8edd08b612d223dcb2d0e0e11ea237cb3d09d612ba215ca2b090e2cda140c00105010e161c28b3e882b06bc23743f994ae2cf452e83f90829020e0d98093010510a64e989d5085610a22b3c1b3010e020a1fbcb290bd20fda1c4c1b307110d76289835c89871c540de8ceb19d218d431784c301e62ca22afcb290c022eec17b454f965e1df45de877a8983130459f40af83a602ba25ec4bd167d131e2638b3e8817102c59e454d8ef22cba2a5c703165915263738b2a86030c0459c4547800220a22a2c9cf1679150e4e48b3c83bb07745764541800a219a29fc9c51679147e4e68b3c83c3078428f40e981d22ca229ec5ff165114ee2fe8b288a73180459445378fa22cca29ac7cd166514ce0e985de8a63239c59c452f91c62ce2296c135164e1a4a112c001044914ae4728b388a5307644ad452791462cd2088c1cd02210bfe17f8b3886070c0c59c4305860a2ce2184c309167114960d9808281d703ac594429985322cd201ac1af00690a5e14b8b34881b103459e4523882a2cf2209c4131679054e0ea8152893b076c24e4197832e2cb20bdc17b165505d60ba8b2a80eb000c03a417182e22caa0bbc177165505e60bc8b2a843b073432d41f783ee2cc20fcc1f9166107d60fa8b30800f001c10e41fb83f62cc2150c2a116690a7e14f8b3485370a6c59a45218dca2caa28ec6df1655146e44d8b348a3307845834517913e2cd2165c2cb166d0b061608b368013002458745118fa62cca286c775165d12fe25f8b3e8a1706cc2d345078faa2cca144c7cf166509963e58b32809f0024292404d809e013459a85671655087e144826519e633d405e821f04ca33cc674862f19d5087e5948cd919ba332410f8505995a02d4657426599b209921f4cedb07d23b72281cb330f9a2f5c3e8417382e62caa280cb3d09ee2cf409981f089ff2ca43ef85b706190e3e5948561071d13f659681270346067a27ccd6d0e1e35ba27ac30f0615095e596870704ad13ce492892d169513be52b84e594562fc451144a38946315a132c26519c1125624a8f9c89c712547cd42018402320a247c48f1925137e5278a2a89bb227459a44d59eee3de426a8487167913662408473169113567bb8a591ef1132674582d71d19131676d89111db9130e38d81c5034212ee002818c897337f41358dfa896f37446da8dac896b249c5a544b386a22dac1ad429d853a2cd2258c7ff0f9512be12a8414895b04cc20944a9966a0a845af829c894f2cc427b809103e506760ce8b2c881f0d5c5ca8350868724344848b4a85fb0bf459f42e588fe056422842c78d661aec0c4426b900a2cca133c34312222ce2130c2c7166d08f636586cd0311089e1d0845307d5088e2078b3c83e3121422641eb835e153a0f4c6c70d7e06220f3cb2f0efa2f343bc406d8cc61dd2030c06100da060a09cc32706462d2205bce8b05ca3a32005c1e9094e079c09c821b1a3207ac1338261001607c4111822719f233ec11e826b195e32b46758ce918fe320405b85f3165109ae6438c9b04d632bc675860b192109ae6548c97194e32f46688cd919c509861308cb704d602f4666426784d602f41338cd119ca002c67d44a78922350a0f4cd571aaa129c6a281e91a8d129e10d8d15055e0b0c148c4911a81086e14884a704ca339410d826719a5129e67b826519b23382132c21b199e333411e821f83da32ca10dc1ed04c232e20f6c265094e12a410d821f094607b2254c2011909129e2478c9489472cdc2518c550afa314a251cb2d18aa016c62944a19c12001c705449f9c860014722449b966e39441438e5289333c241c68f0a892f3db42018f6e892b2cfc7cc84d51f2d124e7dc81e11f7509a67e080091f85099e1308cbd04d2123c1118c9884c3099c249820104c1124e2478c96840331fc5978c810402022c59444919a6e2ccc3678d3883e707cc598448f991e025464844898aaa17fa23ec1d303190a061278281044911ee340870088ef24f449b8b4a88e31dec59743c396520dbc1b283c3061911be2f185550a9d11b6307830c88d7237c59c44698ee62cba0e3c1c71691043e59683fb021e1bfa233cb3103f607cc048818d040a07fc5a444658122063222ecdc11b861ec4597445b9db63b741d7892f167107f60fe8b30889f130c59f4071862e01c418d42ef826a0bbc3438b3d089b0954205444b92ce25a40c444498dc22caa081c61f0206110631481a080f72cd4150802907e60fac03d8063031910fe1b6836f087b1814594443b883a107c0c64433915222cc0d04431967223945f688e68207187c081861a885f238459c442d89a60e84264442b8c8e19245a5442993b227544e989d703421904212c643169510467a889db1ea5102649589310341101e00181c300fe01d2202ca3910d22892201c46514862cd21fdc6fd16590fbe20f811907dd0fe612a8b36841b37041068dc287ef16b42ff43f59f3e13ec7d043f18fca1f321f4c921123606820cdcb7503350f6e4ee89e116950f164b9897103110f0e2d98b38858b0b1459b43bf9ae636221dec8e916710e4e1cd839287772cb40cf8b7703310ee624282c6874b22941d243b79f02076c7c143af9db60cac76e43ad9ea23d4c4f289e703410e96316895a87471f94599439f9d5a3b0a1cccf1503b23c5a1cacfa30729)) (q (ReplayFast.packedGroup 6 0x802349ce950d2339a473f468f967202241948306835735b40d58d6e8d1b3b6c19d8edc8a972cac0c685e3008a05ea209c4f704aa0c5c5ce832082532cb4340851f0252152a111cb3d04462e3c209468b9e663d12344cd6d0e3635ba342c247063d102676d84091db91a0e5208a248cff20c42a3467b850a09fc0c146799ada1c546b746779c4a0904713428d9dfa0a3477f46759c4a08fc713465988361962337c83d133514966e087ab1b8512762dd85dd0b7a3bd42df82e70cdd03ce6758ce901e603e40c641b5836a1272042c0850a4919ce02c803481ff147407f85208ce328d451f8b4a8cdf1714794865b0ccf3cdc330cf491eb1099e133818c8cb71264247837d09c60a441ca82c28cb310645a4465786ae2e5c1a946559b3e36d22a9c55303d5187e3128bbf0c3d194e2ae86290879115622a82e48ca32ce441e8ab7085d193e594893f0ac2192a326c62906a9192e59485b70fd614f226dcabb09b62ce2083c50d020e11c21e1cb290c4e16c418642f185e20db431383c28c9312f42788b308c8b02c405981828c870f1c1f184c683ef07dc5ba81f88c7f02c405981728517072c0e4828a88db18140ce4325946628b20bdcb2b02ea2dc40bd40fd967208e4192830881f703f407d8b4887132ca42d6846d071118f62ab81ea8c731b0435e818888532ca421486130ab6157a31bc6b50d620622319cb3f076b0ed44ba8b3c8c630a6c5c4829e8c3b02440fb461b965216cc313830c8c2b13c459f461393ae27640d0460b83de2ca2303c26b0a6d07f659881fb16d207f20cdcb2d03360662302c215042e2d2201fcb390bea178c0448306806b00fc059815700690e4e1c98b3e8c0704640bc4601967e13c425e85ff839607240c145fd966a010c2f045fb846208922fcc26b04c917de3fb87d90a6d17d60d181a7061d17ce10985368bdb060c08a83a903920446096811082e70ecc1d8818282e305c45bd81728bc7068c0d3818c8bc32cd411d846305310dee2f7850a851b0dec4a08b3885170a2c14681828bbf050c0a4853e828b052c0a2853e847f08fc41f8b348bbb3b9c77483af1d9e3ac475d45db96661aac3ee85108bb322a416b8b348baf2cf427b813108150b667928f0105b1175676f8ef08ba73adc76845d19d6e3b2a2e7ce911d4916261268e7a8b0f399473d44a19cca3a0224dc4a1093515fe6e38dda8aef371c6f044a3894636c22b8cd9b1b6115b66cd8db6892312446c4426d84da35922b5cd4b1ac912e61368d5e893f352c6af42cd859a162477042cd8552161c76642a9855215fc75c42a984be15dc753425f84be12e4749425f849a127c73e424d849a097c15482cd1c5909361268e6684bf15ac12f85711be515ae2b4856d1bb915a62b1856b1b91158e25185691b65128e25185631b39128e24884a31b15124615a84911ae90ad613682b51ac109b6149826d1a990e9649d81d90749163e59986c10ffe17c43e54573901615ca2c1cae51189125e5728694892b2c0c2c1449396021cba0f6c1ed0b1d08ce0f68cdd0466125c678429383da0a4c2498cde876f0edc24a458b876e162a24cc4990b1517367a78f5e8b973d347af45c99e9e3d722e2cf4d1eb9170e7958f3c8b7f3cac79d45bd9df20ba22ddced91dd916e676b8eec8b533b6477545a79dae3baa2d2cead1d89168e7578ec28b433a1c74e459f9d123a722cece891d3d166e15d8e708443379c11045999bd208822cbcdbf1ba916566c88da68b27364c6d4400b801636022c8c00b1afd163e66e829283db163c0f68cb48b1f32c466542699f6209a2161cfaf04d10abe7d88fb485233ebc7da421b843635a212ec21b1acd002e10d800b1ad5087e12e8d4e8437163c14882c3055e087c10d8d168b1f09746a9458d84ba3542134cfb304d10df67d2837c892b3e5424a458b9f261252271cf8f09c50ede7b583b689333da41db448f9eca123a174cf0705d10b9e78282e687333c0c1cc84991e1d0e661cc8f1a8b133b242c3ceb50aff3a8c2bbce8f097339e424fc24d1cc50aee71982ba857338c415c42ab9c5e0aaa24dce2b05510936166849b093e38a41268e38893f127c723449b89363952110cdf9044109e66fb827884c737d413144a19be2097a166c571059a12846f784b91bfd12862508e0c8ae337642b6cdc50ad736bc2b4cd990ac7361c251cd710923357415ac26d1a910a4e677823284db125c24882b50526343c676826c8923124469d449799b6124e6588cc68403311410042eb98860802134c2eb04d2124c7df426984d23f1a175c2eb092e124c7de449784d23f121dbc3b71efe125c7ba43b7876e3e22247c48f1efa125c7b9448f876e3e1a174c2e909323c4a174c3991e3d0b9e17384991e210b9e1cc8f1c85b30b6424c8f0c85b30e6478c42bb85760b641268e4085b3127c72742bb8936397215cc2b90576093471f42bb893e393215cc49b1cb50aae15582b9049a38f215cc49f1c950aae24d8e5885530aa4155824d1c750aae24f8e488553126c72b422184420aa425c8e068553128470a427985d209e425c8e0484f31284709426385ce098c25c8e0284c71284708425f85b2097c25c8e0084bf1284707425d84ba0aec10f8d13055509762488d3e846708cc15c82a904f23442119c4911a790806131848f0402097c119825d094512d62b1804d1651) (q (ReplayFast.packedGroup 6 0xc8c2fa846c8b7b16f42e142e985d2170a155c2e90b7d098e13182aa84bb09746bd470d843635f22e1c70d0b850aee3868f3885730ae425782bb1ce51dae15c8e6e891b0ae473642e79dee0b9a243c487167a295c2468b2c890f121c59b42138ed62cbc3f8821316511dae59587ed165d1d8e3a086b70fba14d23aac0130ea91bee2f286fa825304a459e44dd84fe1372149cb330ffe0a4a301c6031655040e05381028817295c59e8b3704aa121c2054761870609c41ac4649967e1d0432445f78bee2cca391c73d0b5e0dea256cb3d09da12b220ac57b08291bde21b87228c631bdc59c456b8c622cd222fc58d0ad50576520815c88b3117c22c8b488ebf197c28647579dea0b9a3aac17306ed1d4e2b084b505311d4659585550d451d3e331821c8e9b24e42944519956a14623a5c3a70752060a0f1c55103d502d605a81e316511d262de85be85c7104459e42df85be0b8c5a4457d856a12441df81ab1ab1016e02d857d16591c3e77183998e1e3bcc1cc41f783ee2cc23a3c01f003a03cc3738b288e8b0e041d68b3c85c73a2c1718e8c85bf3a3474582df166d0b8e1718b368bab175416c47439e6a1b3a39fce6110fe397a39cc6cb12e6288a26dc4db165d04ae59e841f0256088a35fc6bf14ae25cc51540e981d22ca2143ca5703d2288a07bc287166d03c632c80f101ee10ea39bc07903191cd66da8dca8dc32cac2b086e08ccf1c3433347339eb2123a356c20d04062d22216c4f1085919b659b8261171a0b1220ac6ad0829070e6e086ff1b8506fe0df81c31691046e08d866d16551c8e2108435167a06344f287228e633b9c7ac8ef51e920b9c397c70d1e6d0c6618d8b8d06311cb659c830916ca0c0a039c07305ba0632342c84b0d091cae59e854517a2150a305c7df0b6e14f2045c08b0c151c960018335031904be097840a8e47000c0d047219096151a38fc84b109a102a38ecb2b02ee046a38dc3690cad0716047835a837b35b46b781bd038a0632220c62708811c6659a823b08a60a6238bcb35046a0a8203ec07d03191a8e595866b147614722b3c0930acd0e5e59f84d3072d016e02d8b368bcf2ca42f3830c8d3b336405e469583aa0682282c5150a21135649d89471695127659c86a30a5d0bae175869c85271794283421f84322ca42828d59043e358c5968695198a35dc6bc8d6d1ade127c2618292851b0bac14684d51d363aac74a849c8e2b08646ad8b2d1656351c0d5821f1ac635da32dc2eb0cb516f614685bc85b3135414682d887330a341cc458d8432163224dc4af0935093610c84af0402093474042ab895e0aaa2b4c219040215a46f042b9895e0ae22cdc4af0b35097610c825c8e27086410f426d84020864136421b8432086a154c201095e08641548eca8b13080410c84af0b11128e10c82010945158e10c82010ac5097e1008219095e097c75244b98402086425c4711840208642b48dda892308641008490856b086410082b4817b086410080bc8b2b002c2ca45938016164a24cc2eb09310ede17583b68b170bac2c5448f85d6123a2e1c4d50b8516fe26a85be85cf0a3417342e9851a3bec174470f89aa3c9a386c4d51e5109062f485eb031108fe11f824116711bee3ef86fa8e132ccc2c787ff0d8606242f782648e0f2ce411d8365060112c62588b328e0b04cc0fd4703896e36546cf4701946228dc5a54103815215e408146ff8f5e1eac0d046fd84aa0c5a37dc7ff0d861f5a075c9430a3103a60758b5d01d11bde2978be90a5501de03b818c8a932cac2a48bcb08911bd659c830f060d1bce1978337169110ae2158a2b0ddf295c59e408b81162cba13bc27704fa060a375cb3906d20c1a373cceb0c5e33a2372ccad195e14142f38b2883db2ce475983af03d91b8e59884f7026607d2370c7eb0a391b7e1008219056a0efc24884f91ab51b7616882d316911b6e176824b05951b6673b8b371d323a6c36bc4c91cfe397c73446d586d20d62369c4d5051a3cbc73b8b371cd639fc74d8eab1d7e3b4c7738ef505ce3ca479b86cf1e663c9c1cc8ef31dc63b3c75d8ea90da33a5474b84c91cbe161a367c2eb1e961a6c2e6858b091e1b1e1be84e3072a1ae2362c51504c91ad61ad865704fe191233bc515167d0d4e13d836d06a5164651c8a2c801708642c886771ab219d435a800a8cef097400546758356351226acf210c663c8a10ccd0b1a1a135410c8b2e89ab046c59542eb89aa2cda100c675040212d41754675965619d41008695165215941754675966a0bac0288200895f19d459c8676851b3bfc77e86bd095e0a3459a46bd811e2ca235ccfb704d11ad610f821a83e307c459e4393967e13ac1c946b39cee39fa301c1a30c050ee659b825507711a3e34780fd03191ac641588470a8d05460a8851e8d5309541c1831e8d4f2ee429c46a58c5618b45a546538ca62ca2351cbbb077907be0f785b7060d11e623c84508a372ca43f5856106991376118837682bb13740ae851a823f143408f854c86ef0944112408f811e25241bb8b34811f251459c4085811e02120a8c1510a7d1a86141869f870612ca24ecea91d823b4c24e42db85b60632046c08d01091a767a585cd0cb61a6e7ac8f5b07023cfc7a24699905a151a34bcd6d036e35ba119c4f91ab6127a0f6cebb1d9e3b8a05ec1ed017a08ca34ac2eb009a) (ReplayFast.packedGroup 6 0x3b6c19a8edc8da339dc59b8e6b1cfe1b42004c9510011102676d8edd0d1a1c942044625906a10ba081c441020615e45df862483c708f40f18188900b37046e547cd88820c323cac2f911d51d0e381879506190d5e1ab835a8e1b0cc431846b99db60cc476e469d93be278c5a545d58aae14f221cc439166508062ea82010b470ebc758457d89c60e52268c4cb099e2d22017c225005e060a257c7cd0d390fd675083f50b450b661fa86b8859b0fd42684287850e1f342be421987ea1d0a100cea10f9a0a1c38682d9095e080410c82cd1de10bae1fa82ea8d9f0fd4367428d9d420fd414646d387ea3a8436946df850e1f3436f465b87ea196a2e7cea10b9d093614387cd0e1a09322b4c7cd050e15a22d2cea10b490e7e750839e84db1f3413642a99d421f34143870d055116263e682870b11128e3e682870945158e3e682870ac512e63e684b88e231f34143871089231f341438490856b1f3415a40bd8f9a02f21dfc287077d1656143859480170a1c0058d911b510df61fa837c872b0fd41ca48019d423aa23fec2871b1d1fee1438d8c8ff33a8475547d58fea2cd43ea82a08feb24fc2b2853c8ca324fc32847bb8b6e1f7c22380ed0a79111e59a87df09fe1eec2af4439966e11142218439088e0b9459686c3165e1f7c32482928fe72cfc2638b81097d1f662f284410c110bee08f82fa8faf057c08a47d5811e1f621aac15f06a91f1e2db87df166a179422082f709fe1eee25a8795811e0a62363c54d0a9e136c3ca4137822604dc1c8425f850e3a843e68e7704bd15d61fa858b0d8d154e51d86b714490e2e2ba8552809f0e2c0274769966a118c14b43f587ea2cc22c9c2871b1e164a25bcdbb096d1d0608a8703861a2ecc17b46c984162cc21aac76909fe14f407683548bb3145429a43978d92056c59641158a1a0d542a64111822a04421a3cb39106e1f22143cd830f1a36120f4cdad1b721c0a0a8cb3f09a612fa0a7cb3f09e2113a0a6cb3f0a260e5a085ce8b0bb23a3206bc10b013a2cfc3f98b3d029e144c28a8b33050e07a406b814d17be2cba0a7cb3f166213c43c6844e829b2ccc3ff828882172cfc3a0810b04e22cda085cb3f166213c43eb8b33029a1d041a387f3029e1e3459e810b167e2cc4278878d0a2612f41d0410b94ae1b0c0a8810b0312113c33b8a23028e0ef41b78359016a1ffc3dd8288889f2cfc22784bc8f573b8c3d547bb97be2cba1abc2b105410d1e1a3835706ca1d0459f43578fae2cf41ab87d506b203dc52b867714461b0c5994347966602d43fa83470f761f0c3e387730f0e2cda1a3cb33016a2cbc5ef86c3068d1fd63a08b3e8fe71fcc597402384761d2c01182988fe71cf459947f18e5e3d223f6cb3f07421fa659f84f107091f9e36184ee844f08ec11347e38afe126a3f0c23b0fc112d625a805116551f8626983f28fb3014429e431d863a2da418f461d89e21872395cdc1040e370a0b2c20b1b2a370c6cf8734829f053c0b2872a8faf0e0c59b47d586b22e641ab47d3811e0d6a3e8c7cd19b21b9c15a47cf8d3a1f3665680b5195d058e6d08db50f2d05360a681630e551e363c68b328f97123474147c9967224fc2db846a8f8b134c1d083971702131a3dec86910d606223a0c741165d1ee60c187b781260c5a3a0cb31167a13c459a8b330e821b0c3db84ef0a2a1924227cba3089d1ede1d08b330a2619223dac73b0e7a06223d9c5130f0d04be59e817304aa04ba3d8c87710f214f210ec6cb0439147e1c88bef0a3d1de61b087788d2b0cd449586948a072ccc3ef85028f5b098c6e58dde8f570e6479947a783da0e623d2c11507d500f6180803d0611098e386826289371c3424d42798e1a09e22ccc70d0b31088638682208b131c342c4425f8e1a097a3d1c4d307360fca34ac69503190916122822489a33cfc59e82bb1e920bac2e68f330cb63cbc2088f58899b13342688788882f04cc20b402f805e0c5a333c31f00720c5a2d1ce691d0a1e842ce8eab0b463afc2d38ed30e923b9c2e287570cce196a3d0ce850db11e7e4b4874e8d733aec76a85bb0e92171424c837d0d720e54271848f1eb23d2439787570f3b3b9c2ee879b898a3b1a3ccc515098d1bfe37f8b2e8e4f35b43938d6e8a4b149459747979b9a36542b843fd9e7e0ff47a042db9ea23d4c4f3863c816f3a2c74680b705b51e561f5811b82362cba2e1c5c3093d018e03183f28f27084c286477d9672242c3be44339d1610cc74646478c8e2cf23c8c487087228aa323c48506791906320864707591c366f682131bd5086e386821b0dee358a10dc21b1af51bde6b68d6f1ab62dfc6ac463d9ea21bdc7a94487890e2cda31dc5eb0c7901e659b8249063e01e416446358c6a18ec0d0478f96561f74351433d967a13b419e478d8e822cba3c5c5ef0be206223c4c1a9034a2d220f8cb3d03e2121412a8ba1081900a659a8365047600a23c3c3830eed1e166a3845f165635dc6bc81ab1ab2127a3c1c52b0c621e061b78b348eef09c43bb45d19dc63b942628ec70ba11dee595855b0ef51df641d849c8ef703942a4477986d62d223bbc36506b50ed659e84eb076a07c23bacaad03b9165e2cb8db91b59041629c81050a791dce1448515167d1dc61278383062d1b9605a85348b87336437280bc8b7f3a2c74684c911622cd2236cb2d064e)))) (q (q (ReplayFast.packedGroup 6 0x1f7c2db853d0aba155c6a387130436164c3fe8d951b46165c3e787850ff6367c25b85991bae378c13c82b91e7e121c7b0867709ca1f9c365889f0ada04f439e87b51b5a3e343de86b10ae21e5c2c888850386377c7978889112e15fc1318e8d1cbe126c3b5859f1cd21b443d083c310021fe41d685a51dde214a09ecb2f167a19dc24384e516521f7c09e8536851b0a343c6814f16610a365978b290fbe375c2438dad0712365466187cf0f0a1fec6cf8db516522cbc3ef85b7127e14f42ae8d470e26086c2c987fd1b46165c25b85991bc609e415c8f3f167a3b1c5958f610dce0f0c1d687ff165a356c44f8cd903561e5c3888ddf09363e3477782631cd61dac3d08e850ff216742d285070b2222147978889112e0a322e7c6cb047a1ef433f452d89b6134c3eb4117822e14b21c4c3890a6d141e7638f610e7e21d47778e770da2161c74688010b9e3b042d1884687132f6c283413d965e2ca449f84ff027a1b2c3ef85b70a7a15743168389100608f43de86b1110a1d0451e8a3310591a561e284e4898720f4331899a851b397c746828c88fb075405b44359a8e130c59543f59ea23d4c1d68437086a11f2103c0050c69048e3a5811081db37046e18207101101fe6618b291a8e2cac66c86e7050d00be59a8b2b005e012c1b68463052e2cda021c155022100be59a8b3316522cfc01785150bca3bbc7308d470e26086c2c987fd1b2a368c2cb87cf0f0a1fec0f485990b3636b46cf8db5165e16dc3ef8b3109e23e3479f8b3d1d8e2cac7b08b37070609c43c3835b1d620dbc186853d00a203b42318855053a375c15688cd1bc6199c18e8dcb04f21a546ef848d05e23b742188263075a3cbc1fa402f96662cac3bc8b2f16522cdc2f28b31167e13c459487df0b6e2cd4138846310aa0e0c4068289089e09ac04b8509005e0d841b7853d00a20a7403f82ad059e119c33382ed10462342017cb3508c6215459884f1052e20fc3b0804300fe0ab416882cf08ce199c3db82ed0e96048c01748d1824e2cb23bcce611a8e1c4c10d85930ffa36546d185970f9e1e143fd81e90b32166c6d68d9f1b6a2ccc5988b2b0d86227c2b887971bca09e4246877880c32cfc0a7860103960182467c49b0d5a15fa3bcc6c3165a3e3459a8f3f167a3b1c7b08b371cee132424584751d06168474c87f90b4a3bbc3bc8dd71bbd1de6131865110023b0476985bb0bba1d5c1748dd7119e083659a82710406083446687788d1336b46e587970d12070a105cdc11b86070c10582070975233e2bf849b118e168c1cc82bb109f3d2436785cd1e663cbc208884e919b37046e1820b040e0bb2465c7570e5e1b3a0bac1a502e9232615d8f4882d33d447a989e302d22d2a1aac5b70fbe0e0c13887870d3e103c1ad80b506de0d520a8c74b02a11eae16c8ebb0bba3d447a98ecf0eae10dc4f3872f08121eac36748c79cc22cd459b8e7709922072344c689077d1a4e349853c913f351c5958b2d1ab606ac44f48c59cfe228a460c0f70d3e2cda45fc0b504c922f62f1817a9177112c44248b79db63b74198833916910c7e09c831e81eb03d407844c3877e0a1c2618d6c9167378c13c48b1966a012c40c48af847a112c515402b80561cda455cd770ff50a5e14b8298914b289c5fd8a228e2f0b3c38b47558eaa060a451ce9510010a5e153829691431804598489f893e0efa44ec18d08ca1bcc0298215000d226e01b8055063122660588084900f3b6c76e880706720cc40df48919e5e1b643fc8ebf1d8e3b4c2dd87491e7e2cf436886d310023b6c76e868d10a624c416d488d9bbe098c734488594522f6c5164591947225742c88bdb1451220e0d987bc903f207c7a9428d89420a3241cc75710711cc674c85a70ff21d2475f85c51da61cc2440c3bf1b411de63bc883e90f726244c3842e90f30efc2b84877861e1192439c05f0e9619ec012835090e33b6c76e868d0d29219e7358e7e8d2b24c434a48659d2a200475d48638da22002430cb3704920b3c16447318e62196a429cec71d82214a42fcecf0e1d119618f831b0492119242ec84105b1216e6ef826290b30efc6d08db490af093c18b4855966a012416a829c8947330c5948cd90dce128a429ced30b7617743a488518eae17143978f49109f3d64426c48f0ae9211e76983990b7617743ab82e9059920fe41f8b34908b060c421c24f044916464ae859090831944400483f85422d8414f48398b8a1cbc330c6610cb5207e21a84370319168e75e8ecf0ba2168c7714175841e05d232ec83d1472207a2b7c65d0cfa0872088c1c90221125624a856e897f136c25f44458fba2cba1d1c3a3165211143508b36905f2ad4416caaf169520a615e8224904f1e2c41148258312171e2e3872290471ffc2588bdf051116262c4825f0b9e20862648e5e903f19a44cd481d8b0e173a40dc8310e41206659a836d0531205e41d899a902b1f1459f48139b821b246e146998ab6110e314855e8873211c34c40c7818e0a621d1c43916560e8c21c8b2b10261abc221878d0525204e596847f166d110e2228443167e12f42788b30902320f4235480f95862d2a385cb2b0e16156c224480d8f1a14d2405cdd70fc51a4e076830c80db16dc55b806c8ca339dc59b8b351cc2132434945ad8b6e19421bdc5ad0b8e0dea404c6c90319201e346818d0e4b) (q (ReplayFast.packedGroup 6 0xa621abc36506ad084676a82111d750e562e0853286ab1714330421f8f7a206c0c44187927e28f40c342038e961fca0ecc3bf0ad906fe6ca8710830f1fbc28c4097909220ec2a0402f967e00bc04b8485166d02861f688a4812f00bc2758b3306aa0e541cd8b2f0142192428485151b2a121c39d873d0f7a2cb436188a51656289c20183ef0f1a13946ac8d470e26086c2c987fd1b46165c6eb82210982136c32480971f1a36b45988f61104e0fcc4b88eef198a12bc10f8b371e82127c3fd8255070607a43338cd91bc607640df82791cbe058c15c8203091a377c3ad82631b86061a0bcc17916ba05da1fec7150ff502861ca80a1005e0e6c59884eb097a072c0e48095166d07861c1841282171e143fd40a1886a00bc5998355072a365459780a10b5e078418f87651b86042c2428b3682170e6c595848702161454513840307de13946a387130436164c3fe8da30b2e375c11084af0f0a1fec6cf84b71bc609e415c850909d63d845968d590b1e127c1e28eef1e823e346d68db51b96377c131876b030e2cda0f0c02f16661b0c5968485166d02865978d95005e2ccc1ca843507362cac05084db02d23e341fe841f03c21b0c5968485166d078618f87671b8607842428b3683c3351c389821b0b261ff46d185971bae088425787850ff6367c25b8de304f20ae42848515073613ac5958f611ab2127c7778dad1b6a372c6ef82630ed6061c59b40a1805e02842428b36814300bc21a8b3306aa0e541cd8b2b090e2cbc6ca810b0a2a0784513840307de13946d68b310142375c284809709d6351c389821b0ffa368c7b08b2d1ab21bec2c78cc5095e087c1e28eef093e1fec7a08f8d03d2378c13c8203166d0c7e2828bc70bb1080e6a387130436164c3fe8da30b2e088415c8b2b04aa11cc1c186a90cce33640ec81bf1cbe058c2468ddf04c6061c10186ad063e1c320f0c02f16661b0c5968485166d061e12a83830d52199c0ec81e1016e397c1df859f1cd215c43d0857f0ff2126c2d281870942228a086ce971001028601785150142027c3848b2d090a2cda085cd470e26086c2c987fd1b46165c6eb82210a1214541cd84eb1656121c7b080f717e221a47778b371cee095424283830d52199c5968d5903b2078436186fb0ffe1c242158e5f117e12c466284af043e1afc086859b0daa127c3fd8f4107f63e3475883bf1b3e15e4306856d096e33646758de30ac609e46e6848d1bbe3a0c131859d0db239a41cf87f91cfe061c40086d11d2a126c08581c30afd10d60178b3306aa0e542308487147210d4442896712d214543848b2d090a2cda230c4eb073612f459881cb0392025459b44359472121c434886b11822cdc28a8485115e2cb404f870887db28e436586cd0f7a22ea1cacb3f165e00bc5998355072a2ca449f87df0b6e13ac1f6878d0e760e1426084db085e20c43da82410ba90fb60178b33165e2ca43ef85e507121ffc5968485166d0d5659a83ed0cee0d5422e8b3686ab2ccc1f68b3f005e13ac5978435072a1e6426d867716562cd42318649165216dc3ef86c70a1a0d5459b4435966a0fb433b8435166e1176138869e886b2cbc55b8b3307da19dc59a8b290b6e1f7c21a8b3f005e0e6a21ac64903ce14341aa8b3687db0fb45958b3508c60db40258297166d0fb6597802f16662ca41f68b3687e7179441143ed890a2cb436185e510450e561cd8b3e86e30db4151431f89020954239831e85bf2cb46ad81ab04bd0ade1b2835884231e1c75841e19ada35bc0de81c1065a0ccc26c41d988c60db4025827107de0bb41514165877e00140b281bc837f0efc21a8d6e830f3cbc1c0885282d30fcc5b883ec827b06fc0c6402f967e2cc409e802f029e07240e58095166d048e3fb83888223136c269842e812b19ec34f408188c2133c1b8821103c101a61d4874b0cf600d2017cb3d012a25c44b98b330f162cac597802f027a2cfc319895d1662141c27880691a8e1c4c10d85930ffa36546d185971bae08842848f2f1f1a19dc04b8f3f1d8e121c7b08b371cee0e0c23a8b630222209c5138715080628f451987fb1b3e12dc6f182790572048c0c3878d17be1fa41a08dad0ee63ac42658db504d6200c3fb808108b6083c26882df03b216840b48b4b073e11742d38dcb1bbe098c3b58e830db21fe475f8ed31dce0aac2e2849906fa0abc134839509c6123c7ac8f490e5e3bbc3ab418796562cdc091867716c604441c1878b0a12025c2ec85f904260202091c38309e20adc142827f0f6e1ee40aa812281032cdc5b1847509e22cac4218079006a02040c3850a81032cac301854b002e226c44e808108c9142e0aa818303960bd2088c397047a04440d9867b108600d40c145078cee2cb43618826851b1f7c12085d8812b2cbc5998b3d005e04f45958b310cee18543f38b2d090e139459b8397167e2d8c14681b30e46048c04a80350ee217b2146c383072e08f42e78001048e1edc09180350bd9048e14281230cf502060d286f280d3142404b80f70f7a2cdc0d985af0e4611d45b18095006a0c643b88183039204b40fb81f300d202043028139066218c426d84c1075104f60178b3d165e2ca449f85b716661f7c09e897112e6090427f853d0aae0f143da850b0c1e0e2209ecb33027a1794594413d966600bc1468b2f167a00bc5948b33127e) (ReplayFast.packedGroup 6 0x90c27241cd878a087a04ac74b085500d65978b33167a00d410680950cee2cdc319802f0b8e0f140d781cd16610256597809516622cf401a8633166600bc1068b370b8e0f140d781cc812b2cf401a8b3f1666014404a8b2b041a2cc4319848712e625c40178b370b8e07745198a3d078a06bc11e8043044a1e345ef877310061fdc1a181eb0439089659e8035167e02545958b3300a208345988633090e25cc4b8802f166e171c0ee823d146628f41e281af00861b142fb81eb10060d0c59f8633166e08940e5821c844b18cc33d88430305087659f84f10fd2130426d86310116020c33d884483d70d3c421864483bb08f43de8a26812b025459741218006084204acb3d006a18cc59b820d024219dc0ee8b3f041a048433b8b3703662cc40a781c9012907761e281af1662073634f827f0c0104865998035167a2cb4361897312e2209a087cac30f52077201acb2f06f600d43c68677029e2cc201acb33167e2cc4595837b0cee08341df8bdb166e043c01a81cb029d043e1068b3300a200bc59f810f06ae073459687ff167a121c0d7821f02421a1c188821d0af20be41c4876d0ede18c20e6c14f039607243a5867b039900d65b18069008619ec01a81cd830620a4259410f890e2cf45998051005e2cfc1068b2b016602c43a58225039a072402187bd043e054459688850af60e2c3ff81eb021e0be425f8893111e0ef2112c0b116d6191433d8225057a1ad21dfcb2f1666171c017420799d633a410380f286f7121c0178b3d1666014427282430b8e2cba1b7c27f00c10d5e1b4865684871b2c366821e841b2ccc10685e5165108365998051167a090c4b8820d04c62cba106c2430c662ccc1068b3f00a219dc594893f06ae2cc459785b7086a13fc2ae852d0fe50d5e5998b290fbe2cba14bc69d1ea5090e10682430f1a19dc0a78b3084c72ca449f84350aae1ed2121c051090e2ccc12188851466083457b8af3005e0a5c0908263165d0a5e0288b3304862cf4017881b165e2ca449f84350aae0dec0c44263965224fc2db843509fe157444782f911d62abc352424396660144121886910d61ed45974243805e2ccc028820d04c6090c5974121967a19f428f81210439090e435886903122bdc5798b29127e2cf43ef85b7086a13fc2b787b10aba21d417c8243155e1a94220884913ba1502131c37b1651090e594893f0a7a1ec42ae8794841b01445998b3d005e121c121820d165d090e5978b29127e10d42ab82430b8e0f12121c7390b8e087a106c86b10d22ca43ef87b5041a285c29a420d90d213942e3823c83c7090c11240519656014459a8b3d167e2cbc231897112e62ccc0178b37041a1454509827111622ca43ef82410b6e044c1588b3103c61e340a741e3966a2cfc597846311622ca44b889730482111c2db87df0c66171c0f1835b0fe60dbc29641e38482038c0f1420d966e2cac59a8463041a012c1b68296841b120459b847509162cac0288b35167a3654597895d08c63e34797897112e62ccc01784c51ec22ca4120827110aa111c5988dad041a39dc59a8b37099239846a387130436164c3fe8da30b2e1f3c3c287fb1b3e12dc2cc859b0b4236d46e58de504f212347418e990ff216945948f3f167a18a41fa826300fe15c2028c051167d058e0e481cb04ed05560ab8155030504de388849a80a32cac59a805100962cdc1b6829708c5044e2688b2880a32cbc5948b330bca2cdc0178b331f1a2ca459a82711cee13247308d470e26086c2c987fd00a21c543fd8da50b2e1f3c44f8da1096e16642cd85a1090211d42458d5b098a2cac7b0811308c6111c5988dad041a058c6f28279091a3a0c74c87f90b4a04da108c81f1ea104de59a8b37099239dc7308de504f212347418e990ff22cac138846310aa3cbc5948f3f167a18a41fa82110a2a0d5c758813684233cbc59581ab1a8e128c13141379dde2cd459b84c91cee39846f28279091a3a0c74c87f91d7e16a43a485c50cb63d647a4872f0eae3b9c1088801026e19420c8c9df1ea5044e59b8b33005e2adc59e8b290fbe16dc59a82711656121c231844703222764334851f022611a2131ceef0aee098c32888011d8216a40c787491dce21420c9c9430a31064659a827116521f1c314862708e6025c1b282d7107d063e76a8ebd1016231a0c0cf591f1a2132028cb35166e2cac028804b16661b0c1b68271077e145434f40519666014424386c3144614542098b3080a3014459b41379bae216a028c48116522ccc01785e5165e2cac07b81910302064c0c786c30a0e2ca43ef85b716562cd423180f7167a121c1b78365086a1eec02880cb02ee0a7412c81190ae60bb4437886d1096050429882f90d0204dc2ef878d15ba138a283c83f0562208c28a835a89c707cc01b81fa89b30dbc1ac4481966e2cac59a84630902012c1b6829689032cfc24044d18faa0a72258ce7f1b9a2232240cb291666179424044259ea23d4c4f18f53075a19044ef8424895f36b40b1448196622ccc59686c309021454209448196662cb43618823165d104e5948b2f0fbe053c3c6829286af2cd4138835684330aec10c409785f2184c04b81a0820702a40814137967a04dc34084130a9d11ce55b877c88c315a413144358c162ca2215c4d30fe5104e090851e87df3b9c41c43bf966a121c511846301ee))) (q (ReplayFast.packedGroup 6 0x1bc625a8b3484b72cfc289825a8dbf13c42324479965604640d1817882b3056423c42878dbe0a1c59546e98f0608fc14c451f815a02ac28f46e58ac21f94304425d84ba35b410d87131a8e35145be8d6e84b32cd425a825880a7014c5944447888e2ca2290c521165904060808b2a8cfb1d0c5944491892219f230ac0a70c2907fe0ff8b2a8b5f16bc59f465d956e197218ec31d165101de05180768c77026431d453b8a762cb220bc485082d142e2858b3285cb09cc17245ad8b5a2cda198c331167d1b8645a881a84cb09945994673850a19ca36cc5a50dc914462888b32855f0ec415746d18b4a22fa2e3c8b90b8d099e1338eda8d2f1a5c11946c7966a0d942fe46c58036005c0de46bd804200740de4557967a0e6c256432584d607ca18ec62b0aad0c3e527832485970c3c18e40278596009c16044bd966a012435e417182e22caa1dfc78d077e12f22efcb330d6e177a35ec2d50ad50fa60ea83e88cbf121c515462385da0b2659b82c916c60b2a1d2c913129e0e92163c3a108a904765958a410ac2047203bcb2b058e290403b4367815a03d21afc36706be1e222e0c03b006207d201cc055007207d20b4c23902d1099e76e868d04cd03d622081a10b82188a078cb2b0fca1d4c28e40ef81e203d4077843a80ef197c370405396720da404386b501d20c1402980768d6b2ce41b480870601145e5d985168c7721ac11e863a8d672ccc3ef87b50a211aa63548b3c8a43066c0ce80570a411036123840c84cb0a245ef82648d131a2451345498a921ac65bd8196846708cc085402b807a00ac18446a98496191a341c6b70d051a7676a85bb0e92171424c82690afa123c34ccf591e921cbc3ab83af1dcd14e62af82f70a72022c1b983008a072ccc2f285028d2f22ac27c810a87d72cf41f5818c83fb049c0ce806503f906de0db81968d2b022c18041138952044a09ec339027911b6596846d061d119e093846680f700f403d446d824e11b2291c523167d1a265fe8a24845b08b41378842846716345968d5b1ac608ca343c05500760c0a340c9410f0119fe1c1866784aa199a33ec7cf0b1a358c45584ae82eb05d459546659eb215d624785748cc3158452486e88ca328ec51246418116021c31843ef90e20fba30ac0a90aba1f62307cdad026d0a5e14b8f5082f305e459545758b1615d42be85a505210dce1b986bc837b35b46b781bd165613e459686970c1d153e59a83650e3114ee0d380570335058614181608a4713b41a0416182c22cfa1f5c43b0496148a162cb29127e158429d416182c22cc43c68513029d073617981cc80c7018c1f5416182c21adc2a78b290fca1852037c2c500de0b022a4c26b0a9118d602c81828c3b0db432287608a9f144c34f4521824e0632228c7dd0cd61482161c217009d0a064b082c282c32cfc0b083a083ff2cbc3328521024a153a0b0c2830b4a07fc23f8b2f05021a841a880b50c9e2cd4229845102c2228220bc4f704aa105a0ffc1ff167d18562f285348c1f06c40c6460b80ae0b12301c8c71d790a56322835883ff0a0c14a418b83fe1b720c2cb31039606140c582f4852b2cbc289869f06a202d43278b3507420e0c1ad829508fe11440b0822f114117e639d875e8ab70bcc4124549826a1bc40ca42338466139e33a88aa8203156c2af81010a9106b60d68152809f139c02745ed966213b438245df8fba1ed429a45d59b3e1cd442d42e588ae0b92119c45f115608cc1f945af89e20d02097cb3d09d604ba0c8c1911ea116b602b82d50cd9169628a8b3e8a2314d45e385108b47372c13c459f90d608f434a459b9652157431485388a332ca42f58518874700641d1459997e61f221d1c0170036152a154ce9908d108061548200805f0e8c0174593967e0e6c275834084331d5c17482188aff225c516457782f61c743c9457384fe210a2b4ce8b08660ab40ea85688adf02dc0e984328ad33a2c05b82b10ccd158e1b6876086ef2cdc73b84c911890abe13f837684d30abc134411f823e2cba230c4db0fe50dc66d68460866b012c1b84103814e040a09ec3350279155e3ed830c8a6f1dac741447d88fa10ca08fc5b70fbe047a161c8350e410a4614882c28a6713c43db416582ca201228fcceb0c6a33a228ccb29127e155c21a406d965e1cec3ef806c8a171f7c1494507817a127a27dce99082503ee67580fb19d10cc627584bc827b0cec198813c89bb397c25944d19daa3b9a25fc6b3114507066b681c11add12ce250810d1cee161a24dc20f0cb105966d68b310d1205943cb435187060d42097c011001e04ba240c9730e7615ba15cc5990571088611082b888e716642cd437d8442166a157c37d055d0a461be829088d31fe42d2442b8ff23b02209c7f91d7d097612e87fc8437086c3fe42799bca09e21f9cd790ff50efe27d8b308047008c59a415182a22cfa1cec82716650e2e3c6853487130fcc599437b8d322ca21b7c82316650c463fa8b28857b1874598425b8f8a2cfa121c32909ee0e0c04882550641064e3f7819280870ea402140818a120202112c3891665087e2d68b38843b1c0c594420d88061e420f5c39d09b9077602d825a806b168c0f6402f806a2ccc2f8802e837f06fc24d402f966208340178677166e014634f828506dd00be243802f167a2ccc02881dd166617bc01a41dd878a) (q (ReplayFast.packedGroup 6 0x336437384b88f7722ac33a80bc8f030aec427476b812619ea15bc38304e20ada143c8790cea0a1a23fc48708fe28aa337c1a703461e02199ca490cdd0cb62f1832d06661e223afc1bf10391c9e59c8ab70a5d1bf627586fc891309043f2848888a3114459547178b1a07a2360cb330d820dba03ec7e100c601f20f8c1f1167902f605e88ab07e61bdc283410b966e042c2d282710d3d16663ea8d6307e61f146a38506843f2ce441e8ab70b32087a2cac5950f751bfe2b8858d0b2e07a43f746ab8ebe2cb2136c7d504d9104e74d841288573a6c21544699d3611a234cce9908550ed63b583b48d2f1dac742448d891a0ed2327c48d1d0909e66e682788c77373442d425d84ba368a2edc25d1b49002e12e800a8437086c6d1458d843636922b8c21b00150a1e14385708af70a1c6d0445f8f9e117a257c7cf0b1902f605e845e892329243eb42fd85fa2cfa116c013045909be137864e86e312441b8410182022ca2245c4f1167d11362bd8b38887b113459e42c389160b0a19fc33f16690eae34c8b2886a71c5c59a4281887a2ca2004caf7001107d643481f48467027431d4077813e01da110c8b5050106ee05386fe82171fec3938cc50f9e163459f83ab1cc206ec119810b0d2e1ffc3ee85db0d560a2439e873b016a2cc4110851306a5088652087bd144e1a242578487167a12b466c826d19d633a43a380f9087506ee3e7858d043636946eb81bb044222cc0f447fb8f9e163410d8d591ac61a5c0dd8da51bae088445981e88feb1cf439d87bc8faf19ac309883d156e266a393c7f51bae1f5c10d825d0e26356c3938d468ff31b0c1c447d783761f5a3fac7f50e4e08cc66c80bc8feb0ff436183888e4f1aac1c446e19ab609741fe81bb1bae088445986e10e4d1eee2cb87ba8faf08843eb88b28fdf22cc11047bb8f7608823ebcda503d10eae1d5821b0f9e16323eac0bd0b191c9e6d28da1096d0eae6eb87d506f905661d5815883e304cc0f844bb90261b1439384ba8fab002c2cb8d951b4506ee0058da50b2d06e640381b9037622da109c2130a21179e1b985e6820b2cac59a8b29020a04740ae81a087ff0ffc2fd4549965a09ac09a85488e071154381407b966a2ce411d807a8fa71ef434147798d062cd236ac4810311137e51a84de8d4f144c3504647934a266a31cc7e7166918de2e985d08c3f0e0c36a85670cf5161e59986390a1515ee55b881083db3b1c0f64525809a012c28e444d89d6113209bc7e3026e14943bc41699d662ce42e98168885b15ec3ff861e820b2ca42b08104871f144c216421796521f4c1c7410d821a39dc2c3404f842e013a129c48504a5094659e82510c8d10f6353843c8ab31e342858b2e81332cac04e80991492156431b46ff81721bfa358c6b103291f2673b8b37076a1684410848c8f8f1cbc14f46659e921992129cb370706094a3e2cb2d1ab213e43cc47bb83d222ca3dbc3dd07c620623c9c3730cad0bf62ff82fc8ebf1d7c2eac4f110ed013e245804e83f32cc4048879503f10fa63af8b2c83fb2cb40fe8b3084cf0fa4133459d88c61adc59543b58b3a39dc741407f965e336405e810b076a01fc44f8b331a8e1e343618b310baa1494395850b040e1e4a3d8c5ef07891e8642b8182893f1f3c24f4229826608a2398c48d0b423a0c1cf87308bab36b46ca8dd70ba905960b2885a8f33358c4554793998a0a1a377cdd7116512be3198a25145e0eac37743b5895e375c42d4021944a1a241da401f966e007c0108792818b007c010801b09a60312161c50f0585057659a856102b904be59e8485025d1e5e6dc8dce8f2b00dc02a831a8e830a0c3a047938706188a3c8c5b70c1115162208698880318cc24384010a891dbe0488b3089ab13542cd436394760d8a3afc1270346067234cc7df0edd08a61148b2c8c171d7c5954229890a06520f1c22903c516ce59b82ed090a182c34c43958b660e523a0c0f704e21d0211ac2cf0469040e3ff81028a87184c2a14785955a2d2a3c1c1f303f600dc2f14039965a067401c85e28057133401544b5896a14e2004cad510062954004402396722cd411d8ba3004600b4180455d8c52157429c4781870621da311cb3704e2188a3bec5f506051de6395820689771cac25d81c2867f24fc19f476f8b6208723b6c5b10341135e59a83750096178217fcb3909ae0d1417f467d8df619f23b3cb3506ea031a3b2c2310ae507161c181c48ebf158428e422b8456078a1cac627121e0e522fcc5f9165d1d6e1c1835a848b08ac12247438df615aa3a0c59116691cfe243866c87e32ccc35b83f08d1f2ce4269868e8adb36542b686e18f9e227a222c81308890a7e7a485c90cc908d611a829e8c9f1d2c0c1822f1085176659987df0f6a1762162cb290c9e1fac2db8bc3058911160e18b3100061cac0c641f592e21b820cecb2d033a2d8c0cf404196661e342228510806700cc02081f48e6b1e3417e4723826a1e7a38cc56703051c561cb848717b214ea36dcb3f09a60e6c291412b967a13b41cd812a8d331b6c0c642e582c20b94595465b9d763b542dd87490b8a1a6432d471191463aec34e470d873205a61d78ee2818b0e6c0c6843b02d102fe05f80c5060118de59586370a391c1627b87b88e07058459545278b56087228bcb350a2e149a2a7cb3504f6153a37dc2f7043a) (ReplayFast.packedGroup 6 0x2ce437c826b1662016c27e8a390c222f1c289831f0a12143c27880d10d6e1b2c59b8383060e039c59b895d167209d41b28271027a121c015873e81cf05fc33785f5007e0eac29383ed0f7a062424388330d0a151c2a4851711fa039c2a1417f8332121c1f68527007d00ae0cc828f05a200aa09ec7df0b220fb42bf887d0f2103863ef81770b4a01c4019827501aa2cc437c826b00b62cf41148b3681ab056c28840c9978e00cc30884d508be02ec2db893f0dca2cc403887df043a05dc37c826b00b6032459886f904d6016c1148b3681932cf459f827509fa122c49f85b70fbe0c7c284850f0d962cdc27b8383019219bc0d3844d027a1b7a064c19902f6121c07080c90e820d62019cb3f02ee1f7c18f86b7165600cc59c8b3506ca18445e380d50116211206acb35166e09c41b281950bc100ce59a86f902ee1f7c18f86b716622cac06a826b00b6056c27e84f10a1e14243088bc700e216dc55b81e7166e09c443082a7077606a40d281a70bc61bcc0e9876f00661b7c190811f02fe04b4127866d0c8a0b5c2af80db012d0eee5e3861100e205dc3ef831f0d6e2cac0ad85b7032a2adc3fe42a786b21364107c36d09fd079e1c18b36832b012c37d40d58df205dc3ef831f0d6e2cc4595826b00b62cf41838b3680672cc427886f30b8200cc0f3407180e22cfa03ac3071e7d01c60388b391d6633643ea86f91ab6358c3dd87171b5a2cc430886e7178e1fdc40183bb1e5e05dc2d28eef04d61f7c02d8513063e142428784d31ec21adc6eb86e11656351c45981ab02b6141c27e8195167a3cfc39683b5073e00fc661821d075606fc04581911cd61c1c26e86f71d761a747c6403f96720da459c84d301fa2cac347803f074601140cc80d501ba083c20381390dd501c659f805b0df205dc1dd8611178e135405d85b7127e1b9459584a108be13fc598826b0fbe0c7c27880430d96056c27e807107062cda038cb370ce613dc2ce807500f21dac03840759656178c0c6854b0332038406a80c900ea0a9c1ac459d966213c43b781f903961e8227bc5c70399128659881f1166d120e73b8e6b10c61f6c73f842b1da616ec3ce87c687e321a434443bb82ee169437c8d5b001609ac3ef805b166a398440187f7178e1b9c3088cd9166236b43ea8d630f76176c38b859708e62cdc73b84c904e216840f88b3f1f1a144c18f8dd707e23d842ce88b31656351c3e581ab060e010c28382a91e7e1cb473488411cfe10ac1dd8b3900f60d9401182b687772cd41388e611e5e3bbc12d822f047618747588cc309fe06fc49c89430942043414b82d883e32cf427b81f084b722c42234217890206820bbc84d10a22f1c308825b166e2cc459f84f104ea2ce43ef8217029e134c32180510eca072c3f98539043a05541e083c908be022c3be8176860f04cc24286b084b71be46ad800b19b21f546b187bb0bb6165c38b8dad166218443738bc70fee200c428884d16723acc77787df1e5e085c5958d4703562cdc73b83830eee397c2398f8d0726096c0a780511bae2cf479f8f6100fe1bbc66183ab076a14dc73481bf03220e7c32d4195966213f409983bb032a120c0d38b390bea2cc409980c5031a1dbc2e086e3060e08241af421796622cdc1c18b3f029e01440e581c90cf6085a13acb2b0cd609d23b2c3a70ec921464268b39166a1e1c59b484d8fbe16dc5e38611109a08745988051166d213e33d869e909b2cfc59a8b310c222f1c2db87df109a0c34047814f02c60d6c1c18b36909b2cd422e8b36830f2bcc0c347d789d60e6c26346f78d2e1bda3c8c5ab0c111d166ca86550fad135649f879083233d447a981910e8a278c26a45a39b5a36d459885a304f212ec423cd9510f11f5e40084bb0f591e9607180db0f211b261d487a4892b210477381ed0eae1f5a12cc1dd092a0962057c0db05ed00ce59880910d9200cc05745c1966213c42e04309967208ec26983088aff21fc2bf481f83da207a3a7c9630e9d211659c823b09a60c02421c271166d20e6309899a905b114c201859d144920a62f587e50aaa1822244c09b013a12223accdc30eb22cba1f7c3f507dd209e28988148daf36542c4441389f61b5c20948259b6a20023e3c7490eae1f1a411c23b0545207e17382ab0f8d206e79781690ba60e647748f331195205e2628ec71d9d1cb66eb8b2d165606ac1fe88810ada2002181c3090e5a0c0c594808b011e1f7c29e465b9cbe128425984130cb520463658a248a4f1f7c29340f98c5e03e4594480b834e015c03a464f9cd2193a3c8c7df0f21193626987f280f72cd459c84d306ca01ea2a2c545165118de3f184bb037d153673584a082d318dc0b44235846a2cd2286cb290a9a1434326821c90133b1c01a466789d6199a219c433166a132459b40b7816e2cda3edc29d08d1048e2f287db0245201e59a818d05da011a3bcc3f30f8a351a023c36d008d16666ac85988def104c14ece771cfd00ee01d81f6844f2cd416782370539046e08d866b09a6089a378c237107d159607b82710ef1117e2b286f087e7117c45583f30dee127a402cb330d860dba358c6b1165920066ca863b1b5a21e23fecb2b08c615da3fdcb390476134c35a44e993b2184c17c85b50e4d07fe27084e90db9041e0ff81070fdf06843098816808f011c2b547e185d21f5e1cc87808f9f))))) (q (q (q (ReplayFast.packedGroup 6 0x2cac6d688811b6a04f442086990dfe12341548f8d0c3a330c22381bf0c060cd203dc3af1dde2cd459b84c91e7e2cf47638eb303b213ec6da8ed3027a1252035c02b167e1e34598807b09da0e6c26084cf0996016c13586f90e761cf42f6813309c61b6c59c8169127e1ef42db87df166e01ac1838b2b023a15840ae87d882d32cd402d826b0df200ac3c68b3100f62cfc2f684ed0266138c1cd84c10996133c035cb37090a09c40cb806500d616cc176838706fe098432c8b4908b2092c0da818c81d72ce444a836504761a5429e407b967a00ac3e0873d0e7603ac03d81cd0176184426a407b805603ac3e187bf16621e3459c819f0056375c66c87d50df2356c6b187bb0e2e22cc73b80eb0f861efc59e873b0e7a1ef43448a411a8e141c598807b0e5a14dc59b8eb308261bfc3e4839f167e2ce451c80431e5e28f47b08f8d0f82016c0be87f70c2201f472f8e691cfe022c0b487d51ac61eec38b88b31cee14dc59b8eb308261bfc3e4839f167e2ce4598804303563cfc59e8f611f1a36b439d878d0f6a0eac00086450c3d067e27286330fd105a60d780bb010d022e79f8b3d1276221c77782971d1a1c42043cb3f1672134c598878d0fbe0a04304836901160c0411881830c8a020a03ec895112e01f4140808700d103ae03d8b37167a00ac59f8b310f821cf43c686f904d61f7c02d8b3504e203ac1e280c7035e02ec23180430b6e18440ca855f087e096c113856b045e060c14a8645056202343588127100d03ae59b8b35099200ac6eb8cd90faa1be46ad8d630f761c5c45986ff0f9239dc73087cb055209c403d81ab1e7e2cf47b08f8d167e36b459887c10f861f7c0758d470a0e1cb44208699027613142d486e70c223bbc0cf8eb11d763b54773875705d21e041cc8169118e06fc1c18cc3054e19cc02181b1816209ba0cfcb37166a09c459f81a483272cc40c18155025a1e0c0cf413b80562cdc59a8271167e1f043ef8b390c220692075c07b166e2cf401587bf0f861f7c26f81930b6e2cd4138802b167e2cc43e087bf0f861cec3c686f904d61f7c02d8463008603ac59a827100562cfc3e087df0c220692075c8030fee184412d8195047e08bc075814305e606bc06980bb0306288c2af843f0162121c2b5808d02761ac20c9cb370f82031a09dc12705d903ae484890d01d5031e59a8b39167e09c430881a480f700ac6eb8cd90faa1be46ad8d630f761c5c45986ff0f9239dc59b8f3f167a3d847c68b3f0f7e1f0c39e8b2b1a8a141c063863312ba0f145fe8f2f01a6289c2018a41147e2cd473084c904e21f2c03d82a90b6e13142298eb109f616a440187f70c2220a477789390e920a5c2e285751eb23d2439787571dce3b540d88eba818f2cac01587c30e7a1cec3e98b2b167a00ac3df87c30e761f7c09d8b39018e1dec3a88651147619ac55b87b505e6050422440c7966e2cd4264802b1bae33643ea86f91ab6358c3dd871711661bfc3e48e771cc21f2c154813b1d6213ec59c84c50b5216dc59587c31a8a141c79f8b3d1ec23e343df8f2f018e034c3448a23147e05f43fb861110523bbc49c8749052e17142ba8f591e921cbc3ab8ee71daa06c475d40c7966e2cd42648e770056375c66c87d50df2356c6b187bb0e2e22cc73087cb02763ac427d8b390dfe1f241548b2b167a1efc3e184df0aca35142838f611f1a2cc43e0873b0f1a1f7c02d87b505e6212c40187f70c22186430b81931dde053c1c182a70696038451f8343028608fc063844688a700ac598878d0fd11126274899a8363039c4204143967216dc298849d127220ba070cf2f166a2cac59b8f3f167a038423f85ad07ea039c42e40eb868620bc33880ea82772cd45958b3d00561efc3e184df166e159459f86f90fbe016c1b284490ef61d4435183630ca228ec0ee87b508be05f40a3814308a2160409d84930c22186430b81b10476114c0c9875288a72cd42b5817f05d9112659a8b2b167a00ac3df87c309be2cdc2b287c10fbe08ec224845301a602ec41686110abe1d9c15b4453966a08ec59b802b0f821efc3e1873b00b61ed4179884b10061fdc30886190c2e064c2238767056d1126759802b1bae2cac37c8d5b19b235142838b311b5a1f546b187bb167e2cd40ec8db5027a210475d8365108a022c59b84c91cee1c5c4598e610f9613ec11d86ff0f920aa43e185651f1a1f043df87df0c220cd414c80d90cf906c60ea81b10e51064e59b8403041a064c1a18907158619b45a582d70e990cd67978f3f167a3d84201820d01c23bbc34e85ad07e90c2659c823b06ca21140bf82710afe225404582ed066a14f203ecb3909a6118c11d8365061205fc138806305da01f402482a2880f225c21a43ed914610aa1d5cf2f09ee3acc59c86e70fbe330c1d581bf0322218c75d8eef0d390eee0df886284072cfc2698202851f02d429a427b9472112c5124029966a210c0144279966a0d9411d817f061200a439b883e83cf217c3c041d99b2a367a0d4cdad1b6a211c13c41a5966a0d9411d84d309ae12d42f0417f8476134c01e408796720dd4043884482ef14dc209413d8f5a12ec40040e79b5a1d1459840e59cd21bda070c0e501b61122064c3a1166a114c13d807a815f2204412407191020762019c0e3015d00ae59f807101c225743ef81770b4a00cc13a80d50192) (ReplayFast.packedGroup 6 0x5b435240318a1e2cdc1c18b3909a62cc4278819b0a7600c208bc3a7075219140c740fd8e4223dc47f862080df18cc59e884b0e4223f42008117028900ee2878b3707062ce42698b3109e2121c38a819b0063051c018834906be01bc16085e3062a0502018c1a301fa1bd42f180310075063e2b3806882fb1c4c2c681e911661f2c7638eb30786127c1d68569015e13ec7348ed31cfe3b9c451881e82df057459884f10f1a113a0b4c7df0eda1f620aec5e500561f7c112414789e219bc0cd41439d760ba40f3413b96562ce426980eb08f20c2208ec10d1d7503ae44b80ea817702b42a2403982b60992017cb3f00561f7c017873d0bd20892017c5e500b62cd459b8271070621842648e77166213c43ef802b023a375c2898f610a1e14242d2802f167216dc758877301a21bb435b823d1f1a356c5958d4701760ff4370800102b616841cf80391d622cd459b84c91cc239dc389871711661f2c27d800100b609c41c18861167213142d48b35166e13247308e770e261c5c45987cb09f606ac6d68b310b6e3bbc79f8b3d0086187429e849f011e02bc25e8841094603b475d818f0fc63b9c46387570ba617443f040399d8e04ec76d8edd0d1a1ae40dc8339033611d4302803907d204b40c682ed0c3a0124405862f05ed050610481f682772cd459b84c91cee375c7778e611e7e2cf437686b71ab62cac6a383fd0dc206ac38987170b4222cc1cf87cb0b4e13ec7698ee70eae0ba43c083991dc63b3c75d8841093e02be6d680ae823b179459887df0056031c0a741118af619d44404047966a09c416a804681c31f5438b806503562cac6a2857b0b45037e41a844881b71c5c37f88b30e6100be01785e90e7a00ac3ef8224805f179401740cf8e761b2c282402f805e2cfa063c78d044900be6d68b31166a0d947778e6100561f7c59b8e7704e213246eb82250f1a1cec7c682b7075e1ecc3c38f610b4a1dcc28480d10dda1adc11e8d5b1656351c37083fd000206ac0ad87130b4216340f488b30f960aa466c86e70a0e22046da880110821a642d4802f165606ac6a38b35166e09c46d68f3f167a3b1c76985dd0eae0ba43c08399006a231c0df8cc309ad00be5958b3509a608ec23185fd097a010c3f4883f0306008c169802d05e600bc236830a8177036c12c408b84f22ce200ac015074e08b2043c72f0b8a3e34332407d8eae1f82032c881035100ae0328b37005605845958b3f00f70a0c28982c6805701940158b3f16621e3459c838e80f305bc407406b9b6a04f2032c02b167e2cc43e087bf0f861cf439d878d0df209ac02d806b0266184403287bd0db62ce42db893f09aa1b9405d8b2b0f6a1ac441884870b26288c0a5811080cb2cd40158b3100d604cc3c6826b094e2cfc2f686f900b62cdc242819700ca0bb413883b880d700ac6eb8cd90faa1be46ad8d630f761c5c45986ff166201e43e187bf167a1cec39e87bd0d12290459581ab1a8e141c6d688811b6a20041da8b3f00861f0403584f10f1a09ac02d8b371cee14dc1c181f910061fdc308861900f624fc26a84ff0176117c33987b5000219143dc81830106092417a80df019e049c1ac818d054a202a03dc78d167e1cec39e87bd166213c459b838303f239dc59e868914822cac51c80431e5e28f479f8ec71ec23e3459c8eb300fa0ebc3f487650cde0e7c2098e5f0b4e18cc7698e6909ca3b9c73f84870556022c3588199024e055c0aa80b70126228c18d808703da0cac44482e70a521cbc14b829e80f32cf401587bf0f862cd403d884300d62cfc59884f10f821e3413587df00b62cdc1c181f900f2184408e85b7018e06541538b31167e0b0c278844f0a120d2c07040c796622cfc59b82c312ba210c278878d165628ec1b1847f0e7e16b4063844e823b00ac035826b0f1a2cfc59884f1166e0e0c0fc8b3d0f7e1f0c59a807b1086016c03c8b39023a2cac09d411d96622cdc161895d108613c451d836308fe1cfc2d68787018f0b4416982ed0a12119a03dc06b00f600ac59f878d166213c4227850f0a122cd43e0826b0fbe016c59b80c704e20e0c2db886103f218440ca80e1011e083a070cb3508c62cc425e829b031a034e16882d308cd01ee035802b167e1be46ad8cd91a8a141c5958f2f0faa358c3dd8dd70dfe1c5c4598e61091a2cd479f8b3d166213c47638f611f1a36b43df87c30f1a09ac02d8b371cee132413883830f9621840fc82a9037a22046da813d10821a6476985bb0bba0aac03d8b391d623aec767811d00f63ac459c8e610056375c66c87d50df2356c6b187bb0e2e22cc73b87cb166a2cdc2648d450a0e2cac5988dad00d609ac3c68b3f09e20e0c0fc805b04e221840de88811b6a04f442086990dfe12341548f2f1e7e2cf47b08f8d0f7e1f0c39e87df01a61ed41e28eef028e050426f82d901c20b6c51f88030fee13cc0a1411d8d1228d451f88030fee116c77182e70f023bbc1cc407b9e5e39840158dd719b21f5437c8d5b1ac61eec38b88b31cee1f2c59a8b37099235142838b2b166236b4035826b0f1a2cfc278838303f2016c1388861037a22046da813d10821a6437f848d05523b1c76985bb0bba0aac7b08f8d0f821efc3e187df0eca1b9c308807b167e2cc43c687e9075218cc59a823b1cc2375c3ea8d630f761c5c4598e770f962cdc2648d450a0e)) (q (ReplayFast.packedGroup 6 0x3dc0ad8057004e1524127874f1106055203aceb1073e010c73b8e7f00ea006439582110fc6075203ac0b7031a228c02b807502f9079e23c81e587ba0f042604169808619cc278824902d209fc0f341df89e2072c0ef87a083ab3b1c24181ed03ca3cfa0d8cec707d206c405b813311463cfc75d85dd1d9e1d5c1748781073200d4771881d1db63b7439287e3125611120d8c3e903aa06720a0c1b10ac5016e7978b2b166e2cfc598806f1d62375c6a38713100a0ff438b88b30dc236b46ca816f076a0e7c6ad80431dde13c40d58f8d1ec239dc29b8413028209ac66c81f304ca1e3439d873d0d9a062400081e700b60954047889083e72cc466c826b1e5e2cac59b8b3f00de3ac41cf8d9500863bbc0d58d471f1a3d8430385f30fbe0e8c047821103da22440f2c3a703b9050673b808100de0b0c1c18eef09e20fa405b81d50282067472f81331cd23cfc73f88a302f905be6ad8d47093e1cb206acdad1bae3bbc5988d470e262cac0d58b371f1a2cfc7b08b29198614643ef85e50dce16dc3fc893f07e6186c3298d5b0dc21c5c1d6849f1166010c05783b502de056c06a86b30e7a00044348cd904f606fc73b8f2f03dd05be59485e5127e1f7c30d85b70ca6087431783110ff22cfc59b8383166213c4595816f12ba2adc51c883d0c2619744cd8441000a178c38e83dd078213043c6860707d20674290818d03ca202c156831682df375c6a3871319860fcc38b88b316521fe43708b2b0356356c24f80af076a2cfc59885e5127e1f7c30d85b70ca6010c1d686e71b5a3bbc59b8f8d1ec23cbc0b7860719b2098c0df80011cd61a5c0f6416f9e5e2ca42f287df0b6e087431783110ff22cdc5988b2b07d207cc00f816e83e7375c6a3871319860fcc38b88b316521fe43708b2b0356356c24f80af076a179449f87df0c362cdc23e86e71b5a2cfc7778f8d1ec2397c73486970fb606e43a48e77032507be29b81ed87063b1c2418f3f04aa1c14142815c83273bbc7638e7f114606a476985dd0eae1cbc0c98f33073200d440e8cd9037d07560d381d483cf0e0c33987b882873b1c34688130cce3b9c3d68f3f0eae21040a141dd8876105a0b4c38309e209240b483a70f710766048879503ed0756196846483a3259c20241bb8bba06a476941b99d8e16e42d38ed3075e3ac407241b5856a0a1a0d4c29d0855068e23e84be831f1f9c402858f0f61029e79f8ec71cd2104c73f8ed30b721d240c788a30272029c1f7419f87be11e20cccb3f0a12133c3eb419588f206320c9c6cf0a2a0baa0c7cf3f1d8e3aec2ee8ecf0eae1cbc166835507323d447a98ee313ce10dc204417d9d8e3b4c2dc87491d621eac59c417b81220ca418c40338706121412a803280df19cc3b280430bfe01ba0b7c2ed101606320b6c04b08c608bc40c41698706092412287b8828319cc1c18563028202c40fc86230492093c0c68057032505061c185ff0392093c0a08622803f092400f415d84aa121416085330c6905460e88152828f2cf41cd846e81a336d42bd80d111010516053881c82832cc4048889b0f42072c0fb413b9b8606ec6e040a7814a029c2194139802e006405b40c1818205ea09bcb2b0cd62adc07f878d020d045e27383f281fb2ce43c484cd0bc602241a2830481c73e3459c81ed07320b341c940dd8b1a07a437740d9884212b2068c6bd040d023e662849f165221e409b406f8c8a1c62034cb3500960dd411d84d717261da201fc15101620d5a01dc253166d000e2f28002805f11842fc4003966200ec0348b3f00de2cdc015803b0b4a1f7c59e802f007e2cac01c8003018e1dcc11280cf01a21cf43da81cd0002016a037cb3f0fbe00ac59e802f007600fc6a3871319860fcc2c68003127e146459b8b2b03563d842d28e770f4a3cfc3b98dd7044a033c376873d04c636b40f486ff1ab63e341e281cd106222cc24f8ec70f9202bc373861b006214dc66c81bf1cd6218c73f87db08563b4c2dd85dd1dde120c3ab8f2f05d21e0455b8a390c260e644cd88090eb21b5a034c513167d016e2788383165619cc02186450f72060c1248083011a037406c88bc807f1adc3b9403b80561f7c063814e806714ec165400380062cfa018cf511ea60eb44f289e70a89000e2f2815d1672000c3c68b310fd9000e0b785a502ba1cec017873d0f7a2cc4278878d16722cf4015805b070a18cc34187e7165600e40018a390b2200ec51240038dce05bc2d2815d0e7600bc39e87bd166213c459c878d070a18cc3418d470e262cf43f383fd0b1a07a40158b2b007206ac6ad830f1ec23e3473b8b37075e3acc79f87df00b63cbc284850f0ee6375c37080d1047a22cc3e4839f007622142018a3d0276397c3e58031007e2cdc23a83831dde2cac01c83fd1a8e2cc42788b39070a18cc1d78eb3167a016c047888711163a3427d85a90e92000c59b83831dde06ac6ad86331f1a36b45988b39075e3cfc59e84970b0601bc76388c31da6151c77382470eae14cc3c08cd900d20e642838cc303da02bc1dd40038b0a077400180e301fa17543558479042a00cc09c81ee807f045c2cd849f015e03942d4817d00122cf44258b3708ea057459884f116721e341c2863309a61cec01787df00b607742c2849700de08fc415888f060605a419183270626075430281f3007e04d429c83910a7e) (q (ReplayFast.packedGroup 6 0x3e347b08f2f00663cbc6eb8cc3095e358c08b8b290dfe1c5c4598b37000a008c730848d166a13246d68b3f1dde13c435b87dd1f1a3d8476383af02f6005415b84d30f1a02d42c98e77003e336479f86e70f9606f425c82a9015e169c73488410e92023c3ab872f0f023d241cc85cd006a15d44638f59037e00ec6a240339d620e7c73b801f01a61f2c0de825509f63cfc0be8841015e336425c40238d6e2904344886910d61aca00ac2b70db21e1a002c00516722cc45958b37167e01bc5988b3703e22ca459f8b31002a1b0c3fc85590a2a053a00acb3f000a2ce459884f116562cdc00a800516720ebc7638eb31bae351c38983f30e2e22cc37f8b2b0356356c24f80af076a0e7c2d38dad16622cdc59f8005167213c40bd805b08fa3bbc6ad8b290dce17943ef8cc3165606ac6a38f8d1ec2134c3b280310046056c0ab81550bfe06cc0a786db0a2a0c7c001873b04661ef413d86891cee3cbc07585370e92397c734819280472ce47778d5b075e3acc0d58f611d8e39dc29b84131da63b9c3ab82e900460e6c20b841f0065008e79f85c50aea3d647a4802310c633640df40238f4e0aea00acb35056e09c41b28463002a008c36385ff0709016e59485e5015602ea018cb290bca04840184005967e2cc459b838301f22cfc59b8383166213c4595805b01221dc400286730bfe0762002cb2b167e2cdc1c18005166a2cc402d84f102f63ac433f88130e8e1a342648e611bae3bbc6a3871303563e347b08ec71652330c3ef85e507e636b40ec86ff00fe03740638d95076a39a407287ff1b3e0e7c66c8ed31ab636d40dc824d05be3b9c45180350eae050c1cc82e90a2a0b3207ccb3d0a0204bc12a83b10a6619ec0ae405b967e2cdc0028b3516622cac02d80d481a709c41c1801f0592188c16a80d281ab19cc021814080b7001402d408f9d8e06ea03ac36b0a120d6a02dcb290dce17943ef8cc3166e2cd41388e611bae2cc45958b3f00b601d436187f90ab214540a7407596562cfc5988043166e0e0c0478515081e053c0e58074811f2cc459b8f8d1ec2351c38983f30e2e22cc59581ab1ab6127c05786ff091a39a434b87db03721cac6d684c91dde3b1c73b8e7f19b2228c0df81a9103a3b4c01a8d950bba0e64100821880eb031c137826b004a0fa202dcb3508c62ca42db85e50fbe0bb40898237031a012425e880b0d0203e427f403b966a09c410882db05e212f2002cb3f166e0e0c59884f1165600140488771007619cc2ff81d88077001459b8b3f07062cc42788017003a119419d80910ee205ec3a3805b17b62bcc57b8dd71dde351c3898b2b03563e347b08b2919861f7c2f285b7127e0fcc10e86531b5a076437f844d084a01fc0e4855901ba3cbc1da8d5b19b206fc73b81ee800b016c59f8515166e2cc4028805b17b62cfc28a8af315ee375c59b83831dde2cc42788d470e262cac0d58f8d1ec22ca466187df0bca1b9c2db893f07e60c4410e86531b5a1c5c37f84251166010c0a7878d00fe072c2ac83b51ab633640df8e6b0d2e00ec7978ab70c86143400285e300ea15dc0aa88730ae501d61ee83c1098d016e59f8b3707062cc42788b2b00b602443b880750ce617fc0ec407580b62cdc59f8383166213c400e801708ca0cec0bd8eb110261a346eb8eef1a8e1c4c59581ab1f1a3d847638b290b6e1fe449f83f31b5a07646ad86e1089a01fc06e849f1e5e36541da8879073e1f8c2d38e6b0e921a5c369405b96562cdc06a86731bae3bbc5988d470e2615c40d58f8d167e3d8403780431d62365410d85970282397c02d837d0bca17bc2f883c507e61f9c38b8d5b1166127c24680af1cd21a5c03a815b09ca023c55b8a39107a09ec20287bd0f6a198c323874e811f0e7c1f9849f015e36b47978cd9011e22441c0803a80eb3b1c5958b37167e2cc40378eb10ce6010c0a08e5f1a8e1c4c1f98717116606ac3f38d5b093e02bc0728ed30ae2365410d859706fa12341cf81b91cd236b443c81690bc6020416183831dde13c47c68f611cee01d473f81b103be07940bc83c907ca16ba03acf2f07e606ac6ad849f015e1c4c38b88b30ce6010c0a08e5f1cd21a5c0378eb10ae2086c2cb837d091a0e7c6d68eef19b2023c4488485070214ec0ea405b967e2cdc5958b3101aa05a433980430282397c6ca806f1bae3bbc6a387131f1a3d8440286e107fa1c5c459848d00b6056c01c826b02321cec39e87bd0d1228e479781f91cee1f2c7588d5b1b5a06ac73480e500ea170c43c411984d62cac0ad8b3f166e2cc40b485e3008619cc1c184f102de3cbc4ae8a390d1211fc0f9818d024e04640cb818502aa1d2c3d0857307c60f640a884c082df2cac59b8b3f166201bc75886730086050472f8d470e260ff438b88b30356356c24f80af01ca39a434b8dad1b2a21e40b48eef1f1a3d8403a405b96562cdc59f80d5166201bc75888050dc2375c6a3871307fa1c5c45986730086050472f848d073e36b40b484f11d8e05bc02d8e690372039451c8ed31cee39fc0f6878d0e761cf43de80a10d121c540f3818c83db356c59f8b3716562cc40b486730086050472f8d9500de3ac404082c307063bbc27881ab1a8e3e347b0849f10f206c413581df0be6079c2a5405b80b6035201dcec703da0754241827f00ae00ec79f41f99ab6351c24f872c83e7) (ReplayFast.packedGroup 6 0x1f7435b851080a71f7435b8022800f0094003404d80762cdc010800501ba01341108b3f16622574029805f0b8e08f45128a39166a09c402b405f81ba00840298b37009a017c2b18b3480bf25740028a391022289436684f680af2cd4021816d0c89014e33b8b3716620142026c03b166e008406e8b3f16622574029803b166e2ce4026806880a72cd451c859100a600ec5988b390ce619dc1ab80b10405014e2a98a2502b600f459f803b1662008452b871502b6121c029403d816219cc59c83690086134c3a586450cf6078c11880bf007a0c042f180c080a72ce41ab850f0a1219cc1b4804309a6015c029819f0d69015e3a5867b0306078c1ac85fb06fe019a026c0dd167e00ec598802112ba017c2a98057166e09c459c8673147228940ad80990a12143c02640998162080a02fcb37167219dc3c34057966e0adc59c404d8096015a019c95d1462293c4424021800a013459e803b01ba2cfc59b8673090a036459a8a39166204cc03e85ff0b8e00cc073851501c6028401086cb0d9a0bcc59e84ed0d9a08f438a8a0700be026438f808d02e5039e59f8b3d166e2cc401d867300fa17fc276844e806721ac3de844b0cc600ca06ccb3716620364071c03b167e01f4322804281bf09ac27140d98ac62cda04cc6cd08962cf42e7843b081900ce41e8a39156e2cf4019855681130e7c2d4404d96722cdc598803b009901f659e83b104a1019e15f80fd0335015e231847902ea0222026cb3d0ce601f201fc463104500ee06e805712ba2cdc59586b70f1e013451d87dd0cd603fc0028b3f00ce2adc5988137007614543448565019600fc51d86b70fba008a01fcb35063e1cec3da82f3106a266c274823b10320f043f4403b80ce037402b8b3716561adc3c78a3b000a00ec57b8099166a09c434f403b8d12032c4ae8b2b14761adc3ee866b01fe04dc55b803f00761cec3da82f301bd00fe01f8356813325745958a3b0d6e1f7433580ff026e2adc22881f50132124419987b5121e16d40b589d50efe04fc23b844d0e3600fe059803e80cf037402b895d166e2cac35b878f009a28ec3ee8b3f00ce14542b2831f00462cc43c68b39166a08ec40c83c10fd1019e59b8b3906d2195c05980b11662080a02bcb3f01c6145459b8b3d090a2cac51d86b708a21f7459884ed0266019c319896712d212b43548041073a1e2c02b877280cf2cc406e8b3f01c614540338ab7166e2cf42428b2b0d6e1e3c51d866b0fba1944065831f0f6a20d44cd839b01b1038e59f8b3d16622cdc242839b0aae1fcc1ea406796622cfc59e8b3700ce18fc28040679672037459f80e30a2a0da459b8b2b0d6e19ac3ee831f0e7a039c1c1835880af09ac27185ed00ce063402b81b681cf2cac1388565166a026422540e396622cfc59b8357167a02cc31f825105f9037659b86a7167d00d601a842301e5022659c837504760a8c17686dd01120bfa06dcb3d02e609440c140d38e761e7a05dc1391039029e6ad82df037e37046e1813b103a1ebc2194039890a015c29d830704d600e2047c059060d01f659f81eb0bfe1b6a035c64d167d017e36582f30b9d00ee07f8106806b03cc21380fa806710844cd40318016165c6ca825c803f12bc6b181170972044403540059662001459f85130742053c40a828b16721c0c59b4015907611aa002cb37167e0e0c0188b3f166e001400a801f0d6e1f7459880510ffe14543b980cf073a02d44b885630c7100c659e812f090a09545988533067a19ec1d8815c803f2ca400a80050d6e2cfc59884f10ab20de42274015966e005459881f0802b375c6ad80050d6e1f7459b8b3f1ec22cc4278801507060b0c00f8b3f166e001435b87dd1482008c28a8050803f2cd4730845d021609c42b185150a12336405a80410faa09940ec8d6304d61eec38b88b3091a00c43358a3b12ba149423f801f01a616b40c6824f03fa187402f83410f6d00c659f8b3519b21f546b187bb0e2e22cc2b180b10166117428a8e611dde3e3479780d5008e1d2c6a282110fd2141c59c8eb101ce0e7c73480e506ee0b640ee8f3e804b062c17640238a221fd434440159662375c6ad80050fba2cdc59f8f611652330c77783830bca1b9c00a851500462cfc28a8b29166e1b9c66184af1ac6045c38b88b30dfe3bbc27880051ec23b1c162805b16723acc1d7817b0f0e11f472f848d073e169c01282751cee06ac3e584fb1da63b9c3ab82e901c6068c73480af19b212e2012c3af167e14542578f8d1d8e3cbc1c980311e7e39dc06d4023966a3984138840f0f0e0d6c59c8eb10d020bc42db837b061a008c3358a3b12ba2adc3f7814f01721e3408a40239ab612bc6b181170dfe1c5c459848d073e2cfc7c68f2f029e07240e580c704de09ac02c802519b208a425c80e71cd21a5c73b80a6802b2ca459f8b371662356c37385e51bae330c2578d63022e1c5c45986ff1b5a0b0c1c18eef09e2001435b8f8d1ec23b1c0118b351cc213241388075091a010413281d904d6005451d895d08fe39dc00f80d30b5a1f2c0de8255049e03b40c68d9505523cfc09381fd1b3e0bd466c8db502aa1eb46a28e69108206e42c4808f006a01f200ac0050d6e2ca459f8b370bca099413584f1070601040ec8dd7198612bc6b181170dfe1c5c45980231cc2123459a827100ea132437382c31dde)))) (q (q (ReplayFast.packedGroup 6 0x1b9c1b88e691ec23acc59c8dd70c1e36b426e80a71d760464060412f96722cc459e86da825b17943ef851105121cec39e802b0f7a08cc13d41238f2614f2060c1170181019e4ae806682431b344358a248233174c3864117875e134208ac3af0b51044e6618cd9020e0a1a00ccb290bca1f941bd4017802e00642d94111966a21a419f410b843601ca01fc2d5007d03fe1e284ee8093330c07f8b28807f012401f40ff99b203fa083ccc30f9e2ca207fc6e704bd03f6313821c81f70e0417140f9895e1de2073c5db03d1038e33d838306b1009636e80250359030e7b080c281bb20d441c40cf819e0fca06ccf61091d03561028024819301a406440c18eae232417485cb03010236797808d0d36123c02f80c104d1033e33a8798819b017c13440c980be0a42050c0bd0cea0282061c06f1eb20a44247805e81830edc05fc5cb01320e0479f40bb9e66023204fc6810779026639785c8811b1cbc7a540839daa3ba203fced30b7101ce2b885968017002c2cb406f9f1a1262034cf8d0b15017e7c6857c80af0644594403980722cb2029c0cf1665013602f8b32809705fc59c40478fae2cfa022c307165900f62448b28806b048c599402382ee2cda010c3f30af5004e59f80051662011428a85090a1e2cdc278838300d2008c5988057008a14542898b370706375c7b080351e7e3e3477780211e5e014c5958d47007a36b40d5804301aa01bc33987130e2e397c75886ff1166365473b848d0f96367c1cf8db5009a004c026802100462cc402b80450a2a144c59b8053165601bc75880050b8e07d401e8dd71a8e1c4c37f80d51cbe1c5c459848d073e08f43398e770f96010c0d58f61006a3cfc7c68eef1e5e03dc13f834f0cf617fc04682db08fa13ec16c88a31cfe39a40578047093d004e03980130162072c0468083052a0b6c23e80cd09f633a416c8cd91146012c25840739cbe39dc3e58dad070613c46eb85131ec2143c2848515000a13147778f2f0e96060c2b9824f04560b24039881301221eb41908e6901ca01542d481f70e921e340c78d5b093e21e43f184dd1d760b6476a881b028a0eb2039cf2f05b611f427d82d9114639fc73487ad0e5603b403982e10d5901a659a836d01aa1d841388b2b016202cc05a86b7008209bc3a58265025a0d0413584e3064a132c0fd8315004a0b22026c0050046015c0228dad0a2a144c029803d1662008459b8b2b1b2a367c6da806f1d62375c6a387130dfe035472f8717116612341cf8e7703563d8401a8f3f1f1a13147778f2f014a074c056851f03861eb473480e50b521d2402687e319b2012a026ce5f1e5e137475d82d91daa206c05d8210809721e40da8507198a1fe46ad40479ab6295c39c839c808b2cc40288b36806b015c598839b0332027c2878b37082e011c59580430ce6012c01080231662015c002809f0a2a144c59b81990736105c0238b2b00de3ac46ca803d1bae351c389821b0b2a035472f8d9f096e22cc246839f0b8e2cd40fa823d0ce6010c0d5850f083a00d47b08f8d098a3bbc797878d094a072c03f8213031e013433d87551cd203946ad8cc5079a0f5c2d48cd90c1e05c43a484dd008a3aec0768ed510360b7c6d6404b8b260f4403482af0c8a02140c140478836144c28a84ed07361adc020804b00a62cd402382710131014e5208052813f2cc40288b3681332cd4099841907960f4421d84a909c60b44302406996560f2c1e9843b01de0114405817105ba126a02bcb3103e22cda01ecd4707e500ee3ef873b0525008e010803b00462ce459a87fb007a2cac35b8b3100ae3cfc6d68d951a8a1c4c10d87dd01923d841b4817f0476042c7308eb31dde3cbc6eb805f1f1a2cdc02382710992084466c80bd03d2367c4598db5091a0e7c73b87cb09f61a7475d88410f5a23343ac820b0952100c07f403d966a08ec26984d708c600f2011cb37167200ec0118b2b00de2cc2011c7dd0d6e29045988057167a209c011405789a60e6c025404d966217943ef838b0a45012e0208522807b1b2413b403b8cee2ce401d8357166d00ee33b80b10166080c5984021809a00ec59f8b3100422cdc01e87f9166a09c402b804a807b008459a8b3704e219dc34f4021800a037401d8b31004200f402687df147207d410f8b370ce6171c11e80230cee0d5c0588202807b2cdc59c803b00d2013404f809901ba2cfc59b8b3100421f7c01d8a3900a6008c0ad803c813f027c07b8b39166e0da41c18358813f037404f802112ba026459a8a39144a00ec0ad8553166e2cfc05f8b31007902fe59b8b3906d22cc405f803b166e008406e809f166a164404c895d1472289438a815b0aa62cfc339827f0bfe2ce402184d30cf61ad404683df0472065205fc38306b1027e026809f16720da459f80c31089027e59b8b3906d21d8204ccb390cee0da459b8657016200ec3398b310405013600280dd0042013404c80bf013e2cfc01d8b3101ee015c0108b37013202fc00280dd009a027c2b18b3480972cd4025836d0ce6010c023816d0ad61edc23183590bfe060c167829905660ac4046818d0bc60f641f383c7024e054c26081d7032d027e55b895d147207d441e886b0f6a156c04f86630d961d3c323859e817f2cdc02680f70cee1a7a050c26d1155026659f803b16622ce40378b3680cf295c3618a2a80bf) (q (ReplayFast.packedGroup 6 0x2ccc3ff85e50d861f7c0638773029d04b659487eb06f504965988b2d03e22cda066c3ed10ca048c08b80cc82470ebc044404789d6113c023878d0a59044643285c509a20442066c7490eae033208ac757023203ee46485cb00de09a402f80eb01f503363f8809900d301a407580cc822301bc3ab82910fe203ac02f410d86e2183c735824c804b00740938024819f12bc06780f881b33d6c06c40699eb201a2075cf5901b1039e735869680df3d84037407f88d201fa070c2a90b51036e23485a88183043475e40b991463af2054c589166d02860918b32812b03ac02240738c6201ca047c12d166501960328b3480b7016c594408d96722adc3124087808a2ca449f840680fb35b46b781c1038d01ce374852e80cb09f4363405796561fac02b405b8aaa192a02cc0a101f1015e35d8750808b011459b404984d6179406340458092011459781111665012659f804900b214545978b290f1a140c0228b3300ae012459f8b31039607245948b3500b2145459787df0f1a02a402d81f50245016e5968b3d011e036a02ccb2916660124597878d00b21b0c285405996522cd45998057167e2cb403d8045165e016c59e80491662072c0e4867b030e14643ef85b7127e1e342f28035069a171c0468009078a02e441b890b10920e941ed812f0a82025444488a910ea016439f888480b701245948b33165e1e3402d86c30a15016e59f839b00922cc40e481cb16522cd45998057165e1f7c02285b7127e1e3459684850266016c2f28615044a09ac0a186b101ce016405c808d01b5015e5978b33000a2cb459480490f1a1b0c285404596522cbc0328049008a16943c68502808b019459780490f1a1694022804d1655011659681ab165201243c68b33165e1f7c03285a5166202a466184af1ab6033c2c680731cbe375c1be8b3502763d847598b3919b2041c373805b0bca17dc02680af01c208946d68d471dde39a4072848d100606fc1cf84dd022a3aec08b875705d2011459f80c91e7e015c0248b2f165a1e346ca804d1a8e06ac2088e770181015e7978057010d01165968b3d008a016459f807d0bfd0326596804500b217fc0f540a98bca181a032cb3300ca1b0c5948b2f0fbe01243c6829280cb2ccc597804916522cfc0548b310396072433d85e5038a0192054ccc3095e2cb46ad80cf0b1a01cc72f8dd706fa06ac5948b35166604ec5978b39167e3bbc3ef8f611d6601243c68cd9020e1b9c02d85e5006a03840578b311b5a08942468e6901ca072c1358803073e04546ca811302862cf479f80a9166a01245978b3902762ca45998b2d167e2cc43ef878d0bca089413581431e7e36b46ca81131d66330c2578d5b019e16340398e5f1bae0df466c86e7020e0384246839f035602bc07281151006072c5c08e69006a3bbc7b08e7709a602543218157026e0fa409f87e309ba3aec08b875705d204e408c82df103a351c7458e8d0b7e15bc35b866b0ec61984456812508e22bcc3c240a99e5e134c02b87490b8a025406481571eb21fc43ab81171d7612cc3f1813f015204dc11c844482872cb402280590bfe07aa0a0c7e31b2a044a09fcb2d1b82082c0e781a7033904ee59f85131672205459841399192172c09c80c980de123c06485a50199044e6ad8b2d16521b9c08941399eb203ea024c049167d00860108db4820b02440ee40fd83562caa03bc0fd165101260248515029e2cc2032cb290fbe2cd42cd8b2b00ee019408241378aba2ca2097cb39165216dc49f87df0d260be427f8441074a0c741a38849106e0f6c41788a70a81044659a8b29165615843ef893f0a320fdc088406796720d0c03340fd8b6203f2024c049166d04b63ef85eb0d9a08cc015877281cf2ce417c81a108c20d1a024cb29166a2cbc59980490a32039c3ef812d03ea1ed4091412d965e2cd40248b2916622ccc28c80e70fbe24fc2db8b3d09da0e6c26084db09a604b459a8b29165e01245998519117222d411e86b2825b10bc41887b50c2a0bea088cb351656158403b8a4102220622091c5c7047a1442073c005165a1b0c1c4408d83ea146459487df127e16dc30a805b042e156a033c82f0a5501260248b39029901260248b3280cb1ef42d5851a80932ce45978b350092001459684d30b262cf43f386330fd22cc2024cb39166a019459c8b29166a2cbc3ef8049165601dc2b086b714822cc436d8b3d00061a2411988690f7a1ed414682410b560a3c0914065965a2cc436d8b3d0fce18cc3f44049965e2cc409680e7165e019c5988eb31cbe330c2578d950216086c36186b707fa07a42398d5b1a8e127c0d58065091a0e7c5948b3516721b6c777805b0dce3cfc7978f611bae1cb46d68e6901ca04543a48cd90c1e137475d81170eae02343f88f330b960464037804904d204ec409805f0c7a1cca073cb2900122cd402d85e516721b6c00182331e7e06ac2578d9502161f7c7598e5f1bae2014359828906fa356c43489710fee033c073868300ae367c4598eef1cee351c2b6848d093e20041cf80e5022a3364060412d9672134c2c98b3c80cf2cd45948b2f025a2ca459a812f1dde1b9c72f8cc3095e3654085821b1472019c6ad80cf03d211cc73b8411166206ac59c8eb3165e1adc6a3849f00ca12341cf813716721b6a09bcf3f19b20dc407281150183397c6618d5b1652) (ReplayFast.packedGroup 6 0x18b43138353100a04940048b3104ca20341358007024a184c4ae8b29156e10d404b88d911a6250c334899b14621c0403c805a800f012c04580d50bc60fa427081ff02ce001a02dc7a90ee9013e022823b024a1b6c1cd87a302c60ffc2ff4047966e00543c38044807b3654086403996521f7c0438094806708842ad402b92ba2adc2e384c30399006666184af16521b9c02c8717116614dc27d83ed1d66219c1628034802f2cb45998b29008a005459b85e5100a16943c3401596522ccc3ef80190d9a17ac019877304d616944068cc3095e00ac6eb8b390a3239841be8045166e09c42648123024a13147588eef19b21b9c00486c10fee01645968d5b0e2e041c459801f091a039404480151e5e1d240238eb102462ce42628cc3095e00ac6eb8b3300321464730837d19b22ca437380590e2e22cc24685eb006616943608d5b165a041c00f80e501123bbc00a8f2f0e922cdc02282710fbe1b343b987f7024a0024135880d099200e449c8943002d00e67588123167213146618b330a32398459486e70fbe17ac0278045099204942db803d07860eb401c40479656016c49c8943002f0a5c73b869110ca13443ab809900de09a402f80eb07061fc400b8f3e802b3bbc6eb8b37008a09c400c8b3300661694287850916521f7c36685eb0ee633643608cc31ab62cb43738107003e3ac40918b39098a12bc01585191cc20df402c8717116612340728089166220342648dad00ae005434080ed008e09ac59884ed02660e6c06f852301aa0f8c41f40479e7e39dc348886509a21d5c2de80fb0e1e174c0a088c6802b2ce4091804717e6005201cc4af00560df402c87171166123407280890e92356c5968dad1662351c01a854d10ca13443ab809900de09a402f80eb0fe202ec79f870f0072174c1058d9505bd013e5948551088500ce59c8045166e00cc3408138806700cc5998b3900322ca40d78045166e2cc42db803d1656010c0a781cb04dd00ce599801916521b345988b2d0ab2053a00acb39156e04940918b3300122ca42f586cd0b6e1f7c27f84350d260f0c00a846b0882032c309898900661a24579810f0d49011e09281231666002459485eb0d9a2ce42db84ff086a10c443d80cb121a1a240198af30d4900be595812512e22adc0808a3b0cd60372015cd95021500660228b3704e213240918b33024a2ce42628b290b6e3ac46eb8eef0fbe330c2578cd90dce17942e380590e2e1bfc459802b0b4a20145968d5b020e007c1da802f039a398407280891cee1a4443284d10eae0ba400c8dd7198612bc66c8b290dce016438b88b31d622ccc2f2802b0b4a20145968d5b020e007c0918b390b8e04943ef802f039a398407284c5008a2cdc2648b3104e20f1417981891cee1a4443284d10dfe0ed40448eef0eae0ba40048dad0b6e2adc04688350d02250c393890f028a3bbc5958d47035612f40df88c70ba61c3c07d8f3f073604140f040199e5e036438785d3118e0e0c01a86b7008200643b9826b002e3cfc3f880bf00de09a402f80eb07ea0eb416a82f1072a04243a14017966204cc1cd8017094e077201acdad00cd00be051873b014100ae6eb8cc3095e336459486e700b21c5c45986ff024a2ccc59c81230b8e17940048045166e13246d68b31098a3ac477787df024e01b479780470146120439d80a10b0e08945798d5b005604bc0838e61091a007c01a80e501121d2473b869110ca13443ab813f0e1e174c47b802f1b2a2cac6a381ab014d011e0368f2f024e011459b84c91bae330c2578cd916521b9c02c871711661bfc5998b390246171c2f28125001209c46d68b31098a16dc7588eef0fbe0bcc0e68e61091a013c1c1814f029a04e403a878d018e18a4313862d0c560d841b98d950ffe0eb402382fb0226195479f882f0c76076c07286ad01121f8c3a4854d0221019e5958d47035606fa017cb33024a120459485e5024616dc3ef8019005e03d479f80ad0fe20eb406140359986375c66c8b290dce2ccc39d8b390246171c05185871ab6041c00f84af00b21c5c45986ff024a002424085e50fbe0284579812f1cc2123401a8f2f008a2cdc13884c91b5a2cc426285b71d623bbc73b87cb09f602243a4869110ca13443ab813f0e1e174c463804f0706053409c80750c5a0d841b98d9500ce044c0ed88ce803f01646d68b31003e03f4057406d96522ccc59c806d1672011459b8b330246171c179808d0d0204e20a2ca3b0cd610a44cd412796522ccc5988b2d0d8615640a7402f873600ba046cb290bca2ce42db87df024a2adc04686d50289005659c8ab70029048e59f8b33000a2cb43618b29024616941c44123966600145968b31165213c43618559089d018e17680d50956018a06acb3105da049c06a81fa8233330c25780590e2e22cc32786ff091a3acc022823b1b5a049434888650246054406681170e9202943ab83f501b21b143af811882a33acc2698b31019a0b6c04884f10d0e07da07dc0fb02a104762a6811c82a33cbc06c407f81b61e6c03f414d808a09c41a885e7027101a679f87f100d1030e05f80c281b302ec05f806f01b209a209fcf2f027d03b625e88cd0de203b20a2cb2902be1f320a1c173066104fe05d80bf00de0a4406cc05f01d603641c08f3f0d1504ee23d8bb704ad04e6138875a824b2cbc0928b311652))) (q (ReplayFast.packedGroup 6 0x8c0194031965e2ccc3618b3700262cc452b803101ee0a1413f80610b4a139439c8971073900c65978b330d862cdc009800700621a7c4b989710b4a0e7201cc051166d00d60048b2e8063001c34f85a50fce2cca015c7e30055009e59b82550706051c013843a805f2cb40048b2e805b3cbc1c08032804b00246ac8030803f0e04012400f80122cb43578b33002629040078b310db61e34026400f967a1f9c34486bf02920e72006cb31001a2cfc59c8b33165e002459686c3005a169400f800f166e20142f780ff167a1b6c0f585fe801f2cbc004802d0b4a2cb404d8b330d8602741ce400d9672001c059800f001a0da40718b36805b2cdc59c800706d2195c05880b304062cc200fc013165d000e00f8002805700ac59b402981020012012c7f10b8a01bc075805f005d002e6ca8b2f00123564005401d9b2a2cbc0048d5904b9004e01680028013000c0098b32800b2cbc001cb371666001459485e500062012002c007167e144c0228b2d000a001c59f87b30089001659c82e50741000e5998b290bca001c0228273004a115c0148a1f006a000c5968b39000a2ca400e850b0eba0e52001cb290fbe00a40228007004a115c2d28b3f04e60564001800905e20e341ad40358b4a01141c18776803b2ca43ef85b100762ce405680a5015600145948627003a10b41794029966600a401c8035165900e659f8025000e01ea014c007143e283450a8029167200942d28b3f008a09cc1d08455166600e45988007074216945948461023e1f0c39a83bf025100e6003804504e616940128b3f0742115450f8b2d16522ccc3ef8b310342285423082930e6a0efc06b4035800a2ca42f281028053001c59f87b3008900962d28025165216c459587eb0c4e0532012c007143e287450a89ff004a001c50f89ff16522cac3f58b3f008a046c28e860b08be153a012cb3916522cac3f58005024a00d459680250e16142c20a8b3303421cec01487b4806b001c0b08b328013001459480ab001100ce04484d10e921d5c2e287f100de03ac02f802f85221694134401f9666004c6ac8d4719b2141c2cc8b2b165a375c00f402d966a2cdc01685a508b9007e6d6801e805b2ccc0098b2d166a1b0c1b780b50ac5005e43c80168057219c08e882110c900a61798438803f059400f867910b1009659686af14ae04ea010c4d1102e020a00fccd9017a034200ecb39000a2ca422086fb05f201ca002c005167d005e3f1811c800b001c1d08b2f1666001459680070a26005a005c25d0015006606785da802f2ca43ef86490d860a4a00ac0711001001e0038b2e801302941b34007967e2ccc59485e5002a005c02384d31666001c59586b700122ccc594808f00720062004cb290dce330c0038d451b5a33640108b2b1662375c3e8813d095e0fcc38b88b3008e39dc29b804516661adc2d28b37099220146ad80150fbe203436d8f3f0a12143c00b8eef1cc200240128b33002a2cc400b80470b4a143c284800702462cac35b8b29166e002479786e7198635146d68cd90042375c3e8813d095e0fcc38b88b31cc2193c37f83b5008a09c426487df101a3bbc262812d1cee1a441f680db0e921fa400e8633003e00a2012c6911e5e0fb408c401f841a16b200ecb290dce330c0038d451b5a33640108b2b1662375c3e8813d095e0fcc38b88b31cc2193c022812516661adc02385a5166e132473b869107da005400b850f0a12002479788051ab61f7c40686db1e7e3bbc1fa85c500de09a46ca805f022603ac31b87f1118e1d5c0608116801301141388b290fbe2cac35b880d04760d9402b866b14761e3c2ef80f108be0f841e781e5046a15ac27082d5004a06340e9802f0095001e0228b3704e200541b2803f0992005c0d584d30476011c59985a51b5a2cc46eb8eef02462ca43ef8125198612bc66c86e7100a01646ad87170dfe041c00f88b3076a001c797801d011e00e409b800904160fd479f80190d961adc6a3803501ce13dc759803d019900765998123002a011c59b80071e5e375c66184af19b22ca437380590e2e22cc37f85a5100a356c0838017003e0ed4022827106ca00fc2648b310086118c11d8eef0fbe04947308065034a0a84327804f0c523cfc13383f5003a1adc01a88c70a9a03041f680db022e1d243ab85c51e5e013c034401d89a6011411d85090a1e16941b28b290fbe0994406826b00c6007415b826f005a13d200cc5a5024a2ca41f885d8800f375c66184af19b22ca437380590e2e22cc37f8b33008e16944028d5b020e005c00f83b5008a2cdc138801506ca00fc26481ab09a608ec6d68b311dde048c3ef8125000e28e403b808f026e39dc133820b0c2614dc00c802b01c23acc01986b71a8e00d44338865022e1d5c2de80091e7e04546ca80a8806707442ec400796662ca43ef8123008e16946eb8cc3095e336437380590e2e22cc37f88051ab6041c00b801f076a011459b8271002a0d9401f84c908c608ec284850f16623bbc73081a50542178432786270c520b5c22f82671cee1a441f680db000e1adc1cb8035118e030408b87570b7a012436686cb024a184c4ae8ab7086a025c01988d90cd228044cd40499d66022c08a83e91e7e012436d400996521f7c36d80490191001e594804506ca09c42f0845f0476118c15082d70fbe0694314862f0c56) (q (ReplayFast.packedGroup 5 0x1c59b800104e200d459b8005000200245968805016a158a000cb311cee001c599803d167a00441cd8381001e3cbc7a08e5f166e3bbc0008dd7000a13b40958b2f1b2a007400580b706fa1684006843b07d6063411184870e4a04d400988b300062ccc0038001007a004459b812b001a063459e839b001e031403586db1656169402040039d6200cc02885a5001235645968dd716661ffc1b7838907f633142bc860d01f2082c6758cd900061eb425c84f900e1004e00480f903d100360038b33166a00f459e8b2f00122cb40028b370ffe13b41cd800f000209540cc80510b4a143c1328389016a17c42f7800d1a8a351c52087dd009a010402987b506821f4c3de814b09b60d7424383f9004e175c07783490cf603a404981e10c81003673b8e5f1bae001c599803d167a004400e8b2f001235643628b2d095e1e640f488b30f96001459b800f0b4a0e24662812b003603cc005837d000202dc2d08d951e5e3d04777800d093e0054348803b07da1d2400f8757004202e4021881c80232cd40028b2f166200442d2803880232ccc0038009165a1b0c01e8b3d09d60744008839b00122cb4361840b026a034c1ce40119666001c0048b2d0d86074427289690739003e361802e800f144c00286a1166d000659f80311e822cf40008d450e262cac35b868d0736375c7778b311b5a13b45978d95003a002400988130f2e2cb46ac87c5116613e437f86550f5a0ed400385a5001e01042918e77093e3ac401f802310f200ac0164007966200e40034001965e2cfc01e8b3d001235640008b2d0d86006400880f903d200946eb88b305721ffc0148f411dde204c59b868d000e2cc46d680910072090c0228d950b4a143c3688eb1065e0cdc32a804d00fa158c3d68d471cbe0ed4072849f002e00b2000cb3f001a001c3c68b2f0012004c59b873b165a00f459886c3167a00dc121814f0b26226415e85a509b604c41c18091073a1bf40f0867b000220c445a809f052900460088013165d00d600385a50d3d004659f8b37002225a44b38633007a2cf427580470b4a00d43c684c1007e2cba01ac709006a2cb2023c633000e1a7c13f82850c022cc2008c03d1472001c02385a5118222142438b370d3e09fc1428011109e191404285ff1661004659e80110766050c02e843c808f28e4090803d167a00d459686c303a2197c59b83830cce2cbc361800d0ab61ed41cd82ef0f3d00de01b8055008b13ac12a83830641007e797801e80873364307403f80122cb4361836f0be22cdc01e83d503a2088c1ce87b50e4500c60188b2d00122cba01ec031165a0024597403b87da01fa019c69110ca) (ReplayFast.packedGroup 0 0xb3f165e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080004004000004000008000000000000020088400000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080004004000004000008000000000000020088400000410000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080004004000004000008000000000000020088400000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 82, 87, 91, 101, 159, 182, 206, 218, 235, 242] 0x4080004004000004000008000000000000020088400000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)

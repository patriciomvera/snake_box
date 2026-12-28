import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e639c718a3)) (.fork (leaf 0xda1ac3282d) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbbd702de)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023e47a8b9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12c828)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x142854))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd9dac248)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xda19426845)) (.fork (leaf 0x1ba2844e81d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1338b6)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61d439833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcad8e240)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1005f93f0)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1458da))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x17e2ec578ab)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1368bc)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc357f2fc)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4e01c)) (.fork (leaf 0x1a626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfb5ef25c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c4768d1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145683504))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xdf5b736c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110e1a432)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3ac718ab)) (.fork (leaf 0xea1cc32855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd259d338)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xee15c1b817)) (.fork (leaf 0x1722844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106605262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xeb5cf252)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11de34270)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 3 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1b42682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbfd782ee)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16224446889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12d8aa)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021e43a869) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c4b88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea19422825) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239464869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xced96242)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x19222424809)) (.fork (leaf 0x114197) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3545a875)) (.fork (leaf 0x15224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc8250)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x1d239c728e3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1378be)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021c434851) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758723e)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x6d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f8ae)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021f43d875) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12789e)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c4e89b)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x113e2043e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x108175) (leaf 0x141852))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762744d88b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10960b414)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10e18d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xeedd63aa)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6d66234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x121e3c272)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea39471865)) (.fork (leaf 0xe21b42682d) (leaf 0x13b846))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbdd742e6)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x110a1f)) (.fork (leaf 0x12223c46889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xf4de2258)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc2b837) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdbdb024a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10d613266)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x121892)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1025fd260)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe65c5388)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac678cb)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x117e2826c)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c43786d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f80e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x5b036)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfc5f13e0)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe05b9370)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3545a895)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x111e1c436)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd45a1246)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe619431823) (leaf 0x132834)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2744688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xed5d3254)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb4d62234)) (leaf 0x1111a5)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x11fe38270)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 17 1 2 (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11e80c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5)) (.fork (leaf 0x340580a012223846010) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e434839) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12681c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1cc32863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10fe18268)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1181e9)) (.fork (leaf 0xf21d439865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xd0d9a244)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0xde13c1780f)) (.fork (leaf 0x1722644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe95cb252)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11be3026e)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61d439863) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120810)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44a815) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xff5f725e)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021f43a83d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da394568a5)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x114e22442)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21dc39837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xd7da8248)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee1cc1b833)) (.fork (leaf 0x17626c4581b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10a60d418)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1141f7)) (.fork (leaf 0x19e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf0dda256)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb8d6a236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13a844)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b43584d) (leaf 0x126645274))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbcd722e2)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xf3de0258)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee1cc33837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12589a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10ce12266)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc31833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd613425843) (leaf 0xcbd9031e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x12620c09803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1308b0)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be35c678c7)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11762726c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4581300)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5702e)) (.fork (leaf 0x16a2644a893) (leaf 0x14c868))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfbdf025c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1ec3585b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104151) (leaf 0xdfdb836e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11161b434)) (leaf 0x1ee35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf21d432855) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x123816)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd619431823) (leaf 0x107607262)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12a8a4)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x11a804)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11ee36270)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da39452865)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc0d7a2f2)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1a228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf7de825a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3ac678af)) (.fork (leaf 0x1021e43a839) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdd5b324a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213425845) (leaf 0x122814)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x13225c4a889) (leaf 0x150870))) (.fork (.fork (leaf 0x10218428821) (leaf 0x103e00260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1111f5)) (.fork (leaf 0x15226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x129822)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac738e3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee39c63867)) (.fork (leaf 0xf61dc3a873) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc7d8830e)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x79072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfedf625e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021f43d83d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17e2ec4f89b)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x114621440)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf21dc39867) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x124818)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x109e0c416)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1101f7)) (.fork (leaf 0x11218d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12b8a6)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x122e3e272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3a4728c5)) (.fork (leaf 0xda1942682d) (leaf 0x128649276))) (.fork (.fork (leaf 0x107145) (leaf 0x11d88a)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023f4768dd)) (.fork (leaf 0x1a224447889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xf5de4258)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c4d897) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1e23a472869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xcdd94242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1322240c809)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x102dfe260)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3cc6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x118e2a26c)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1d239c53867)) (.fork (leaf 0x1021c437851) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc658523e)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x6604c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfcdf23e2)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10317b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe0dba372)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x11361f26a)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d632c5586b)) (.fork (leaf 0x102175) (leaf 0x13be70280))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd55a3246)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e2744d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x108e0a264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d5254)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xb5d64234)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1398c2)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc2d7e23c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12e8ac)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x114a27)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdedb624c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x2023c440871)) (.fork (leaf 0x1be27c4d88f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110619430)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3ac658ab)) (.fork (leaf 0xfa1d439865) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd1d9c244)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xba1540e815)) (.fork (leaf 0x1422644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x105e04262)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13623445883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x138840)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc9d8c240)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4c897) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf825e)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c5b8a7)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x115623444)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd8daa248)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e895) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10ae0e41a)) (leaf 0x10d1d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15e27c4788b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf1ddc256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb9d6c236)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x124e42274)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac718c3)) (.fork (leaf 0xda1ac2682d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023e4748b9)) (.fork (leaf 0x19e27c4780f) (leaf 0x14a864))) (.fork (.fork (leaf 0x109159) (leaf 0x12c8a8)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xee1cc33857) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12581a)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xea1942a845)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10c611266)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61ec3b873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcb58f240)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x11620c05803)) (.fork (leaf 0x16e27c4b893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x130830)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1288a0)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3946a8c5)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x116e2626c)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(pinD h 19 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc3d802fe)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x4f01e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfb5ef3dc)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c4768b1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x102151) (leaf 0xdfdb824c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b268)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd2d9e33a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106e06262)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19626c45883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a824)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xb355f2bc)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11e635270)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da39462865)) (.fork (leaf 0x1da1b42682d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc05792f0)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf75e725a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e43a859) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdcdb2362)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2844f897) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcf597242)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0b40e80d)) (.fork (leaf 0x115197) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x19224444809) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac728e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11a62d26e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de39c53867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc758730c)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x72064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfe5f525e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe25bd24e)) (leaf 0x1141b9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2ec4e89b)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11462126a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10a175) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1762744d81b) (leaf 0x153876))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x109e0c264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x10f18d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b826)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x11b806)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12263d272)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca38c52865)) (.fork (leaf 0xfa1b43282d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x103145) (leaf 0x11d80a)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f47a8ed)) (.fork (leaf 0x14224447889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xf55e3258)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23bc758cf)) (.fork (leaf 0xee19c2b837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xa213c2684b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10d613424)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1d239c54869)) (.fork (leaf 0x1e61cc31833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcd593242)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4b817) (leaf 0x14f86e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1025fd3f8)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe6dc6250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11862926c)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c437869) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11f88e)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5d03a)) (.fork (leaf 0x1aa2744a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xfcdf225c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c69873)) (.fork (leaf 0x102a03) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe0dba24c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13583a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d638c5586b)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1328b4)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeddd4254)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb5563234)) (leaf 0x1131a5)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x139842)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11e88c)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x85)) (.fork (leaf 0x12e25449883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf95eb25a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021e42c839) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12689c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xee1cc33863)) (.fork (leaf 0x1be27c4d897) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619268)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3b4758ab)) (.fork (leaf 0xf21d439855) (leaf 0x140850))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd159b244)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x420740c815)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x105603262)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23dc798b7)) (.fork (leaf 0x11e23445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xb155b2b4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11c63126e)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61d439833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x120890)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xff5f73ec)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11562326a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf21dc33857) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd85a9248)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744d895) (leaf 0x154878))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10ae0e264)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf15db256)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x13a8c4)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 7 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xbd5732e4)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x10ea1b)) (.fork (leaf 0x11318f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xf45e1258)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1181ed)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdb5af24a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10ce12422)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec39863) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121812)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x101dfc260)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x18622c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe65c5250)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de39c678c7)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11762744c)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x108a0f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc4d82302)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5a034)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfbdf03de)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61cc3585b) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b924c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1d432855) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x123896)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1422741081d)) (.fork (leaf 0x13e2744d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10760740c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13a2444688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xb4561234)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11f637270)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21bc2782f) (leaf 0x13c848))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc157b2f4)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a22c448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf85e925a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e434859) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdd5b3364)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd219c32863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1161e9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13866927e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x122894)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x1422644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11b62f26e)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc8589310)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744a815) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfedf63ea)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021f43a86d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe37a)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2d4568a5)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x114e2226a)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21dc39857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x124898)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea19431825) (leaf 0x10a60d264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x112a23)) (.fork (leaf 0x11718d) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf05d9256)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb8569236)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12363f272)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(conC h 8 (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1da1b43284d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x109145) (leaf 0xbf57723a)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f4768bd)) (.fork (leaf 0x14224446889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12d82a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x106a0b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4d88f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xce595242)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x15222414809)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x102dfe3fa)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3945a875)) (.fork (leaf 0x13224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe75c738c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1ee3cc6b8d3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13783e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c436851) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc6d8623e)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12f82e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12781e)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee35c5b897)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x113e2026a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x103175) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd5da4246)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xde19c17827)) (.fork (leaf 0x1762744d893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10960b264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee5d53a8)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xb6565234)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12163b272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 10 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f23c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x87)) (.fork (leaf 0x1a625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfadee25c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdf5b724c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x2023e440879)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b3))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a268)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1d439855) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd1d9c336)) (leaf 0x3603c0600b115c2b054030))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13a2540e815)) (.fork (leaf 0x1722644a889) (leaf 0x151872))) (.fork (.fork (leaf 0xce19431823) (leaf 0x105e04406)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19623445883) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeadce252)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1388c0)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 9 5 (by decide))⟩,(low h 88 [87, 86, 84, 96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61d439863) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xca58d240)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xffdf83ee)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13683c)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfe1dc39857) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd95ab248)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba15426845)) (.fork (leaf 0x1422744681d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x133836)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19e27c4788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf25dd256)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xba56d236)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x125643274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x248a18fcc7d1925079e67581e719d90c066bb8300860f0c4c49843058d1e24a2181c71503810b7e16f8d8086030b7c6bf42ff907a20ec4a042fd91be235c4a042fb8d2a1a3a17cc8df0dce245a17bc5670a450b962ee81c085c70c5449842e19a4a0f5c69342df9af607ac6be42dd91c625020bec17d124904ee09d814103810b3e46c88e112810b3638c874e85932e540e18b96858f0f1c4c483c8858b07ac24e424188a224d211dc241047606aa161c539125d01e603c88c1125d0af608a83c082ef05dc49242bb8ea6271c3ab42b98ffe20040dd42b78e6e223c3a742b58b122482159c48508990abe3d582ae856324c41968314855f1ebc0e042ad8b16248203cc0790cd90aae4948489011e06c2154c70b107e206a153c76d0ee206ea0b6c92f0f1e05b43c942a5850e0a340df42a39b3a36b2102c20517ed0a861028bf4853708145f94293840a2fc2148c20517dd07d60fa8b0c851707d4585428983ea2c22141c1f5160d09f60fa8b048233046457f427982322bf213bc11915f509d608c8af884e3046457b41fb83f62b82137c1fb15bd09ae0fd8adc84bb07ec56d425b83f62b6212ac00b15a1094e1158a7e84a308ac53e4245845629ea11fc22b14f108e61018a5c841f083c5264237841e292a112c225147d08be1128a3c83fb28bc11781fd144108d61178a1c8467246c2f2422d923e1412113c91b09dd082648c820884170cbc4984207840e1c34499420597d600045f6417382e62492100c803100a06ea048c54b012224a20fdcad503c22b5a08ccaf315ea045e08b85ff023224a208bc117124907de571896b15c907d658081e5160507be2b9892a820b2b0c5608a9912ce2a6a005c00b155e2afa005c233020a08ac540822914e6089c531820f14a607dc0fa81fb040208140f7800b1b5636a44f1400b801627c20f7c1ef13fd08161028a088403080450b41fb83f6289a0fac1f5146d07de1058a44820b08ac1148203041e089454a8a97150a29fc5378a7114ce297c5268a3f045a07f40fb8a1f1442286c5078105141908b6517822d145508ce115822904062aac5568a99153608c45488a7f14e2297452a895f14ad08c654d8a9915062594542422f845e282c0ec8a0c845f07dc507422d8b32248a115ca7503c629da114c203044e2982101c2290456080c0fe81f7146228cc5158a1f1442286c5078103141908ae1128a408453083c5274227844e08941058a42844f083c52842259472000c51d420f948e076c524420b83ea080c51a41f583f607d451241fb840207ec50a4201840a08045034205840a082c6d48da713c1082e00589ee840b07bc4fe420383ea07f451141f583f607d450941fb840207ec50242018402080c6d38da513bd080e00589ec840307bc4fd41fd83ea07dc50841f583f607d450141fb83f607f46d28da313b907f600589ea83f707bc4fc41f783ea28040fb81fb1b42367c4ec41fb8016279a0fbc1ef13e907d60fa81f71b4636844ed41f7801627a20fac9f703df24744f9400b92322792004c0091346002a0f6c0091342002a0f5c009133e002a0f4c009133a002a0f3c009132a002a003c00912fa002a002c00512a2001a0f2c005129e001a0f1c005129a001a001c0051296001a000c0011292000a0f0c001128e000a0edc001128a000a0ecc0011286000a0e0c91f123624f20dfc91d123224ea0ddc91b123e24e20d5c919123a24da0d3c9130015067e47f800a833b23f4005419b91f6002a0c8c8a10015063e3f2800a831b1f84005418b8fbe002a0bfc72f000d05c6396800682df1cac003416d8e52001a0b5c727000d0596392800682c71c0400141618dfa000a0acc6fb000505263798002828f1bc400541458c32001a0a1c617000d050630a8006827f173c001413d8b9a000a09dc561000d04e62af8006826f155c00341358a36000a099c515000d049e2898006824b144400341238a1e001a090c50d000d047e2858006823b1424003411b89c2000a082c4dd0005040e26d80028203001c26c800481e7001c26b800481e3001c26a800481df001c268800481db001c267800481d7000c266800081d3000c265800081cf000c264800081c3000c263800081bb000c262800081b7000c261800081b312f400440d789720022064c4b70011030624d8008817f125c00440bd8926002205dc491001102e62178008816f10b400440b388560022052c3510011028e1a68008814308dc002409f846a001204ec2330009026e1188004813308bc0024097845a001204ac22b0009024e1148004810f089c0024085844a0012041c12700090206092800480ff048c002407d823a001203dc11b000901de079800080e303c4000406f814a0012036c0a3000901ae050800480d3027c0024067813a0012031c09b0009018604c800480bf025c002405d812a001202dc09300090166038800080af01b4000405580d60002029c067000101460318004809f0184002404d80be0012025c05b0009010602c8004805f015c002402d80aa0012015c053000900a60288004804f00ac0004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3042144c42f183d0a0e2168c2c84ef09dc1418417181d0a0e2178c1c84ef10b46154205840a09dc2218bda84ef001c5f44275854209d42218bd884eb001c5f3425d853609742218bd684bb001c5f2423f852608fc2218bd4847f001c5f14237846e0a241128aeb04ed08de20d8b16846b08d4141827504ba2ba211ac41b162908be11f8407083a08dc117823508610ffe2f1892687f733541058cd284bf1f6449140d18d261a5c34c869507f61c540e084fb0ea60fb41ff40cf925a248401f80d1019e097c4ad83a0889b24d4241844c8797076c293852286bf120c1e540f583c20d7c07c80f487bb076c1ee44e783b6159c1ee407383b6023c03943078fb20c1a17cc1db05ed002600482f885af0b544c482d689cb01a402d82d289c7017403682d289c324842c389a70559137e4938675135219ca094c1e507aa042c0c080fd0251137629981e30d521f042b2445188a224d2053c1e3014d136e226893488ab115449a44d98d1a24a226bc671124d1356337892689a71a2c49444d180021c0a0f4c1e9114912ee40d893283db07b425d40d381a6248218dc31b12610c6618c8930862f0c5c49844cf8b0a2482266c6bf1255132e3c8892e822f045c48f860283e300040f844c98122247c2a644c78f2624ba1cdc39b126513160f080f48987079430d44c183b601ca066c0cd124112fe0678920897b034449040d581aa2482130c261125900c60ec803082f305e449244b984be24b21d1c3a312650e661cc8932873f0e7c499439d873a24ca0bac175124901960018064836b06d449441b7836e24a20d9c1b3125106e60dc892884d309a4496426784ce24b2131c263125912de40e8932896b207c49944b3904224ca258c1ed122112b645989348953002448b44a58cda249a250c817126512764588934893722bc49a444f889e24d224cc5ab1245125e0ed8522892b16bc49144938b4a248a248c5ad12450f7e2d3892287b316a4491426b80121302122c3d907be24fa112c26b048a2b2c566810509220914565810515822b0c56685bb15622ad454f8225150607bc542449192422abc55a8a9f044a123e5418a85015b02b44984245955e0912243c92b13821afa240c48b022a07da23ec9210d9a14d415a4475924a04240c0817c88e72d0c32b8b4488d3013c0df4431886228b2122c24515710ce619c8d7088cf0ce46b7441d883a2962203c40714d11196496803d00a2098a231c9270a66249c34b86708323222c43b81910ea90b7643d887f05b9118662d828f18b9117e5ca869b172d116e65587b11959025e4968261012e098a229c005037d110e5e88203179d10e65d18ba5172a2e5c5c4897b170110de3448928862724c4189896306350996132892c879708841e54435822a0f22219c92d04d2255413243839252122c04681b0856724a40dc81b10792017c1b042558a06248a0bdc17b1249094618b898d062508e63d687a9128108c61598934845724cc0ff83d3073d08a624581b0840724ac374892283f718d431b81ba83ef10841c141f58c6218ac0dd4119924e19d44dd8670816b176c336400b83ee10cc0fa8119041e2bc40fd82510472002c101822904562b44569823104aa2a145418ac31582295452b80b50af6248212aca5d14e209545428ac314ce1634491425594fe29b453e8a93154e2abc55d423984722a3412a81051545094612a810504a22a9c55e800b15a510ce20d8b1a83ef2cb4595843303ee2c72219c20f15da09e4145826f88362c62107c26f0866091455e820f04a22aa2219cacf048a2abc55c4245841e2a945518231044b07f4544420f83fa08e454741fd848a10cc21a820f044a10c40fe4435883a296a219c40714d510c64918a290a0628aa003cbdd000e2f7a217cc17000a3062216c92d184a309c12589308857248c66f87d919c10dde4968d410826350a19cc3391ada0ddc6b54339867224d2214cd8d03da363a129cd950012365a128c2391526094c203822914dd08e61288429083a08e2214c40714d9107652a892714ae0b0a20dcb0f125618e220bcc0b044630220d8c1b11251103e2f0866c880f29940488a66880b31546348c6b18b631746278993188d10060e081e3037d0fe6000824307f10ffe3b3894087f71d3c3ac84fb07da07043af894082cb1d643a9816509f607021f6c75d07d90fe60fc81f087ef19cc49343ed8ec607021f5c37907ad0f8649789270a6619b21eec7750a56148a1edc593056905fe499870b104205940bf8750853b0a7449643d78e6e0b8a1ddc53103b61dd429d82f6875b34941ee8d26874f24cc40e89c3103d0e96335892687430a7c14a81be871f02340df437788c60ddc499438788a624d2049c2d101260b521c1c22107810dfe3f887f303750de6498832d12590dde467892686af248c2d4835706df16d40e0436d8d9a1b44490803f01a10d9608981b086c71ccc39a81ba86c30f4c1ea81be86b324bc3c989c30f290d5e49185a9026e16921aac78f125d0d4e40c893286a334944218d26869f1efc3e281c0869b24cc1ea80fd073d0d2e10c83d306870f2c4b783c4867b24a408681c703650cee5ca81cd172d0ce66b58d6d118624ba19bc96d02f10cd63fe87fb03750cbe5a48b5c865316dc2dc82fc864f1e5c49742dd91b60b72192c92502fa25bc0bb43239aaa07a46ab40918122)) (q (ReplayFast.packedGroup 6 0xfda32bc8950a021d3a0a0c4a50282135a32ac21d03e1194e3e5892e811700dc0184075811601d2328c45908ad193e1a2831281030f041e48219010206fa325cc790c07324465186028c93121422b4089811201d2321c8c109ad0b0616082bf0685190668f85590bfa18ee1708d2c8c731c142684235972a1a745cb41fd924e13544db84d6820b07f408282348c6330ec627462d9a4a214c693404181a6010425f462b968606245a2462799560bd46564623837e160c01c85d28c4309bc145461f891a120c24e461d96d62dca30dcb950d3e2e5a1a7ccab069e32b230cc423124911ee23d83d10789185e127824d0355185627d87528c27345417085551a3a34b42fe43cf87a20f3a308cb950d4e2e5a301c54b0ad21534665854f0542180a304c6930c111366494869509b1183e44989408c1b0b0c29a84be81bf2b0c56080df01ca06fa305c21f0685050e0a183f68c131a644a0407580ea1302303cbf9040e2fea302c0490b49180e2aa8cff0bfa3434300cd1d1a5917fe6a584231a9917f6218842b05be142c137830105150f3e1e7893e8bf31a5c0e045f78a5a125a2fac3cf082a0f222f9c529092d17c61a98143096517be468892e8273129409c83f68bdb1da43b289408b870aec2e144d389a624a22f5c0a9015606aa103c207125d17a6494808d03661796035806701a9178e445887b10ed0df61be839308a917760da896d036d176e05480ab0b0d17662d4817a89b317d426c45d784461e8c16845d5830210020cdc19b1281174e0a7896902a9174604b8583029d0f6e490852b07b60be22e7c09109251736383870f09a10dd640383751269171609584c48b87045424584810eae1d4c1118423078116fe131898104cd16c604681b485f724a42fa82fa82df12d40b783528a7b177c26a44d38a7a1a5c182c305137a134a2d7c83f108207021e5c53b079516b645f849a8b57080c2664337924a0cdc0bb45a983ba077c49f45a78122151416945a5806a02ac096803080ef087c0f8407180ee01c426d459d926a122426d859b8332065c0d545978dba1b1c266458d83ae13322c5c1f9035603e41b481970b13043c262458786e60dc40d54585829625cc0a64583830206140df4581925204240e381b48aff00f40c281508afb24d445e87ef093515ee2ba84968af31fd43fb81ba8ae71c642684207840e24b22b4ccbb193e32046454567925618722b2cd071a35158e6838d16853733ec66b829a8ac332c4661455f990e32822aecc871935156e6308c74800f001c6254511986e312a216cc3718a10a46148842c8a132e6c5d7450797362ed2282c41b1709140e5b78b8489fb2dbc5c5427d84fa2d7212dc25b167513e65908b3a89ef096c59a44f196422cd2277c4430a123312221c42f0a0a32ca217c4170a06327220bc41709fa322220bc27709f231da13bc23f0886318a11fc007085e3132003c417047e09dc0038c00882f105c61c423f89da08fc27b8bc689db13ac2788bb089d713a42778b9c89d3106c2768b868837106c2758b70883709f42748b5e84fb09c420d8b4a84e3096c13e8b3684b709c412d8b2288030a7c3b0876b052a100217bc7790a52076c2a282f6895f22742f544ab913a141a236c8f70bd110a648488f4884f242435843779212181a106c4270419074625781d0867312ac23641fd83fa144211ac1fd156a08d42148ac884e307f41388377156d0c8e19183388a1b0c8c2864431886214322accd231a65155e6918d308aab348469845539a02344a2a7cd011a21153666784068a9732a465f4547994e32fa2a0cca9197914e66538cbc8a6f31f464a453198ae31b2297cc5918d9149e62b8c6e8a47316463745218526310a102cbbb0409147e5de82048a3b2e4c5d3451b97222e9a28ccb931751145e5b28b7a8a2b2d9c5be400b80162d5a289c00b16a9144655a827083fb14440fe8a8a8a232a1c55042539b0a094a145cd8304a509e66c28d8884df360c6c4420f841e2cfa11bc20f1679002e107800b1681089611b8b24841f1444137828b04f208941078aee8a2308dc594450f846e2c9a129cd8704a50b7e6bc82de867335a419c450d9ace0ce2233cd6508cd142e6b18466864734fc19144319a7a0c8a215cd390861107669b841c880f337420342a199b60a820f3ccd903ce10ac67241e783ce33c2284ccaf0a0b3264281cc8509fb31cc27ccc5f08873124217c41718690a4e603829285133014144428398060a0a216cbff04ed105e003842d085e2ff420b8c0c885f10bc60d442d885a30a2102cbcd040909d65e5827484bb2f2412e4291978a08fa003c4f70522001c5e1844317a5001e0038be089ef2eb4278cb9909df2e0c276cb6d09d72d6c274cb4708372ccc13ec25b163d09c6563823484b710a420d827d04e22b9c562825a8837106c589442995660dde5438a9c845f286c11742a3943208ba129c2a304a610a46c9425384a6366a151c2a306ee10a46c8437784a63662191c3231aa60ddc6a4432386463572218c4311aa20ddc6a344318646356a20ec41d1a9e0ddc6a2441d86463562203c407085633a2203c1e719e90a86150842b19cd0a860f38cf285370a6c2158ce28537079c677429385260a6c20b8c14853710bc6114293885a30c2144c2890526105c6094293885e3082144c42d185d0a0e1418289082e) (q (ReplayFast.packedGroup 6 0x186444782bc8f271034499479188420af2362cbc103ae2efa107c6c5041e1e3c59c420f841e2d423c7cb43168a2cc44bb8b2e8f1b249c460853501fe1b34252478b8b82171c0e047898ad6248a109c21303e10af624282bc8f0f15d42bb81ba8f0b061c0c1893e8f0714ac24b47818026003c2c3848502260f123bec877137d1dee0fb84210442265c1e14779991e34b46518d1d19721cc43824777963a13e45a68b4f0c562cbc27844c7898e1da6105892c8ecf23b425447638dc215ac24c475f996a32dc22d8c970ab91d7638581f48eaf0cac49f474d8d461c8228ecc6508c2065228cc51d0a322e545cb8b8d170225ec5bf45d5926622fc1a941a7924e22fc09c419b834e066a2a9c21b068a0b422a7c5750aee0802247c923155e123c08243ff8bc20ffc2ef85d502a1101e20385528507101c2a7425d84ba0a0a11bc23716a11b161078b528aa71b142a944ef8d8a343a0f3c1e719623322149c29b0c0e08bc2ff84ee85130a24303829318891b661448c408d8f0a2461f41e783ce1b1a150cccd0541186644d861883af249c36c81d71241195e07786568cab005432a472181d21c823a5c0eb10060d8c10384d08d1b1a3449946d18d9a1b423a2c931068a08f418c47438ad61b742db83d88baf12342eb45978b2e24aa3a0c52d0af510d6242843485530aa4499446b8bde11aa1f1c76107421dac2fe43ad9a4a349c1d683e286bb0d7410f83f88e77021c04f83c28e7314ec292857a8b7f16fc4964209840e082227cc50f09f11cde460849c8e63332c15046578cae24ca397c41103d919562c3865486cf1dbc1b346578b5e177c25d4033924a00cc32b42f98a560be2019c719006512c646584b086cf0804460870283df0d9c1b481aa815b02b40f789208a9b15342a7472d84e209f4197862b165d1cae65a87298d8e331c0f345dd8bba24a2393c01f003a037c490856d12451a2e4998d031a12347c2ac843105be19cc180850b0d1610aa392c6e112451c8e1408c468e430dfc38484d08e2f317462d829912591c4e62d899318b915862b0829a8d03342c68f863b0ab2340c218856505be34bc21586808e1f05544ab81528bdf17bc49340d381a62482125c24b1259186e04e81be867724a45bf845f17122e7a0e2c1c5037d0b2619d82c9127d10e61e0809507910eae5d2843916fe2e221d4c3a907560b4211ac2350c3607021f1c3e3127d1c365ca86a9172d119604b8465037d1c1e65c8d2d1996347415087058d8a3432250c93307fe1282381c8e9116903ee07c80fb097510de37084368df31be4499470188061bd237fc66f0dfb000c0df46fb918222d237cc4bb137212ca37bc00305de06fa37ac03f02991bce08883c08de3230425246ef8e3a1342376c6df027102e605280b9127d1bae24384cd040605f2374c92701f603e437446d192421b4401c84bc8dd3129445f89328dc703fc0a846df8d961b440a740ff81fe0ffc4994195988e319c619851080c712fc03184bc83272d0c5a28193032a06fa1b7c5b306dd01f60a6807d029d19de05081be8c9734542aa843105be3474696842b0a160c043394641955e04122fec1e5038107d649781f509950a8e2fe82a30c8117f649982a31a3e156434585fc87f70a8c1fd867718d631ec632864a844b17fc5988925163a18ac1128b391699180e15183fb0cee180a309c2a30c251b6e15185fc8a9b0fec2a6429b8cee0fec14d441d854610720f3c3fb03cd143e2ff850e8523181c14842838c0e0a0a275c5ff045e13ac5da42898c0e0a22290c6070a4108de2ff82368dab17fc112425b845e17fc12d420f8bfe083a20bc22f0c0e17fc20b8c9a847f17fc303822f047d001e11785ff0c0e001a282c5ff045e1412274c5ff045e13a2217c22f0c0e17fc2174277845e17fc303827718e913de11785ff09ed13b62ff822f09d91b4e11785ff09d62eba13ec5ff045e09f2138c5ff045e09c2082c5ff045e041220dc5ff045e106c5c545178016145a28ac00b0a2910c6151843086470a8c191450d85461432215c2a30855154e33b85528a9f19dc2a742a187f60a82203c3fb19a2101a363c67719f91b1633b8cfe8ae315bc2b882008d87044c26246c183561afe10f82d08d7b24ac31746bb822a06e235ac43916d22dca358c87b10fe2502354c6ab0d4e0702352c9270d2e0462069c0d512a6034a351c7730eea06ea34fc699013206fa34ecc5b0802317234cc2e905e224fa349c2c3124d1a4612182490355094612889308adb2b0c2dd8ac0891f2a0c542848f0ada2482347c929091604540d9468d8fd216bc25a468b9a5a34bc1a88d151a311a26692866f1a4d18ee1518d1f0c761564286842b0d0b0b7c340c50b060219ca33dc931048e0cb418a4513926622f43848352801717fc289800b0c562cba005c237001519de67b837519f117fe57185ff15c603fc57245ff92660ffc57242a39a9a17fc32d422f925a0a8c021822e87f70fec49646758ca62482339cd8b04a519c62398b1c8cdf214c42881c0863b0d0418e466d91ce1fe445a44238846106443b466b84420d1416c46658932047c24946619266249c2ef84d5028a12ea193c5b70b7225020fac9a7064d05c60b8816b099500ce49281f4806300cc02280308cbf10641fe465d8a860be232dc895124914f649386950a79196649386950bbe) (ReplayFast.packedGroup 6 0x31a429c88410a9a323c2aa8ca30db5224e1978b74885f18d421781fa9023204c408835491230cbc281488b860234a420e84668bfb32ac65686270bf9221e23383008fff1ffc2ad48858a120a4428887cb0ab5220e61e8c4e8bfb1f142fe487d98ca211c64544878d9a121a439cb1d0daa083c42287ed0eee210c5bc8145176e1f0c3638c53075614643e085210a620c7c64b820507f6189c1778c4f032630ec20d87cc8db71c1c36d438f992e3244439421585b20b5410a838e90f32ecc12e467785b21ecc33b4875953224844918aaf0ada1412439cca30a9615a42a687310aaa1c1468e8d2d10e310ac286426784ce24b2437c21b03e121a604883dc84d31ecc152426784d2255c1334867882621da431cb1d196a1d7c31382ef0ab6064c288885f89da0a42300c6010db50c5618a893090b334944138d2690af323464f875f1901215622c86070f0a214e0e9814e8d03135c26a81d70d01203e0cb880e8cdb23043364799837615162a287408067248c49280330a021f4c3cc48518a22156a427c7610ce52136496832d04c1212e49a88c10935205e1b18816881f249c466840e905b2e5440d8b96885f0d8c3d1422f845e10bc64b845b0ac11c4662d85ed18b918e6388863890030e8c1cf85ef10591f5624485dc89532cbc25489248247048c15a40b58a6a233405a43e987d224aa32fc65305c515ce1b1857287d318bc1f48924895313dc25445738e121fc42b9452b8e1215ca1fac54d0aa9066e3e7819a87e714ac2a2857a87df206c0df43e987d20fbc1f983f507e2197a061c0c5018519c631381bf05df32ac1778cac89530cbc3388442829b1f5425440c38186053237bccab195a189c37b834e8d1b24cc07780f10bbe1a323f4c9330e1620023d1c7090e3613423aac70906a912564d6849480670d8c3e980328e5b1f3c4a0465188f21942362c0070ab51a0607f81528ce71d544d287588c831d840e04613845e3202285c50b0601181e22c845d127d17fe3f486408a2b145433942a38a2a13bc15186130f45110e5ac87e90e590a6e28a868084eb31c43f48b5904e908be63887e916b21b1414d8607045e17fc2218cc2840b31c428a82048d171454345464b8a2a192a424c515054518ee28a863a87f731c428a83fa8c07145430146db8a2a1b6a2adcc710ab513ae3f48b5909d514de6388536863f31c418f425b8fd2096a20bcc710fd22d643628416847f1fa45ac823e800f1fa45ac80068a0b1fa45ac850489d31fa45ac84e8885f31c45ac87e90d8a10ba13bc7e918e22d6413b44f78fd213da276c7e916b213b2369c7e916b21b4a13ec7e916b209f2082c7e902090cbe5ac832e88372d643f4841a8a2f2d6428b400b96b2002c5b28b7c85bf145416f43018a2a0c02423cc7118f121165ac8b6290872d645b0484198e231ea41ec9310eae24fc1a0831a8fef24b43fb826890670d8c390482f925a1b3423e882f09c1205e3e984ff0e9d1e7e08c879e88ef24d422c847708a90ebe1d183af08a9113e49a845512f2113a0b6c16d102d1fde32987f6827705b409d45f98d2a17e2417c0430ca609823cfc4d709be17bc3cf482d81fe1292414c39b01760e7a342cb5918e21fa411f855b103a09da286c5150a1a1a12413c3e503c619ba250c0ff0976274c25048258826053a37ac92d0826220437a482387ca0f0a410c50704b90d2601f8348898b24d445f849a869303e4041c40d029901360508083037d00ae015804d0649013e036804f0c3509ae1a4826a820f041c07b84c4903f24b420684b8903b1c4c62345159ae612346ba43ab96b22d8c28a4145971e0eaa0a1c1450285206e34d81cb12512066056892307d615ac490413b8cce11f42678123027518ce31981311249205e252813b09ad203e07c85888d6b24a45c08b8d0d69203649a84890fbb24d43ee84da901301340df48078e0a3472400c933107e12ca3ffc5110ffb142414847f78086133a2d8c4890b611fd65ca81c7172d1fce39380df0b0603f40a842718fd2248c557856d04e11fb632087e9950602b454247e596ea2e243d347e38d8e314a3f0c1ab0fbf023c16847dd93320e1a379c58704421bca3edc03d005a05423abc3210ead17f617787bf0bf91f6662d83a118b91f46634840518b631743d48c3b0ec21c343e6c25d173e2eca3e5cc5b07c6317203fc07f037d1ef6216851c8ef3316c14f8c5c852724bc29a87bc8227044c07a425d8d8a097213ac6c5052508163628519171e08145d18521176e14c413a831f0d8e14e4629854d18d2155463d87790db50a4636282908f871b1413a451f8d8a147a3e0c6c5040908fe362823e800f1b1400342778d8a09da3dec92f11820d523ddc5df06dd1ee6245808d05a517f62fe81be8827104c4964211842207c23dbc7f9111e21da3dac2d505a6097c111875880f708841af807b0781015e02b805903610f3608a83cc8f670b6403082d08f63120c24684ac8ce7322c652854b0a9a155421882df0ce60c04285842b1a5a347438287310f5f32e42b4845b192d18765d183ab08be18721f2c3e507ce06fa3d6c6a9124d1eae30889268f53316c3b58c5c8f4f2e845b485028f47340c68446ff87ce1bfa3d0c3b31a291e7e07f839a8f3b249c29684a48f3707340dc46ff87ca1bfa3ccc54509251e5e0eb84a48ebb24bc3d5875c8f2b)))) (q (q (ReplayFast.packedGroup 6 0x1826124862f124a248c31a8633065a120c0fd878703b61d0434885870122065c083809305ae06c40da80c100de16ac2d481bf01c60db2247c92b1262082c19880cf07ae02e46198b1d0daa083c1d5884516d22ddc28c862f124a2eac3e08521044a210c35a8bb70f861b1c493892d064e311c629852317022dcc5c487d1108214dc49184150c6e0cb430c8d35113e099c18c8413081a097c43b8d03091e1fbc3f3837f0e26358468a87390c063494693862d07ce10040b243e1811e066416982ab036a057c060814f03aa16a2027c1d70d9a0db436f84bf00c601f4027858305a6027c02987810d210c360e9893e817318bc492896f1246107c20a86370c66249c496803f065a233424186190bb602ac05480b904861a44188880f032e1624083859d01fe1fbc43b84130972133c21781fb0e121c842508223078a0c3449388cd0f66186c37f86df07c102e60548923125a0cb449388cd113e099c209841110ee0dfc2968741012202e2267c9270e821e7404888b30dbd0f5e6608c33163a1b5410783ab108a2da45bb851912620cc4105892b0c5e24945d587c10a42033c11288430d6a2edc3e186c7124e24b401f8327188e314c2918b8116e62e243e888410a6e25bc491841f0c56105459886350c660cb44668483192e34d4125873310c60d8c1338787081a10440ed852d0e82340c04880b907ae0c641a08aaf091e0b243898b9f0a062ecc284825d052230ec2678511108e3244651854b0ad21534398870507b6075c3668a9b04ee215c394868b1ac211240d881b502be16a40aa81cd01fe13521edc5ab023206cc0e681c3127d02e624185db015601dc0d581970b1206c40da80ff03ba13540e680b8819f1864495893104160c9c24180cf12450cc64948619125624c410583270906248c067c62f124a18dc3198927125a00fc19688cd11de0cc439987f10e42173443b85e30446104c43f84b907b624b401f832d082612e444f8927119a075c36f86f500fa03fc30d825f061a1834067861509a90f6e2318659038213ec3b5875304be1f5c3e782d90f66182404e83f70b061b8a193c421124a18ba105c92318662c7436a820f075621145b48b770a321fb43bb884316e6051428f8521125624c449088f5124e23dc4778bab176e1f0c3638c4718a6148c5c08b890fa2210429b8cc1192e18643178635124a1c4c20a862b083e1f945d9825d18760c9c490856b124e1b3429a892d04960d8c17c8119099a16ac048859307b61a3c417820b039a070c20880b904cd0c9e557862f16622eac490856d153230cc5b486d30522133c288884711ca324442b8ca30e52152c2b48731080e13bc490856b124e1b3429a88cd1a6a04642528597099a1b9c41989210ad623343f788b510ee178c0cf887f0d620c9c47c48339ac2202c34548158c6e20cc0fd480b902a202c43b48f98f8e11f205cc93f01720d0416b48ef91de249a47bc421124a18ba47ac927124224a449188ef8dc215ac45048ed926a0804425451d98ca147434e82910c2214221c7cd05192e324465185690e621c142a5854d12660e3c31d87a11a120e74394845d10ae215438b855a919f0f3c46748e986ea0d6c42548e596d2249c2ad868518b631743d487610e1923864628b9e91bb02f449f48d9924a2cc431586848c37186c16c48d58e621ca420382a291a71a44045464b8a72328c3254269844209a2468c297037d185630a85f8919f181c1ce487395862b0443980de91970c8c20e82df08ce09e418082528f7b24cc68282e1071d170607f84b4873b0e7449943a3829e1b8c3de439d874625a41ce4277986624b42ad827718b631745618ac10e4e17041f146178dba1332205c6170c9d0cc646381fa83db102c22e833103aa07b2407c0ab101d231e2a1874089b3134c26c81c0918b117c5c048c38ba622e44668932917700143c548b98ba6055407f835281ab249c1d0840109c613940a0853501a9203e2f581ef101d22de0478690909f1c5442743ef838e0fba3d3c12b101d10be3f3842e8c0730cc28187a71766180a459c15f0361180e12e8c3b189e33044968603071e036424f884718ca147438b829105921422301c92d192e33043018847099e0a442848b95172e18440e386db1901114e5ca8b970e1a072c0e38452827f04fc252405580aa12fa458c7310e0a18ea457c71b03f5214e0c18852845b095411647bd83ae12921ccc39f13320e62320cc5b18ba1ea432044cf98661ef449641238246133a3bcc6f719691c4e58e8925166218ac3bc4195908e1c4c0ca48ad8b061e141a087b285e732ac65682eb85d60bcc49f4083807e020a325ccb90a9a1cc4382864a915724c419685db062922965db87c2914734941f28d2691431b34266489f925a00fc42646bf89061afc0d5461b8f660146028861a913b2d34421426d84da098244dcd03192e328c2a5854d1266322c2b48c9f0e62340c28a87051a4a349c316868b07ce1bdc39546558caa06aa431c24b10c52266632884690e707943c5426d84da12e2431c84d12611de6278832e8c9f193c498462195362b04439424b849624c2276cc47186624b464b8b1d09da0a440ca8847191615a464f87310e0a3474696842b06460b7c310830108ce10746948d191a121ca465a88630ef219c212ccc5b0d3a095c12c818102a11b6e64b869d0dee) (ReplayFast.packedGroup 6 0x2da45c488790ec2048414c83a5113e1f4461d870d153214dc627800701720c82217c79304c105c60e581be827b01c449140a3986624b4495804f08b6186469a8b1d0daa083c00589311756180c4948b81090a249c366853516d22ddc28c82df198218cc3178925166210843158b39188e227435a8b73114a2e243638c530a461f4429b80a3049626341f0842f126634141ad840d06d20e943488d6108a2076c2f781fb12462abc64087190fa615b408285b10ce61d3c389854102e2048428187e50a9a1c343fe88790a2230ec62780b90642322c38b8299194a156c25c8cb90abe00fc3988cb515321c14394813c814724c4027892b0c06249c3178925084210544b786330c6a14d43668929090a127c496861901b2028c2b9893306b6103440083d10b521e1449183d7064a1f4c0fd836304aa0b32217c3e1049223341fa81db0d22161c21784a48ae714d4366892907ea15bc2fb809107b50fd631a857303f50e9621e878d07350c8620a896f12660d6c4948485093e03641fa84510f4217bc22c8607073216a407f81b903860e92051c92d06420c6405182668c07249c03889228bff323465243f592660b8468285c10bfe15041fa46019a4a1bfc69345ff85c23584218827904a6142c2158d2d1a3a1c143988cb9194a322c640413b89de1a2c68e82e11a5a15644384013925e198c09d400f8026003c379451f81c203ac3a642898a3e0a222fdc7c10511148628f852085bf1f04290427985be09e2137c2df04dd14de42085368b83210464845b19082323a11bc2371089083e10788448b3b2ee43e14589969e210a2a4c45d10a90b0e49384c10586190c497440b881624c2295c1fd0d01014602889308a3b228449545098fd61e8a283c76d0a5513b62d8892889d71d8c49144cf81e2195a258c0e10e411286074874a873f1b5c1cf407180e224aa1b4c3690f4d07b624f81ec892b14a432e448f894224ca233c743124508ce07f82328883215c497404d80de013221bc7050d1510be07f86c28523044c2e086c2845708ac1484399873224ca1f9c5fb07e5037e5618ac11176037a202c72509990fce4948549086d0f860cb81990d210f5e1f98922875f04b409581aa87571b4c1484357925212240db422f86ae248209ec22f0535045e09e85df022d0e7e3e484b0871f06c402f81b8870b03fc38743578fee0992198cb9f10410cbe47087e4864f13bc14d4033924a248c372803284bb13ac12e430d8e3e205a180c92306de12541ab42778aaa1802136c32f09f908ae5b486d2844b1c146848d1d1a32082e6968d290856232a0b2c7e71265054e0a9895302a103e6112884281ab1ddc42140b998ce211a038c56b0dc22282028c23d0c9d013e49689311256249c06a892d00e224cc206893101720cb401f84b904da227c124824b124e24ac474834d06ba120c30c862f0c6624944b7892301f21e9c2f5869103b6023c0cc81fb00ea13041d086730f6a088c38d8051078a1f8402781510dc60e141858079075d03e66198b1d0daa083c1d5884516d22ddc28c892b0c5e08944218b73028a147c290892706762ee43e186c7125a01c4499840d017200fc498832d04da311c62985231252117c5bf84b901f2249c49186e10ad6228207cc5ff0e26140c283825d187610144208537189e2a6c492841f0c562cc431980b711d20d341708d05192e34d46608bab0a12147414888470a2232441c78ca31ac2152c2b4866d0a9a1cc468a85550e0a3474696842b06460b7c13c82530602119c20e8d291a3234243948857155e09da06ac9351096230430f88030ff20dd43f78933081a0354490889f007e24cc206862f0c6607ec49281db083e0d2c348834901f207541cf882902a20ec445640d5926a249c42587ef06ea24cc206834d1182127440185350d9a15c43c6879f045618bc31981fb124a15fc2fb81bf012219fc40d85ab0d1d033e1d08672817330cc58e86d5041e0eac4228b6916ee14643f6877710862dcc0a2851f0a42249c49589210d9a14d449680711266103447482e11a0a24c469a862f0c6624943898415084225bc27e8c4701aa02e45c089230fca15ac5dc87c30d8e314c29180cf1ac22eac3e888410a6e180c3d0880081ab24ac31789250842311c3158a990fda1c4c598863318662c7436a820f075621145b48b770a321ddc4218b73028a147c290892712421b3429a8071125a24cc20688e9069a0b846828c971a6a24a45bf833b08be140c5dc88010f3e141c3e187a10d2e1a5412e86c70c821bdc61d8c530a6231a4627884118ca14dc42385391922328c2b482830aaa33043de8d610f1a15fc1cd8c8106c210f43938aaf09d9033e49386cd0a6a24cc206878d100216ac2bf839b06c211041c140b9924e1b3429a893311d21e7c33c89230ad62282038c0cf0662249c4958931041624b401f8327065a233424186190c5e18cc31b8925082a25bc20f892307ae02e42478249061a097c1a0830b00e2090c124896f124e2334241861903b61a442c381970b12167407f87ef10ce133a038c42f03f60dfc384872110ee088c20984b9009e0f843488587032e162408380fb00e203fc06a8143034e0592186c92d0486092431789250c6e18cc01f832d0906094424f86090fe21c843d188770446104c16c87b30fc21e0425c809d017e160c052830d029d)) (q (ReplayFast.packedGroup 6 0x1b74332843b093120a6209879f04c112de25989bb096d1eee5b4825c829b23ac373888d02990e9e49988cd0fd21eec1d340df8fea037a0bbc58302ed0ace4948115056504ee3988729080e04ea14ac2951259208649586248d0b1a143bb44bf9242075c01f84be902f24ac312480f989e0a8e44c82a318b913f65b484fd10131fb438947f1905a1fc2360c48b0d811fde0f781ab03f221ba2a4c4330a9208ba3f8c45f0e1a24a400187f5037d1fae492817b12b205f23f2c92b0c49017602e806b036511a603184690b7d1f7e49388c10a6a135a085c07f021606fa24dc9350ee6126a0abc18101fa055a0b7c9330bc222040b747d780ba1772070c0e101b607ea1dcc3b902e50a8e44c82a30ec2316a1cec73307391f4636685aa8247048c23e4009912e1f5c0044043855a010c496453b81fa06040a94525926a1a8c42544978a4a14ec24b40f181e603c41d2892287b70f6c4944237846e2d0c10786d5163a25d45a247c3891a23ca057c0ad015d089e4968043044d19a649986e306a6233449340138cd2004a197c82f1241097612e892684fb09f4197478b84fa1e2a36bc6d7126114c62988934885f10bc4934405815a1012186c0db06191bd637a89248e9b1d34492469588421a5230dc61b12410596201816485bf0b7c49a47718c5e24aa302c373032e1b0a1efc3df1245093e12786048a8b1dc42a247c1804200740c947bd807e16123dac2030dc206c216dc2190786028416d47a9840e013a020c1d70d9a0102262c48b06950b96496803d05c905b63f784c48247048c0b6453f92561892172c28d0b7d01fe0bd802d00fd084644082e483e707cc108405b80ce016c0d9406180de01840d9449192460dbc0e0853f09211e9e49581fa861b223c186451d8a3a24aa3d1c06f00c206f2016c17b005a05ca3d0c97302e91e7e01f892c8f331a0c1fb479784461c7c1694793894e24c2109c1f30425089664b85690e62345468287051a3a24cc2ac82e104491e2e19788788eef155411247638d261292378c6f1124d08be219822e8ea700bc0df474d830204240bd474b80d2033220dc181030a160c10c841a8287080c2c641398272050c0e04241848224d2034c06900b60b52036c06d00ba0b5230ecb730d6a2e3c30e4745868a1d0e11087b28ba32484496803f00c6174220dc67706850cbe3f6850f167222745ba841b065e249a39bcc69189e16c444c889a8a1b10ac2864725924a05ec21c85828e4320ac68a4717830a00e445c46758796070212ec4e904b9174e5c083aa86670ccc33a407d8ba601f440446d38da624c237ac185008e0cda379c71f0fa61d3a2bcc40d125904ee68a813a84831214120449b926a22f424d422992520454114449b8af2126a051c55d01451b5e19685eb0e89085e10b83c28da717ac171426b83be09aa35dcac30b922b0211cc6dd0471103e29a840e85cb24cc2d784b50fd20b9224ec9351182127234ac48b0d290f7e24889b507bd1a5611083cc8d03026c04283c28cff1cdc49a46798bd60c62142c1bf054a011c142465d854e1e6203dc48300f511fe0718064886f32346818441193e1ca465d8731050610da135c47f04d5195e4948485022a06c2321c929090a1aea298c4890481003e241800e844b325c22085690e520a8411243f196d22dcc1f88926893b12744eb849a82c3058c0b08876846b311c298852718b631743d48c530ec21b1c11a862d973e16720b2c413081a059443b43f3925223c41f9451d8ad6147230dc03f065a12f2182c305125118563ba877303f51826398845b1971180e63485368bf31ff422f89268bef24d41ad8483048116f649385050b790c9e3988407064d16f622f87fc8ae7174c3718796849b09344374563865a1d1213cc34f1969094e13c82528a9314d449043e987d2249a089c1970225141e2f788c1089d097641088c504b9137e36c8c52887716f40e043e98a6a1b340a0430987d20c22217c5f909bd0fc627e832e8517029446e417188c605c2137c26f05150f5e37184a4876312243ef42999946327c2a68cb9196a1cc414c433b867621e21d2cac30f162b0205ac9270d9a02d21cec7f10a0d0d3608284f0864331a42d841f19a163464697842b064609bc0f8828a8613013c49583f5124e151449142df8906136a151c89901721ea4288870d0ff90a6639482a2800f0fc400342979a163464697842b064609e412981f1910e10746948d2b05c2340c2b141718cb2070209ec8cf126503666528cb8816f088c1a140a38ac2079c1934025815a0c62003c92b0c32013c06c892d000e248401f89270c6a18cc317892508421054498849f065a248c2a281fb07ea0d8c38c89330ce60d6c206881f052a0a7c14c834d113e06fc2a4831100c60e740e983ce800f24b4495804f01b2028c05689271262127c188830904ce04f44948485000e111421d8059032e0094366862f124a24a42d5896f016e14d4000821303e207ec1d885f7073a024408c85730366071c14b8170804b06ac1eb802507ea10ba003cc3301462eac58e86d5041e24ac0278927126218bc5988b39124a18ac44e8b79125a108409e86b5114a1b1c005851905be311c6298523170218d4188830904ce330429a86cd08b6186469a8923155e1f4c2b68545020a07ec1fa83630e261c644998b750fca19cc3a7835b081a) (q (ReplayFast.packedGroup 6 0xf842f5869100e6092c12380cf1266223c0b287e710ee0e441f0823d124e0cb4125824704861a442f580cf1266223c49583ff00a6076c49785310cfa233401f87e70112122449185dd0b020c5c33986a90742097c002883f0e160adc0df8583093209543ac47bb8bde22fc1c34759818e019233ec7150d521f52298c88f03f61c6c090825f062d0ffe493888f0fce21dc0b281db03f61c6c03983910d2e19f43418839062e0ffc2d74391924e1a4c08c892f034e233426a40cf819e24aa14fc24b0762088c3398922819f1a440ed80cf0ff607ea067c29f081a00fc1968391097208f4123888f0d220f8412185eb0112076c12580cf081a08f4123888f0496097c0fd862f0efa1c6c49286330eb214ec1d040cf8762088c3be862f0c66249429d80cf12450a7e206803f065a0e4425c87bb0d2208f444783e1048617ac044824b12461c7c206867307420a7c07e836107310e462068691125e091c1f082430bd6076c0ff83910ff607ea1c8c08903b6092c1bdc207111e1df431781fb0c66249438d858309a2054c314839106f614c23ddc03f081a1a44497823d048e223c1f082430bd602240ed824b065a1f9c43b8881102618bc0fd8633124a1c6c29d84d1090a1eec185839d1246023c3398093074206fc25c83970afd1eee3ee8629125d00ee01d85be8f2b248c557856d09ed1e4e315889c8cf318ac44840a3996a214405142ed8cf224c2173c58305ce0bb43c24193988e064c3e5822b10a11dee49788cd099513b6494859b09d90d960cb83648ed714a435a46e9996a1ba2389cd030abe32ec3af87310dd31c14394868a80b31ba4302405580b20152082c105113a16243c7834c8a2f145c389472f8a0614a428c806f0e5d1b6628185290a321ad439746d18da2249a09fc13f1255096e378825a8b6331ac2d845c198d6170229bcc6b0a6d156e63485c0847f08fc2ad45238db2148a3b2c6d918a91b1e36385228b3b2e842ce4667974221e211bc23716ed17e611b8b78801708dc005420f841e2dda294c20f16f1140e107800a8887110c28144f98fda13e2287c7ed0a1d041608284f88217042c494427d84fa1eea009c667002512fe00a85f8846308c449a423b84761fda12ec27d04b9103e2078926856f1c5415b44258ff614a2135c42504d5126e36684be81d303a424d416d82da24d207ac12b01e91bbe312892a861b095410183d881bb037418646a183b60cd22fdcb31046e03e43508bab0bf6229440486ee81ab24ac3128b1d0daa083c5d587ed01aa1a845bc85fb114a2da430e47138a321c4a397c8a50bf51c4e38985fa8de3041428746ef96f22dd40a246ed822a1dea037c92916fe117c037443383fe10ca350c00b16f214620abc40d02ad196e495863d8dc21472314c7750ee624ac0fd4615924a18a209fc9270a6a1b3409f45f98b0e01da1c1c3830b05174e44c80b90d3a1f0411545778afe19c42b040f5822203d22b1c9270a6a1bc2288c4e90a2115466238c4f02c112ae56185cb158108b62a884ab045914a639986ee8a2317e42e942e3888e0b8a269c63503750ae62b1893082d7248c2ba8577057205ac269892e841734242b285571a3e082a269c6150df6249a234c55f0ebd05ae0b589210ad6248a0b5c16b12450ffe12f812082d715d40b581fa87ef11a407e8584834f075c07f863d0f7905ae056892d02d61e4c33d416b926224b419689d709a61ccc454871b09a2223c339816b094200044738929114e237c46b80ad0f6e18bc3be8413124a1ae444f8633007e09241f084b9052a0a7c294876b0eca249c20983ff0d62069c28883f68a5324cc1b4853b035602240df45118d420702269c931015a158c49643fd925618da19fc7950cb5037e3fe83ab0f56037a181c9270dc61bb2090c1210e9d065649486e109a505860ca889882930c0c41c40b9913202e440e851081b7036c4984123896e2172073c33f03aa1cba06dc9270892052406d892b04960d1432788190636248449783330a521b34460812281b7036c07386a3125d052649783fd10da24ac125886510ba07ec317816102922494418892d089220cc22489270526194c1a2831a90671d8c4904831832e249c494866d001d0ff6495800103f5087610e879083d320ec0f443d5906220d43ac43c5848e129c1fe410d821a0f541e245ad86ea112c2d6482d926a1dbc33f47a18f4205ca1b2c929090a0d9204cc099009e24ba239c925165e11cc41647138c3a22921c9c38d07262132118c59b046112a62548502836f24a4046805f036d199633289248a5f071c3ef444d926a0dc4226410b924a10d415e80950215148e291852f103a314a1f8caaf020a03541f88713125618ba417cb690c3913c63f684f08713127c251893e87030e041c48152810b021404c82d8905b2ce444e47eb92621a443b1c32d0da512f65d588a4896f12dc49943f187e22eac43c4081805a02040bd4469897a025c23446f9925618ba135c4a304d501f625e806300f91b46368876301a50ee649586e10999003e210800e80df2e345d1405f80be01bc16a43b7876e0ee2275c091011a13ac49443a78d620e9a256c48d091212b2332c10903021faa321c0ff0b09042e4948115005a190c32b805f0215053e01e8185029d126624786f90966104c2c2412182421d6221dc92312661fa425985f105fe) (ReplayFast.packedGroup 6 0xda401541758eca05d2123c92f1262091c33d865f08f90f1649a86a309390d4e2aa8352877f1dd424e43bd96d2224208ec16d1265029e08e82ac80bb24a4046881b00ba029a02dc9290912016a1dac3bd077e031a1d1c78303f50e4630c877d009d07f649388cd023207f41c884d48743159c58e8078870f18a445a4375995632b4313809d0f8a1efc1ff43558fe21ffa1a9c7070a190c5e5c4805285b7156c10242659a0a24cc132855f0e5232ec68488b0856f1704102429f9756249431580f9112613f4029429d86b60d2a035c06b0fad01962dd80e51241011e0c2804700c90a6649484790f350a2e199835484fb30cc4968b81163a18ac11585d304fa30f4216428784be1d4213bc6290a110996234892e84b30f0c4cd83c68487100c1e24237992e1102106c4830e8508263ec892c83a3180c0258536839f15ac3648616837b24c42ed82e2836301e42398b1c80770cb401d4175864216c4025c81d189d00a6025802902e905ee22187fe82c724b4143843282b315341fd8277192e1824382413d925a0a1c0ff826481c7157c65d875f11a902f6415882280f313e444e85890f1e13c2039c92b0c5d001e11e824307c2092c34885eb011206bc242892b0056038c08a892300f201cc3e9837503b6189431b81fb10c208041bf816302b219cc3a7803f0c6611444998255125e17d422c840d10a614ec1c483a1017a10e40ff8006817b160c23f81be80e701e41ba83e10d22090c2f581af125600ac18580e3124e121404481db00e61a4c312863704020dfc01f86330836114449985ef081a032a03cc3e10d22090c2f5813d00e61a4c0d7815d017a1214071892b00561034493830b0112189401f863308361b7c37180790bde0e8a03cc079048104f6495802b017a10340ae81af090a038c08a85f50d2224bc12583e1048617ac251849f0112076c196813d073a07ea09ec6250c6e18d40fd82a70e32134401f8633040e214c29d881f000e04f421c88d0817b05741f0823d0d22090c2f581af125600ac251849f0616038c24281db065a24cc01f892f017a24bc499802b061624ac34881db049618a40fd83f50a3e088c1d840bd88a202f41ce81fa817b24bc1d8808f04320b5c05e846b08e211bc10681d10412023c16b80bd00e61a4c49986250112121420d8927119a076c12581fb0c661c240b3817b0c66104c42d8853053e12e414e828a82f7108c25b88b9086a1bfc1f381d30d4a177435581ce82cf075c36f841311850576495823d048e00ac1f08691048617ac0d7830b1982038c19684471ac2023c1ad86250c5e2da407c8b7309fa2eac59882370c3a22943158b1d090a02240ed8d35188e1304349892f04b20d6c499892f19022da4598823701f21874452862b007e2c7406a84851a2a311c1258aaf069a014c29184df063e05ec49388cd022a06c40b3815d019506c60de81b1124e233408a81a10d36046426a81d701fe1614209863308460b6c03f425984b20d6c49981db076a0ec41ce81fa84b32abc1a6805309be18bc64080d51a2a34d4293831f02f600fc08a82590e761a0425c42598b060cdc3194205990224bc68a851482f73204497893304ae30cc0fd8c5b18760e7439b40e39256249431740c78f422492029cb6900a6249a04cc6d5041e041430e8b73171218b46238925166218ac1a68bab11221f343fe852309be30f418f8c4f0aa214e42d88c8b0531014e3e6866708be2e04448402b9256091c31b869103b6031c1008927035e18bc4928115056e18cc0fd803f090a090c2f583e1125e18a4015817b00e6014c04c88c10c521c0c1ce865712660d6c064815f0871026610c809905a500ae49380c7125e230449581af0c5e249408a82b70c6600fc242869107c2090c2f58089065a160c015869107c2090c2f58089048e24ac3178925056e160c49380c7125e23043148c810c6e076c1008b69163a1b5410780f90c3a2eac4528b7309fa18cc0fd80d5007e06bc2428d151a6a08f4623824b0a3e1c241ce85cd0446325c3f883b1011e01cc3e6834705a61a4c660852309be132c18f87c50f960c84651854b01c630cc61d40e3989e22646458569193e03243988d030cc2101c38281c11a3a000c2ac88a31a5a10ac191826f110e10746948d191a121ca465a80cb0812104c20882f303a6230a015c93306b6194420681ed0a7603242fa86e3037e14d4368802b01c616a204cc0a101320f0a0bdc69300e5032e36f83d6819310342b940c796d20adc58e86d5041e091c495862f01f218744928bab114a2dcc319869103b607ec49380d50a0600fc0d784851a2a0f8412185eb011234d411e8c47065a35843ee838709b624cc68185ef06ea2abc039892f19021a4c66083170e120e741a08347018e104c61986c70fc60c7c10285830745031e2f78925022a34d41258423096617c41a980ff04b2031c0c2858307ca14c2063cd03124a0454598803f1a2a19a40bd88c3019210240ee80cb018e30cc1d682c90c41081664b801b00420bbc45187d9040a184436d453184320f0a1ffc7f111090e460eb8642856f24ac31241af925606bc492862e835f091c06789330fce223c34883e1048617ac04481db04960adc251849f06161df443b892b03f6104c3cf8633124e12240478073125e1a4c466839d05aa0b9c1d141ad835a06bc0be42b78486))))) (q (q (q (ReplayFast.packedGroup 6 0x24d43fc863501c214920c4c6350a49061e1368052829324cc0e084d90292133a05cc0b9191505d612a864503120cda02dcb8100b505ce3158892807724b411e828d00750566378876b0c56033a09bc9330fce084208fc11f0b2204dc11684c88297033c22f862c829312343dd4147821e031a067c893019d046e054823a8233072416241179252051c1f786ae82072da430e40e9913232e46458731193e1ba2067cb8117120ef42ce40c5987605d2053c4ff0cb9022e3b6842480b7224c18b4057823e029a005c923001626d402b859f125e24d40b683dd0ee607ea02bc92f04aa080c326800b12461b844988057093e128c08d86350262016c067832480b71b34491892d1262015c29a800b0c9a1b84062820304aa04c4251849f061e0d04185808b12520edc08a8325030e060c3c2805b0b0607cc2cd82990231010e01f8042818b1934498805712461b841018255026218d408d84a3093e168c2ca800b064a031449780cf8306061c494811509121b3429a805b05ce160c10c82d900bb0e7432e405b9252122434c805b00ba0462062c1831252045424484a3093e0c3c1a0830b0f0a022c062892909d6072434740c58b0608641228343088a0aac2c340c38ffa30f42a840b589161bb2005c64d1662002c4918aaf0de22ce43c985f90a3230cc370876b0a42015c660893104aa13fc061892309fe19342cf892d00ae095405a892f12661fe420684e70f1a18d40fd86a30a4a1c6c2508447087a0e6a061c935094e2eac4108d35114a2c74363834d053e30ec3b281d1018624bc37086cd026224a4499892d081a18d4251849f040614d423a8933022a0ed419283b702e6061c0c181850766200410381ff0d3e160c3dc865d054e1092061c62b125224cc5d58935091235845c08c331a0a1bb41708c4716d2313c448880f056d02ee1b4892d019e227c2d280890d42162a044c1f903fe0da42f585a50b16166c0ed808906c60dea05ac6e11266080c4978929022a122c27382010c6a04c4292832508920a741c140b1822a10840634057925e248c2cf80b1029602ec3668923136a165449884fb0dc224a405888cd0916015c3f38aaf0c9a2cc43788b390f262e042cf85a30dba1b9c29a8b69081e02d408c84a507d22dcc58e80ff069e2e24315834d1122040c3268b3100162abc3788b390f2617e428c86e10ed630cc290859d0d8e2c741a6862b1ac224c449689290b2a26d46608051188e2eac27f87e300a630ec0e8880f189e17042a080d71a0615340618545192e328c3d787310e0a031469a868b0e5232d464f8c8b1901030e498832d0376030c000812b035e1b4a061c931111e0cb41b181bb02ca00040618315049203a40034103856a13843e387c90206089c17f84f306ee045c4478149125a20341be840d07c20cba0a4c149111e0bfc3f387090e3610ec41c819f0d6105260dd82f90efe10ec358819f09ba05220a5c93502da139c3b981fa818b04bc12380c50e0103a61b9823081af24b401f832d101a0df420683e104c102ee49180b100ae167c27380b506c609dc0fd40b19246167c02b80d71266193449186e1125a24a42d18595136a015c29a893104061b3412a84fb01620ad427080430ca6040c05d880d03320f8407489230dc224cc02b89b50b2a1b3427d80b109c2040c05d814b0bde02620a5c535124626d4366859500ae1b8405884e10c7e1292074c40d065e07e41d7847501d217bc04c40e9925a24cc206892909ae032423284eb03961a3a06bc93509ce12743b981fa81772304366856307d202ec460813e81771bbc113823308da13d2058c929126224cc49684ff01621fe4366856301fe1bbc1e340b1901a06640cb835d0fd502be314866c8133120c1ad845480af015c370892280af0f944668c33125a14d466089310c9a2cc400582030d9a09544948b81022a248c37389b50ada16542cf8aaf0de22ce43c985f90ed61464290840f163a18ac063834d112610845c48c4709f613fc02b86cd081e139c04c88cd0fde0e1c494892d0a6a1b341fa84e1044e13cc21480af033e1f7a057c7c3073a07ea04cc0e903f5015e49a8d6100ae24c449a848b125a0d74206880d06d20df40cc83e10fd60cba02bcd0316d202d425283e9112203fc2ce86c70fc62eac0298c3b03a2313c02b834f1262045406384191a6a105420f8421163a330401f832d015e04ac4b9802b05620c4c36980c5068200040a5865d1902104464b82c9013102be498832d022a031c20c8d351a2a330419284750c0a061434e802b10b20fec36983ff192d015e54c804308fa194c0ac812b047e04b449a89290916045402b80af075e161c058860b089e0ce405d846b0822035a11fc3150d220f841554159869e04540638421188e2cc41a686f116721e4c31588931712014c61d8c4f1122203c2e08541083234d468a832508ea061434e885908a608fc2ff815881af035c2c243ff800219721fac9310d9a04c40fd8059000200ac2f582b087cf02d4252836310150f961f286e112450f9612a864d125a24cc498835d040624a408a80c7083e105449189b50b2a167c27d84ff0c4a0f94499892d0d9a1e3427388c104020f1c270822709ea11b42b183e9027e08ca1f2c935101a0d6c0cc83e108ee113c1d7845d064a060c41e43c7881a24c401f832d0b0a031431a83150a4a) (ReplayFast.packedGroup 6 0x24840cb81af08960e1c1ae80771056081c259885c81af358406b83711a061c1403b868b040e1ca426782788113223c3f38625119a0cb40b2863510ee227c09880890491034604b8582814f24bc4968cc1125224c400a80af1ac218d422f8b7f188e18ac54d850f1242035401f832d124614040538b31192e2eac557812f09062ce40718d3516d22274449826d112230cc107882f01f60cec11a87fd18761f8c407842d03a21704651854b0f5e1cc420380d10bb6101422a81d70d962c7403a84410e5213bc345840d072a1612068c9a5111e24a43708767007e1f9c1f5816510ee21fc06881fd060a1a4c2cc849b099903ee294882f097903d63fe88730885038e1a684f7163a2b0c365858f0771026649883e1056101d65988a9b09e22364448872701e22212020ca9b124222641518c5b18ba224414a876110e613da00ac63512460054053892e802b24bc4908005002a24a4312864701f2143c294862b163a2cc42788893028a12f41f88199032e102c62384df17022da444889230a0614641448523119a06640cb840b188e2eac498848309f618941f88131198209544968c33007e0cb409783e1048a1fac61d880f1a6a1694158800106ba12fc30581d1189e02b40fd8c81040e170429680990c521fbc1e5857b0cde167c2c68498802b24bc4968c3304aa0014323813112461b8407a8b7f1902189432380f91536143c294862b163a2cc42788893028a12f41f880c5126224840288c471876313c28185190512148c26f81d1155e2eac0978d3508be04c466080151ac201d464b8ca30a96248401f8483163a345454d8c8b1136038c206829d0fe6010204ccc971946152c6b08d151136322c2b48099193e04ec1ca838d196a054c0c285fc81eb2484498832d007e120c0d48199032e06941f082450fd605f41588213043e160c05684e309ca020e2c680cc80eb058444c82470b7901065b488d8802b189432380f90a1e14a43158b1d166213c44498145097a0fc4498892100a2311c26f812f007e248c27d85030a320a2429186350c521fbc463836303f6147c3a4873f18ba00540c081850ce207c200ac8cd10ee04c420986df0dc61e74121842e800b24844978923000a24a400a89a509f624b412a8041125a24c4447803f0fce0cb4466862902d6002431286fb0b2e20ac46b822700a2192403a812b0d860a4407d841310fe081c43184b90bda0f5203ac92d1262014401f87e7065a06bc01585a507260a3425f82070245001600a8923124224b449789310dc218d4057888f09fe13ec01f87e7119a120c15b844d05be01043ee836303760dcc2ed819502ca1c243f585af026e052403a84bb000a160c09886e2808324c411382de802b248c4978921002a01042a280a703c2020a020c921124600544948bab090a13fc27d892d126204bc69a803f1a2a24bc5578cc1119a30cc113805105be115c62386290fde1894020808303c204ac1b486c303760d8c07f87090b9a12c428984bb0446104c09c878104621b7a041c931125a24a4196802b000207ea020c62b1536143c2808b3116721e4c58e84f100b630ec627892101aa1dac45286c70fc6074464b8b8109f615d43a084970b22167c3448ac302621634282822b16d2203c2e08ca30a961ebc39884070082340c3bb885111b21eac3204041872a020a00ac92f124600540538634802b248c27f84fb125a24c4490832d125e120c15b8041048a0b7c31280f505fe00540154041924613fc490892d125e0adc1bf893100a2311c2418c9708be143c557850116622ce43c9852909f600fc1968cc1119a03546198b7f00de05bc2878921125a24bc491850116622ce43c9852900de2dfc27f82b712620144623848309f600fc315832d01aa30cc3128b1d09e2224c5c4814b046a1f8c07a82ff002a02a403a8763008208dc0f8416f8fba113416f83731156176c3f5804116d201d45b98b890c5a08d43f182370c06095c36585e102de10ba12bc4830fba340c29c854d1536143c5988b390f262dcc5c4862b163a13c444883311876313c6b0812f1a6a345444c83fb0ab61a2465180f10f5e217c3988bab04e908de62d87cb04ae14cc34b81fc83e324840288c4708be143c2808b3116721e4c31584f111262e245b48891066230ec6278c971982180c44c85c11946152c3d78731080e2eac2788921126201446238c97025e34d43158d1519822da444887fd10a208dc39484ef1a3a15640f885610aba3202020c8cd069e17f429e86590d26010207ac62906fe23340f0812b02220dcc07a81bb06c6171438485cd096203fc07d85d5085e088c20981d70686053c41342ff8fd60b7600087a6856f076c4638629089a0b7c1b987ea84eb2c746b08a9b10a2323464f8cb50e5213bc4248d0b19022da413a41e9911221ec0f442ab85ba1bea0adc15b1165019e03380cc85331a7430940df953613c4490889101bd0a364968165026209841318097040e133c42781c103c6160c18142498826223c3f3892d007e20a404b8263040e213c26781c103c6160c181424798b6317439380f107c50916498837106e600aa097c419025d090e2e681fa825f0dac097417382e62e2211fc4f11125029e1ce80a684630614413412f825e090a116c8d30b0d00ae01586d2844f0dcc01588aa842308442b589228423002c36684cc8393)) (q (ReplayFast.packedGroup 6 0x1a8c46380410446139427180cd01de034a00dcc4717562a6c58e80790c5624a4491801912661be459884f111260cec6198c3b189e143c294806f114a1cbc29184df03a22abc3f78d03126223044908d1516fe34d464b86350c6e1a8c29288c703f601041b185cd0e12088c6608113068e0d0408e801b01320bbc45188990a7217042a68ca30eee21442de84ab0d760e9415585f0823b311c58e80790c5613c4449833b186630ec627850f0a5201bc452872f0a46137c0e8892d007e3454494845f16fe34d464b858310e616f42a885c11946151c2a6805d03a607545b483ad0d09044e490892d007e23043f787b1126224a408984050bb6106c0b34113924624c449488c10fde1ec416c8cc1188e2a6c58e80790c5613c4449833b186630ec627850f0a5201bc452872f0a46137c0e88921125a00fc1968d1508be2dfc69a8c9704a20c64223841b0686059c05088730b7a15442e08ca30a8e15345b4823708c61b14300877681df02b42c6405d904a22e2020c635102900665d58cc100822abc6828a9b0a1e2c7403c852900de229439789231242311c494845f16fe34d464b892d186600fc20686c70fc62da429d8b73067630ec0e88c4f01de006403b80990ce221cc29c84430a9a203c31785c119460172077cd0505c22c7454d8921192e22642e082db1946357c2a384830a9a0a7411287f302f501065d587ef0df22abc623850f163a01e4294806f114a18ac59884f111260cec26f872f0a4623043d88cc105c2248c49889211a2a24a422f8b7f1a6a325c4968c33007e0d742068c3b16d20744627804100ea17042208ca30a8e15a409d8d5f053a01f43f981d7080a03ba076cc3d189e0582002c923000a002c366856b09990016312892d000a24ba05bc369035d00164918921000a18dc31a8131126202dc07687f904aa1a8c292811303f6223c1b1827702ca02ec499410d868a248401f81570c4601f410d87b28203223c46087f90826059434687e90cea0d8a002c92f126202dc49180ed021a13ec24581150c6e04c431a8921007e1fe446083c50d460e1c41b882b000a122c20680e306b6040410c81ff07a60e441e640059266126400282070e161c24224830903f605d406b8739012207040da85df0d4e130a086c0af125d03b649480af125d02de05b862481af1a8c3a040b7925e2a6c2878b1d00f214a4315862f166213c444981450c6e18d407689330fde22fc3d880051a0634544988921124634d464b85250d46128c24f8447175617ec452810d12522e0402d80d70a462abc62384fb09be02dc0e98b6901be30f42a881d1189e170465185470ad20a0c08981fb06c6147c2e682230e7e1c3415e834318ba013c20a809b186621441798873082e11040f382a109de34742ac82971982158205bc92d15362c743178b3109e218dc31a893101da24cc00287ef175601e4315810d00b6143c2948893028a2294351892901ae311c26f89230a4a112455785fb0a462e042238131117e1ec468189211a6a325c05b8741023e2b0c1158c3d0aa232040e88c4f0b82328c2a38c33192e143c58e80790a5218ac59884f111260514452805b018a328c61d84fb155e24a45c0849f094634543a087390122047c344865715860774282880f191615a464f82830aaa047417985fd0812053a08eccb505421c1468e8d2d08560c8c1298887083a34a468c8d0919821ca205bc1310c6a02dc0fd41138aea1d042cf858c821b03b449980050c6e18d43f78525088e1a8c45f81310f62248449188c703f624b405b84fb06c6075c2e68170816f24cc38487ef007e126405b814f08261c5a05bc4fb06c6209c05b851e81db24bc07641019242092c44f892d03fe038a07dc921125a0cb401f800707ed03b646089311242248c31a81310c6e1a8c474861f01da15d43c388ed03da03ec08980f304461284496803f081a001c42640fb9536143c58e80790a5218ac3178b3109e2224c0a280ed175622942fd89230b1e2b0c557878b0a461ae4056813105c234544948b7f0b7a30f43b281d101dd03ce08a85f506960af40868343083e013c1c081850306160c34f87b881df2c745988a9b0c561e2c28780790a5213c44498145114a2dfc49485bd187a1d9422f8cc11182248469a8c97125a30cc15c840d085a311c2a88b690a76170403a8ca30882151c2b48729054213bc2038d1d0aae017414b8659053103b646086370c6a1a8c30f88e9069604c4498892301da24b449481151182187c4908255065a0d7401f80e303ae16342d586eb0b3e160c3a0808d0bd223b41b285ea81db230431b86350d46187c474834b026224c449089230dc2163449680e386ba01f6490832d007e10341a485eb00f9035e24584810dda111c08e40a782a60c0c37f848e8133008400f8208811303b4077864080ef03cc08086408033005c00c820880bb2c7469a892916fe117c05788d904490016002893500ba24bc3b9877503f50176002816c802b30cc0624005925a24844988005047a193a002c92d126204bc497892309fe001402e8634800b32042878005014e2da41078bab0c56248c2808b311672227428b861d114a005461986c7063e325c4668c471a6a24844988197035e095404c85eb09f633044bc87e70c4a0fc461d80c5189e328c2a580890e7a317444c8c8b0f5e327c398840701ae) (q (ReplayFast.packedGroup 6 0x24cc31a806106c624bc020822303f61c24000801b126224b400c848b126605b4169813112420134490832d007e0064245893302da04c446087ef070e045400281d70d6e059c24c803b030a176c225806302b602f2026c5ab06ca08a434780070bd616b42cd834300620132033c37302ba0b8a030c92f12461d0409a85750796076c098801b1262009c499816d003224843f788c109160014496832d00c2092c4e4885d037a01ac490832d007e24bc3a0893302da122c08a81d70132087c10c806703ae24cc0b680710b0610d43d48166813304d4499892f0b4e0d0c1e080a1009e01c410382f50ef501ae2d584cd00b208a434785a10892135c0bf87eb067a206c3d681f30df9018600c89330aea165c3a08135079604c431787ef1182122c08a800500d624cc3f785e3026224c44968921065a00640b685750b2e1d0409a83cb03b6075c36780610bb6111c1b9844b087e0574116836d0452039c18385d1063a0c342e58413081216a443b81eb0c1d018635b81d712420cb401f8131126605b43f788c10032122c08a80050076088c10f8219013204c4209885b01961d3c2c1825f00c1026621183c900ce01c2035c5ab099a08a434786e70b4216b426b81410b861ab440d83ed01021ac4211406780c602ac2cd84ed00d6019a038c9330dfe160c1c284b480c301b43a5403b83ae24cc245811505a20cfc1a183c104be21dc02783d90b86104c0d382070266053c41384ba80370064497892312622484013893302da23043f78387000a006c46d868711c604c431a804100c20d8c111808d0bc601c435c892d007e00ec2458115067e0d0c1e08877009e104c04d85830dc61e62038c6e10772165c24986cf0e59018649788c1004e24cc3f7838700321a1c491801b0dc224c424580050c6a01041b182230bae0b4c12f834706820f7c24980ad125a24c4490816d0076248401f813102da24c43f7848b022a0cfc1a183c10b8621dc05980bf031e104c15588530b9224fc0ea861a808b00b405e403b888e089a013c0191246009c317892f00761b34098856b0b560234022809109ce1dcc0fd4045925e1e34366801911d213142c18325125a10343ed81bf0a5e04a201dc92f00761dcc3ba81fa807724bc47484c5006b15ac36685ab026224bc3c6811500e21a3c3ef881b07de160c375892d081a1f6a013c92f1246006449080270122023c01a87730eea07ea013c92f004e1dcc3ba81fa806b1d0401a880303f500d647489310032122c425836903da02640d583af006a03cc111806080730e2c2c24027804e248449789231262230400c88e9098a030440287ef0a9e00e401d81d9025a00d41008741026a01141a08347091604542fa84c503da03cc15f80a5019224b2022c67f0186038c496403b804e006449788e9098a325c0228b6905c218ac58e8cc10075011649180270182200c0fd893100320da40ed81ab06ba24b201cc923004e030400c892f1262230401c81d9008a080201cc0270032122c08a892f11d217d42628931192e00e4170862b163a2da4660803a8187075c2c684d702821294373819f04661f0c21485e6818300642458115125e23a42fa84c5124224c4460884b03da03041a38341018604b401a80f301de0afc3a08135014a032449640c39262248404c81ed06d204542cd81ab0452076c0ee80ef079e05a416340c1925e24c4425801906d223041c3848b022a23a42fa84c51242175c01c800d006a011403040a58b06060c3c283cf0c0e046204cc35d125901860fd84a1125a0cb4206869104c1011609682d7125e23a4262848b022a15d43a081350d7a02640eb84d70b560cf403081bf08360114192409981c624b201cc92106d2122c168821f0bd60b5c0f6892f11821afc2cd8229098217740ee81df0d26030417584cb127e02642638207014a0fbc01c881e804f248c497801b004e1dcc0fd402780361b8449888c100320014474802700360332013c38710961a1c013825f068e0d0424980d301de04b41d7808f015a0da4341859b013206aa013c01910960da447484c50036009c04681a30b0604a40df808f0c5e034c0d583af008a06b2013c0190916045447485f5098a006c490893111820e1c42585d705ae009c490836909160b4410f85eb03da0b5c1c3868303ba077c0d281a10d3204a40df80990d820ebc02288d31259009e3178113025a030c39280c70f46009c2248312822724841b4848b05a2087c2f586830b36026436040ef926224840f6848b01e6088c24581150bea18bc061843507a21e142ec40d3800207ea061c04f094207ea04cc3690586075c496840d01f500ee36a80790a521ad45d588a50db22e04640892f1a6a357c2be8d050d7a2cc4278889100b6148c04c831f002a32ac65682050f7e1fc406140199252006403889228033006449480af125d0066497803b126624a400c87ef1242248c00d80d3001e03bc49640d39096034a077c2dd0dad00ee4908929125e00ec491801b019a212c3b981fa81a71dcc3d340cd900607ea01dc01912620d14110842106b6120c03d835f007619da00cc929003202bc497409992660b846828d3501310066494801912461b8428e40998a46005418f864a803324bc00c862480371dd446340198262248c00c8929126623043f787b112621b84490892d065a00fc31a86370036) (ReplayFast.packedGroup 6 0xd143fc88c1095a0884168404d926600640048001102e24c400d82030ff2230425681310b1a2484496803f0af204f408640458ff22304256801b0042024401d4043803e24ca01dc6350c6e1a8c06b88af00810086496832d068a154c168828104fe18bc0a382ec803f24b401f832d049e0d142bc85bf113e058c13d827303f21ecc14287e1025614ea00dc009126208f449640018012006405a8625125e00040048019016a24cc08a8421091608841e1848112620d1412783a9011e161c2be87730eea07ea000c921000100263128131003e006c01089330086248c2b580090e6622fc01d86cd0ff224bc1c388d7008a138423e87c70f92073c35882fd0d1a07ec3f483bb0382049c09281e8808b24cc2d985b50b7216dc2d783a68087006c01089330076007c491892f006b15ac3db887f0ff2178c45f86cd0a6a0e1c19482b50f8e073c17e4021803624bc0218733009a006400f801b125e010c49187f9118212b40228021011a00d2010c01b125e02bc00f878d0af2010c496857f0032248c2b587d10ff2230425680450c5218bc49885350d9a223c01181bf07ce21a4010404d877e07ea022c56b125a092c2bc86cd03fe152431a8087013a0d8c2d383dc8087006c3fc892f11820e1c46b8019095a007c3c689310a6a02bc2bc86cd0c5e18d407081c90d4605ac1b487d11246010c070892f0c6a1a8c3db87f90bc6204443f87c7039e0bf2021c92d0086008c2bf81e30fbe158c1f482330bce1334213811680470da4496857f0086160c0df81510a56042423a874d00460fbc0dc804f03f2166a021c92d03fe0e64050809f012a152445b82d28077007c366801b0ff20064002892f015e230429a8931095a010c399892d008a24b401f837904961fe449788c1095a14d436685790a7616fc431803b0282081c0468401027e0132022c93300b2102420881fb0c6a15bc3ba83dd0fa2024449181010006008402284d710361a3a022c1bf01260d1c1a0811507b5010e00d87f9125e23041c388d711be007c29a86cd000a1edc31a80e103921a8c0b584cd008624cc13b83a31246165c2d086b105761f1c0c683588043008408481b307de135a021c01f003607240b589310f6e104c44786350ff223041c388d70a6a02bc366853b0086248c0f1859709ae05042b1881b0d5e202c11984af0d65007e09889210036007c49980d518660d4445f8d03163a1b5454d80790a5218ac3fc8c470032001469a8c97125e32040578b810d6a01143998cc100b2104c34681fb0fd218bc3ba8b3109e22eac067805b0d8e005418f8ca30a8e15344918aaf0e720e94115827d0ad2018432088510e62189c220855d0e0a1584394820a80c3006c00f8933125a001400c8921008a01643178b31117e104c346892f0ff21fa439981fb077e248c1d28bab153602bc557827d0eea1ce46818cc1192e320406a8c330c562c7436a80790a521ad427880cf0d8e0c7c02d80151946151c2a6816b17020e1c1a88d3500c600840c081930eee1c8425b84b5040e0182031c01f1a06325c00d8933125a035461980af0c562c7436a8a9b00f214a435a862f166213c406786c7063e311c5d5805b002a328c2a3854d1876313c45f87f908261fa43468b8106a234d437b869d124632e444c83a50e62322c3828c9f0aae32d43948d09155e347c1158d2d10a210ac2ae83230ac2094c2b2888a80c303fc027870f02861d3202cc37904961fe449988bf125e24b401f848b10c6098c10384cf00b206042328401011a013431a40598ff219a442e404d8e6a24bc44783630d4614b426582f50f2e0a1c16a404580361fe400f8933117e24bc1c388d711be00143db863501c207242f1887f0d4605ac13b81fb0a5a248c2cb89410f9e0aec0c6818b06b1007e497813100320114046801b126207241b4816b003e02bc2bc8921125a06bc196803f113e07e403e85eb03ae17942d58357033211243f540458af2248429d89310087006c00c85790c6a03840e4802786d224b405d81af065a00fc2df80970ea5006e3128027000224bc00d8628800324bc49885350d9a230449987ef070e00642458115000a18d4317863702621a8c2928059125a248c2b587d1000215ac3e8892d0a6a1b3402c848b022a076c24a82f90d220244114868f0fbe158c2d68449099a071c0e181cd103603fc2c980810086107c20a8757107a10442328150800307ec020836300021c2411185e303ea0a4c145819d0f921f1c026808f011a1a440d580370076104c211804509650136491856b0bae097c23389410dce133201dc0d107ad006e4918921004e006400d8091011a24bc3a0893302da24c446080190c6a18bc09881fb00820d8c384822300c602b449689330fde00fc030833f10ce24cc24582bd068600ec0af86e306060132031c92f125a0064498893302da165c3f787410c6a0d8c2f18041044607ec38481310c5e23041c38005007e018c0eb86cf0d6e12640cd849280c716ac01d844706e605744554061865a019a026c6ff097500ee499848b022a0cfc392834310ee013c209809b0b06029a00dc92f1262009c499816d124223043f783870032122c31a813100c207ec02083630002088c2eb82d3068e0d0400d80ad0d7224b41968067065a00fc15e8343082a108c05f841310a60e2449f802b03aa183402c401b804e)))) (q (q (ReplayFast.packedGroup 6 0x24d40018369035e0cb42068923004600e43998735000a17ac07d81d7026218d429d8787004e16ac04685e50d1d00e60118b811262000449a801f00060da449081af155e248c6608c8117562c7436a80790a522da430e88a5007e0354196840d0c56311c64b862f166213c406f829f187a03b426f8523002a074465185470ad21cc42038131012e2484000893500060da40d7888f1ac234d420689210a76325c2b4873119162da401f832d0c562c746238c33113e16fc42787f100ea11042ae82650e520e5c27785770535008e4988001126a007c0018369124206bc491840d00461ccc00285eb01f6075c31a803a804724c40008935003e000c1b48921035e00fc196840d0262025c00f8931000224d4001892f0c6a0da449081af12460cb4447840d06ba038c17681d704be00ec31b871b0e9e095405d401f9246007c58e86d5155e04142948bab0002000c5b4851716e624d408188a509120a743158d611a6a325c4978c810046320458e8aaf020a0004001893116d22dcc491801f0c7a2e045c486d50a522eac28b8935020622941ae848906b604542fa82e1081a0da43158c471ac234d464b832d03da00fc0038cc100560bb425183410c5e0b2459887cd069a148c00a8891063e328c3fe854701da322c2b48205193e04ec6828cb519560bcc16081d30071008e54c8271030e148c00a831f1946151c660863d170215b45d58c47192e18bc59883ab01da322c2b48c9f02761d7c65a8cab195a189c010c7c50f7e1f2c3f886c4803f000449a800306d224c41ae89210bd6001c01f81ed065a2c7436a8aaf020a14a45d58b690a2e2dcc08188a5124612241ad81150bea0b8414e8d15188e358469a8c97125e3204660802b05da128c1a082c9003e000449a892100063304640803f15362c74557810516d22dcc5d586d50a52040c4528489053a10343158c47192e18bc0988b3109fa1fcc1a68053002a328c011401f97022e243e68523002a0c7c651854700421cc420385550a1a34b468e87051a0a007c0e9860707120f3c12082c10b360b1409880310bca0712011cc9719022c7436a8b69041e041430e88a50a2e148c18f8547007e24bc206862b0002358469a862f02622cc428880ed191615a464f813b196a189c011403b8f0e0ee2001c625000624a431e892280371c444284003925a320400d8cc11a0a325c58e86d500f214a40378bab114a1cbc490893316d22dcc19d8523063e005465185470a9a103401f892f0c5624a422f8b7f188e00046b08d350c5e2cc427888910ffa03b46458569193e1cc4382863b1a121ca465a862705de160c0018130804b02b4054858d0069006e6608931163a1b5454d80790a5201bc5d588a50e5e32044978001003624a422f8b7f188e358469a8c970fce18d44668c330d8e1f8c18f802504961ccc1b181db12462abc0ca86e10f0e150c1dc830505f6075c5b486630c822dcc190833b194630ec2a38021189e1cc444c8407191600d41548713074a05ea01ac921007e0cb42068005012e0ebc03e4025975600946408b1d0daa01e4397852900de229461986c7063e3304315892916fe00046b08d35192e18bc59884f111260cec00a8c3b1946151c59884f108be311c64b8b691122203c21b8aaf00e9009664b8c81163a1b5403c872f0a5201bc452801b18661b1c18f892116d22dcc19d80151946151c61d888f02ca330401f892f0c5624a422f8b7f188e00046b08d350c5e04c459884f11122203c2b48731080e2abc03a84410aba1ca4277829b0ac2189c17780238b06000e6558cad0f7e14ec37186df0ce2000c217401b8fca006c494863d1245008654d8921192e32e42b48cab195a0bbc3df80f501d9007e490803f065a24d4241829d081a0d740718585075e0e5402a85f6803724b46608b1d0daa2a6c03c852900de2dfc494845f0a06146c315862f166213c44498b890c5a0a240008d611a6a007c6608921007e320458e86d5153601e4294806f16fe24a422f85030a3618ac3178b3109e2224c5c4862d051204c400089351262120c6238d611a6a0a7420680e30fe62da455781d704ba148c00a831f0035007e4918aaf1756340c640892f00f213c44498b891a2a311c64b87cd0a46005418f8ca31136151c076854d0b7a2b0c560872700ca171c45185fd06a5006e64b8ca30a8e320449782e10c562c7422f840d16d214ec42f80ed040a322c2b48d05193e04ec46686590ef100660aa805d01ee081c12681aa8013081c1334005807e10340fc884c8003189400c8009000224bc49180050ad61b342d5862f0262199429a801b1262008400286cd0032002400089230262007c2b585ab0c5e1fe446084ad006a1cd44988345015e18d401d83c50122036c1688093036e0a0413f8176804324cc2bc878d003216ac49787f9118212b405780090c6a18dc1e286a312660d1449788c1125a008c2bf81b7042a112417a84c70635007e00c80090002006c49887f9118212b4312801f0012000400c89231262006c002856b0d9a16ac3fc88c1095a0084048803a803f007c49940058c4a006400480011262248400d87f9118212b40218001003200244918931124200140b581c8800b0114490804d001224c400d8345125a0cb401280091246080c00286350c6e1a8c02780910b9e035c3a38040809f006400480011262) (ReplayFast.packedGroup 6 0xa9c32e81210c721362001c92d001224cc170835b1a2a24c431589231252117c5bf8001125e15146608d0501aa04bc69a848306ba001462387e5000618dc5d5850f163a14a41b38b6900de35845b988a50676148c5578c81002a0c7c28a80ed0ffa22441a6877116610026000892f0012248a00bc25b1139004618f8540801f161c10e81aa801b012405840098a8a0e740fd40058dae04440fb4003874203e2000c001125e24c4496812f10d618dc0c440018c4a24bc0008935000a12240018931068a003400089351262000c1a28923000a12244968009011a01a40368553001e093c15c803f065a1b5c2cd80ad021e00843da863d0105003e0008935000624c41a2892d047a0094002826b0012122400b801d042a0ba41788785011a154c3d9892312421b342b5863d00420664266859b075e1b94024827f066d0036240800f0842088408a866b0e8a0dc41d887e104b20ebc02480a10b0618bc19b4009800224d4001892d000a003400d89330fce00240008935000601cc002812b002100260988003000a000449a893104d60d14496823d004a0ae400d80ad00e600643328203099a16340044019803224b200dc931049e0da4011400d8c5e04c40068cc117562c7436a8a9900f2248c490863d0ed622943158b3109e2016c61986d90d8e30ec3b281d1003e2e042b68001126a000c49680051ac234d464b8011003207943fa8aaf04fa006c651843716d2236200cc931068a08f4012826b091200642108221066e0ec41428049010a1952012c9310656127c18d401192620d142448197084208841b980110d2a1bd433b400d9246248431e856d153224c4001892d047a30cc5d580250c5e001400089350006358469a8131163a1b5403c876b114a18ac59884f100b61b643638c3b0eca074400f80fd030204243fa83691702118449883451982325c0068c4f155e2264115801b10a2328c2208b690ad21ca43098326801b10340a8803704760ec4391800c804b24b420689210a6a15ac36682a5045e07fc0df803d05ca011c3b4806508f9008e498811b057100660c280188043023402f85dc80330b9c10a4005800224d400c84831262000c3a28345044210840078923125218f4490892d05721b5c11e85db0426001200fcc970a8e328c64080c48037156c02585c08033248c494863d12421b840018001126a006c49987e7125a24c415c8051015a1014251849f02621634004c0a9125a0cb4001823d049e000449a8345007e24cc49788cd090619ac10685db05ce00640b382690011006e49189290c7a24843708003126224b415c823d0049003613f8178800b01ec14240038c4a24bc6198c4717562c7436a800d124618bc07c863d0ed622943f185fb0d8e2e04598862b192e00145578c3b069a313c0e88b69000622442a3880f0b82328a001c00d0006248c6608d030a9a311c6198001175618bc598863d01f2001461d8c4f163a2abc1a686d50ed622943f18b810c56358469a8c9716d2224440785c1194615a421b87310e0a1a2c394801b196a327c6458c80803730cc4968c47195632b417783750f7e316c1aa40058c562c74002400d925e18bc5988c81155e248469a80011ac22eac58e862b00062a6c4968c33124600344528cc116d201e4278889301aa1b1c18f8d03188e325c0c38c3b002a313c65185470a9a006c5618ac10e4e03c407285c70f9617f4074401b9a0615346238c9709d214444078c8b0ad210dc64f873110a21c1462d868b06ea1caa008c373020d003636a80790a52051437c8b31047d001602d8aaf0699000e49680391702008c3668931003e2c7436a862b1756325c4978c810a6a001412587330e6a330461989230ada15ac31781cf026216ac2668b3101f217ec31a885d03f61b9c3b5839f03b62294363831f00222c7436a876b114a30cc5c08001126a10343158003188e358469a8c97065a00fc05d853b012e16fc5b48aaf005e06fc338834d011a14e402d8891002a30ec4078ca3191615a464f8731196a101c39484ef0c761a3c68481cb00190046278805b002a30ec6518547153214d43668001126a103400183690c562c746238d611a6a325c1ae8b6903562abc43a83ab006e203c6458569193e1cc42038011119a232400d82648023311c64b83e907ae06140c086710d3a028a006c1fd1a090016011892f0a6a320401c8b810d9a000400f8b1d0daa18ac5d58c471ac234d464b89230ada18bc59880f90bf61dac4528aaf069a016c2918015063e328c2a38005153208ac0768c8b0ad2327c6608731080e2da40068d0504ca1c1431d8d090e5232d46558cad0c4e0bbc010400d911e233440584a4800b325c6408bab163a1b5401c80230c5e03e43b588a50bf618ac598801f12622abc1a6805b0a460c7c00a8ca30a8e24bc29a8b810d9a000449a888f081a000c1b48c471ac234d419681ed035e00fc5b48891198200ec682854d000a0034008812d0156169401887eb05da14ec42982550ce2128c12f834119721d3c39887150e0a18ec6848729196a327c645835b079e03b440087fd03fe1fc2002c001126a000c00f893100460da40d789230ad61b3444784cd00160014111871b004e07ea002c32d0e9e097c00282ec8077223c466880b094900e6011863d1245009e0ed81ef07f206aa011c92f124200fc00f89310002)) (q (ReplayFast.packedGroup 5 0xd8c31a40098c2a00ca003c921125e14d401784d2800324ac00089250c5d001600f8005125a24c401a812f12490016002862f125500164928927000a000449540059532143c49089230ada2abc00b8529006e1ad400c89251662008c01e8927004e0a240028bab170200e4499800b16d20084333852305c234146608d15125e320422d8007007a24cc01b8929016a2492003cc47002a00442a685550012094c003801d100e1cc406c862b0a7e2c741158883001d002e490801f12561b34491856b06b600dc4948925022a121417b844900621f440fd84cd03720e3c319800b005a006c3e983630599001654c850f1242248c2b68aaf002e14a401b86b5003224945988023007a249c0138289003e24cc1ad82e11a0a33045c08039125234544978c8108b600145b480210fa624ac2b586cd1756199c29184cd001600344928037016a24a2006c015007600442a68555001209bc003801d100e1cc406c887d011201dc28383e90921001601e8933124e24bc49889251246248417b8629118224ac2b586cd0fa2158c3ef80130f920ccc3e3800d07fa00c400284cd005608041b1800b0e3222d40c882ce801b248400f835b006e24a44928115090a24b4210823d0f2200341598029004900f6492803d124e0004495403d924624ac493892f0a8a0e740fd403b988e30cc318400f986602e2006c6cd032e0664007800c8073005c0b940379246248432d8926806b24ac317401d9a5a0072004cd35001100ae015892a8037223c00d4027802e0562010c027004100c631a892a805f24bc4668754803f249c49a802f125e1dbc416884b126a200c490892b0ae200bc0fd87a50be5005e00b801e805f2484491892b0ad600bc2438926805f24ac4928001124d003e101878909990036492800d001d00b64928421005a01fc1b08216805715140fd4027804619e2012c2730b7d008654c80211241008e54c8795124100864918aaf0ada12a200fc50f0361007669a842a8037186444a810a802f18ac00b40198a061462004cd610861001e6b0850a800b073c4954003924624bc001893500021dbc42588030a8a07ea001c931125e248c0018005125a0cb40048933016e103401f8261040e00042a2808b03f500164968931000a002449980030c4a0da408a835b090a17d4000832d06ba00fc20680070bd60c64165834108f60e244298632800b0024499800306d224b4498832d06ba00aa001c923125e24c40048933000224a400180190152101431e81d70d960014188803512590016002805112590066000892f1246000c00282b91259001649488f107e61b842a280dd0fa6223c38f8363066a) (q (ReplayFast.packedGroup 2 0x24842b585350d9a24b444787d306c6022c2068207045e0a3c108875a801703ac0154007925e24cc46680051246151419a89210ad6053429a86cd054e06ec3ae80070e121f24267877b06de0abc1568057024a049c18081e90471002649580011242248c2b58005111e002400582110de5002e491892f0a8a) (ReplayFast.packedGroup 1 0x124e00044958003124a18ba000c927125618dc4968931001208f4000892b125e248c2a28073001606ec0038001000a1c74492892b0a8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080004009000000408000000000000000080009400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080004009000000408000000000000000080009400000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080004009000000408000000000000000080009400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 84, 87, 103, 171, 178, 204, 207, 218, 235, 250] 0x400080004009000000408000000000000000080009400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)

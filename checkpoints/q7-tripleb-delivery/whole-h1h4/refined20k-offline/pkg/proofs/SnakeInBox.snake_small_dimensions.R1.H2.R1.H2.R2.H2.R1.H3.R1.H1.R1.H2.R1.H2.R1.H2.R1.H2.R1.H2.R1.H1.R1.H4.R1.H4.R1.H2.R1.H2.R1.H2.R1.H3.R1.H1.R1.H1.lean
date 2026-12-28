import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b43584d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdc5b124a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10c145) (leaf 0xbd5732e4)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1a233c668cb)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722644b889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe7dc838e)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19224444809) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xda17426845) (leaf 0x121812)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x15222414809)) (.fork (leaf 0x1161a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x103e00260)) (leaf 0x1ea3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21bc3582f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2ec4f89b)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa25449815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe2dbe24e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de39c718c7)) (.fork (leaf 0x2022043e879) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc4d82302)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x5d03a)) (.fork (leaf 0x16629451883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfedf625e)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb4561234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x112a23)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12b826)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd45a1246)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10a60d264)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 10 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac2682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x13625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x101153) (leaf 0xdf5b736c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d239c71867)) (.fork (leaf 0x104a07) (leaf 0x13d84a))) (.fork (.fork (leaf 0x101147) (leaf 0xc157b2f4)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x20238460881)) (.fork (leaf 0x1c22844f899) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xfb5ef3dc)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12a824)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x122894)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x106e06262)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1288a0)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12622c41803) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1308b0)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d2394718a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x126645274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb8569236)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2844f81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c8a8)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de39c5786f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc5582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23646a899)) (.fork (leaf 0xda1ac3282d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3cc71873)) (.fork (leaf 0x340580a012223846010) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdd5b324a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x106a0b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbf57723a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023f478881)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf95eb25a)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe9dcc252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x11e23445883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xce595242)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x151872))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x105603262)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1de1bc35867) (leaf 0x115623444))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de39c578a7)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x10e195) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043c841) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc6d8623e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xffdf825e)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d432835) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb6565234)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d81f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf15db256)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x104169) (leaf 0x133836)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x10316d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2bc4f88f)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xe0dba24c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021fc3783f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc357f23c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x87)) (.fork (leaf 0x14227c48821) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda19422825) (leaf 0xfcdf225c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x2023846f8d9)) (.fork (leaf 0xfa1d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb255d2b8)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd259d338)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d416825)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021c43786d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe6dc6250)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c728a9)) (.fork (leaf 0x18624c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xca58d240)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x102dfe260)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239462865)) (.fork (leaf 0xf21dc39837) (leaf 0x128649276))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023c4748b1)) (.fork (leaf 0x16224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x12581a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x17a2c45688d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10de14426)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1b435865) (leaf 0x110619268))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63d479873)) (.fork (leaf 0x1a228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdcdb224a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1dc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11d80a)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc78881)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf85e925a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61dc39853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1298a2)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19226444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xcd593242)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x131832)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xde1ac3384f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17a2d4568a5)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xe35bf24e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c71867)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11f88e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7506a)) (.fork (leaf 0x16629c51883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xff5f725e)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ea1d439835) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb5563234)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4d897) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf05d9256)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15e27c4888f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd55a3246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xda1ac1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10ae0e264)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0xda1942682d) (leaf 0x13583a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c45788f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a625c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe05b924c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021f43685d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e88c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x85)) (.fork (leaf 0x1822844f891) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xfbdf03de)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb155b2b4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b627c4d893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xecdd2254)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19626c45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd159b244)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x152874))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba354668c5)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe65c5250)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x18622c41803) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1025fd260)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da39471865)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b846))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb956b236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf45e1258)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd95ab248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x185703604))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10d613424)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43584d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13625449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdedb624c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc05792f0)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e460881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xfadee25c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728e3)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeadce252)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239464869)) (.fork (leaf 0x19623445883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xcf597242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17a2ec568ab)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x115195) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe45c1380)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x20220438841) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc758730c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1005f93f0)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11b806)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2844f897) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf25dd256)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc214426849) (leaf 0x124898)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc558a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21bc35867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3545a895)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2644a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12789e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc3d802fe)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12f82e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1cc32855) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb355f2bc)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xee5d53a8)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3946686d)) (.fork (leaf 0x19a2b44688b) (leaf 0x141852))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x123816)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x15a29416825)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x109e0c264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021c434851) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c678c7)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13225c4a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe75c7250)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xcb58f240)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b452825) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1035ff260)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1dc39867) (leaf 0x12964b276))) (.fork (.fork (leaf 0x102145) (leaf 0xbc5712e0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12d82a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224446889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdbdb024a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1942a845)) (.fork (leaf 0x17a2c45682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10e615428)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b43582d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16228448889) (leaf 0x143856))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xdc5b1360)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13c848))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbdd742e6)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xf7de825a)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61d439853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x129822)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x121892)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x19222424809)) (.fork (leaf 0x15e2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x103e003fe)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfe1bc35867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f636c5d89b)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe2dbe37a)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c718a7)) (.fork (leaf 0x2022043e861) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11f80e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x72064)) (.fork (leaf 0x1c629451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfedf63ea)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb4d62234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x11219b) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12b8a6)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3345686d)) (.fork (leaf 0x15e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd4da2246)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10a60d418)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 12 1 2 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0xfa1b43282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0x108153) (leaf 0xdfdb824c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021f43a86d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10c147) (leaf 0x11e80c)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xfbdf025c)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb0d5a2b2)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15626c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x107607262)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe5dc4250)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x120810)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x101dfc260)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239471865)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf3de0258)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd8daa248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3cc59873)) (.fork (leaf 0x12e25449883) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12689c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbfd782ee)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023e478881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12e82c)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc6d8d3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xea5cd252)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23a472869)) (.fork (leaf 0x13623445883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xced96242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15229c52889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x105e04262)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1622bc568ab)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x111195) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe45c124e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ce38c53867)) (.fork (leaf 0x20220438861) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc758723e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xffdf83ee)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x125643274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb6d66234)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4b88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf1ddc256)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e27c4788b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b45588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x1338b6)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x10616d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5788f)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba15429845) (leaf 0x12781e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021fc2f83f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4e01c)) (.fork (leaf 0x1822844f821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfcdf23e2)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2444688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xd2d9e33a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda19416825)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10960b414)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021c436869) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be35c678c7)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10d197) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc638a)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x18628c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xcad8e240)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239452865)) (.fork (leaf 0xf21dc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbbd702de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x107151) (leaf 0xdb5af24a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xda19426845)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10e615266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646a8c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb2362)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d88a)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc60881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf8dea25a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe95cb252)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e23a472869)) (.fork (leaf 0x1922a444809) (leaf 0x140850))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xcdd94242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1318b2)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da394568a5)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xe35bf37c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043c861) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc658523e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x79072)) (.fork (leaf 0x1c629c51883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xff5f73ec)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb5d64234)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f89b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf0dda256)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23bc738af)) (.fork (leaf 0x19e27c4888f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd5da4246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45582b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16626c49883) (leaf 0x144858))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe05b9370)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de3a473867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x7)) (.fork (leaf 0x1c22844f891) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xfc5f13e0)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x116a2b)) (.fork (leaf 0xf21d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xed5d3254)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xd1d9c244)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a452889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3546685d)) (.fork (leaf 0x108a0f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da394668c5)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe65c5388)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728c9)) (.fork (leaf 0x14624c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc9d8c240)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x12620c09803)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1025fd3f8)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21dc39867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb9d6c236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf4de2258)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023c4778d1)) (.fork (leaf 0x14224447889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd9dac248)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b45282d) (leaf 0x15687c))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10de14266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1b43582d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63dc79873)) (.fork (leaf 0x16625449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xdf5b724c)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1d239c718c7)) (.fork (leaf 0x102a03) (leaf 0x12de54278))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xc0d7a2f2)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c460881)) (.fork (leaf 0x1822844f899) (leaf 0x14c868))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xfb5ef25c)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc728e3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1d239454869)) (.fork (leaf 0x13623c45883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x122814)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x106605262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac2782f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2644b893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x128820)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c53867)) (.fork (leaf 0x20220430841) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x130830)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d2394718c5)) (.fork (leaf 0xfa1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb7d68236)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12c828)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x142854))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd7da8248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc5588b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x10ce12266)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f636c6585b)) (.fork (leaf 0xe21bc3584f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1be35c4f897)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689510))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe25bd24e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239c53867)) (.fork (leaf 0x2022043f879) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc4581300)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x5b036)) (.fork (leaf 0x14e29451883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfe5f525e)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e639c728e3)) (.fork (leaf 0xea1cc32835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11a804)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeedd63aa)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123896)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1941a825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x109e0c416)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee39c6b8c7)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe75c738c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcbd9031e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1322240c809)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x150870))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff3fc)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x105145) (leaf 0xbcd722e2)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12d8aa)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb035e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde19c27847)) (.fork (leaf 0x17a2b45288d) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x134838)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140e2f084cc8a0325ac49b88e112f513fe33a84f689fb1dec51e877e89f7266c0418227016d13e6434886b067913de3c5878506b113d64ac89a689b7120422444838906267a269c7f709a5135e184830b0671135625f87d309a71fec1ac44d18c4e10a41fd42ab85560ce2267c99f0902022c0f644cd8b9221ac2d444cb8c5a28a431344c981ba037c1ab44c7929e24fc22744c58f2e1e6c19e44c3933e07dc4f181f289830dfc3fb87f0897f1f3c16087d2897b0c1425dc30105fa0ce2183c07b01650c16156835c85cb0c1c182833885bf0b7c17283568973381c70b441b8836318a25bc41b18c112d620d8c5e8967106c62e44b18836316a1cec39d16f512be1ce8b78895b0e745bb44ab873a2dd2254c39d16e50f9e1f38b6c894f0f9c5b544a587ce2da2251c3e716cd12861f38b648807100c5a7449f88062d3224dc403169512662018b48892b100c5a34435886a2bd2249c43515e5124621a8af0891710d457743e987d22b5a20bc417158d122620b8ac48833106455c43db88322ada1dacaa9076a0f6c54d447d876a2a5a23bc9950b7d11964cc853888b72654293428f932e0a3a02bc99700ad00fe4c9803e88af0a9c1fd435d86ba0d32226c62d143618aa220c5c70c5510f631885b50c1110ee2ca8597136510e61b1851f0f46146221bc0d31339106e62b800118b100ae4ce80d100560352207c07b00e505960b2860a88072d0c1c18b4487cf2d845b181298252267a1eccb5113ba2d4a1d9cb7d0bce2dfa1cecb6f071a2dc2005caf9001610cc21a8b2b073a2b9c57a8b0500162cb45858b14873b2c7458d8add13aa2b7a005c437087210d457b843315d2106c56d8417159a103c1d983d907ce100c1ce800b1c2a384c52e400b801629aa1cec39d14f1100e2018a8287cf0f9c54843d987b22a821d9c3b31561103e2078abe88732be4584443796162c621dac3b5150a0d7c54343b5876a2a2221acaeb070a2bb2219c3e908362b621f4c433086a0fa41ed83b515562ab45528a9915362a54544815f150d10d620c8aba8867105c564441b883610642078abc8837105c56544199566000c55a441795820d8c561440f87660fa455743b387b20ecc54f43d987ce0f6454743e788060f9c54044038806103c7098e1114b5103e0058a6888070e7453b43e987660f6c54e43b387b20ecc54643d987ce0f6453f43e787ce0fa47088e0f14b10fa60058a6687cf0e7453a43db87660ed454543b387b20ecc53e43d987b20f6c7078e0d14ad0f6e0058a6487b30e7453943b5876629ec1da83d91c16382452943d9801629821dac39d14dd0ece1d983b51c1a382c52a43b58016298a1d9ca71073b265c536400b9326297a004c009142a002a1cdc0091426002a1cbc0091422002a1c9c009141e002a1c8c009141a002a003c00913f2002a002c0051386001a1c6c0051382001a1c2c005137e001a001c005137a001a000c0011376000a1c1c0011372000a1b1c001136e000a1afc001136a000a1acc999132a26ba1abc997132626b219ec995133226aa19cc993132e26a219bc00b1322002218ec00b131e0022189c00b131a002217dc00b130e002217cc98100150bde4bf800a85e3259400542e992c6002a171c8f900150b8647b800a85af216c00542cd90b2002a165c71b000d0b1638c800685831c5400342af8e22001a154c70f000d0a8e386800685431b7c001429f8db6000a14ec6d900050a6e2ed80068533176400342978bae001a14ac5d5000d0a4e2e980068503173c003427f8b9a001a13cc5cb000d09de2d3800284eb169400142698b46000a132c59f0005098e2a7800684bf1534003425d8a96001a12dc549000d095e2a3800684ab151400342538a86001a119c541000d083e29f8006840f14f400341cd8a2e000a0e5c511000507262868002838b142c00141c38a0e001a0dfc505000d06f628180068377140400341b189fe001a0c6c4fd000d062e27d8006830b13e4003417f89ee001a0bdc4f5000d05de26b800282e31354001416989a6000a0b3c4d10005058e267800282c3132c001415f8992000a0aec007098e00120abc007098a001209dc00709860012099c00709820012098c007097e0012097c007097a0012096c00309760002095c0030972000208dc003096e000208cc003096a000208bc0030966000208ac00309620002089c009095a002a084c0090952002a080c009094e002a07ec009094a002a07dc0090942002a07cc009093e002a067c4990011032e24a8008818f124c00440c388720022060c383001102c614f8004814b0a7400240a385360012050c2990009027e14a8004813b097c000409b84ba000204cc25b0001025e0998004812b04b4002409381fa0002048c0fb0001023e052800480e3028c002406f81420012036c09f000901ae04d800480d302640024067812e0012032c0950009018e049800480c301c4000405f80de000202ec06d0001016e0348004808f019c002404580ca001201ec063000900d60308004805f017c002402b80ba0012014c05b0009009e0158000804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c12c41f583ea267a1fdc3fb134922ce1cd897a915f24944d348a78012260a44fc921134d1ac635889a0913b24ac4d3489b924e269a44cc923134d0346068899c912f112c4d346b3843a268210fc21f13411aa61b185188b0316044ce45898b1226722c1c5831339161635989a0893716144ce44918d5226821e9c00909390f361e683d31361106624d849116722cec5988b2f1616266c0728b1b16422c3c57c8418892312445858b0f15f2106244ac18f1127091411046ad9a2e1ab468c488b93421aac51786ae91130ad415d8338910f0da4415834e910b1c24282488392ee0d2a440cbaf0c722ec243fc8470e421dfa43ec0090939035606a899c89b30d7c39184ef09b11106318844090f7132c33e863506b121e6404880f136521de1fc89a48fcb1f94553446188c2376a43ac4611bb112462488b268f871f0c56947b38f662b82439c19b0f3d21c60ea89df03b10b9e66382e719911e7e1b183010f3d21be4d2840908520fe2436cd170ffa3462433c4bb06c20d4a432cc3d049230ea431cc0f17d62fca430ccc70f1a332242fc95b12b20a241df485b8d961aa242cc55b0d51214e35d86aa9093049c1de484589ae114a41dc99f03ea1ee41de80670e2120e63bf84fd0e160eea3b3c4f70ece0d62416c937126626ca414c9a304e611cc1cf48278ff21fd44d948158f321e74408c4db134d20364d1826f078e0e8a367c99b0176271c05b45bd933e07ec0fa4433885e04f41fe440389ba1d42124c6cf134209244cf41af835e06b419c43e98b7a269a1f3c1110dbd0f664d18407073d0e761af84d880170f64406839d07ce105c5af840300162be41f48b0116162c4a005cb0b08662c54594800b168120361d98b8887b32e6c5cc880d07b22e2a406c41716b6129c257849f87662e1a20bc49f101a1244594841708662c5a406cb3f09222c9458d8b1d167a2cc44eb8b2e8923105c5858b1288330ed457e4417876a0fa458143b589222034408841708321f941da48118f862b52406c7b315c51f9655184f315491f86624800718951f7e641800519091f76648872519251f363e6899d1a960dfc6a647cd9a96214c6a646bd934636ac2058dac88c31af46eb84611ba91af635e89a6892737dc1cd8df8886b37fc0048e0088670fa458384350f6610cc57343e989261f343e183e88f9b1ecc57247c3959e266c0428ad08f7b31d43858c768f7307b44cf47b395ba023456f47a39982335466b8cc7199232ec5038cb28f3f01f403947938b8e18a23b9c0b3016e00f407483568ecf1bac3ac4763906a20cc4d9475f825202340f643d19b1e0f446c8475d8c4e19f40e183588eb71f3452387d48e7b2674129825f0b0519de33c86770ac119f6311827f0c4d19e633c867d09ed1bc64cf811f0de11ce64d38921148e24a20fbc1f7133d074e047806d03a5115e4d2842508ad118623089a28e5f0dec1a7471b8322064c19c4719899200e405a440d880210344d847178e121fc2235c46b0402075238ac12503d91c4e0c980728e230f1c1e483568e1f214c4ce470d933a161410785808deb117422945458fe215143f346f183fa07d204ac1ed03e60254377c1ff06ad1bb604180b28dd3203440883588dcf19044d946df83a627340eb440b88162692085c10b0a911b764d283f9140a0fca36dc839108a26ca105cbff0416300236cc7bf19dd1b56328864f136514f63dc853c8da31c9c19e46c18b920cf235ecdd51282375a35bc62b143218a2356c80510020d62340c8bd118226ca2dfc8490b7d19fe5da8bca8cf72ffc1018c008cdf17842864667908e2092332c6eb06b1198e382862f8fe2287c3f540d781ae2672310c9a10bc61aca30fc20706b118764d284250bfd186e47883f08c271c2447785428c232694307c4270bfd086610c89a08b7f1b4c2df43f187e22692306c9a5084a0fc22ffc3f1134917ce6df83931b8117764f982188a8b094c2a245b98e1225642dc40d9933a093406c45db81b226722ecc3590dd61f5a2ebc8430a0d034e4ce89d301a517564928a331255158e1a78a09069514de2b189a4811b023429b899c8ba733ac67f45d19aae0e446ac45cd9bc217322e7ca0b089d165e2cb8dea8b9b165c6f445cb8bc2172428d45bf92e2260a2dec45113e211222ddc97312aa1b444c142938c0a0a4c30145b98ad21f9a2dbc6fb0fdd16ce4d384810a8116c62f186c50c6618aa2d6c6330c6e26ca2d2c3930b49169e6c783cb1b2116961ff83c3083a10fa2d1c8f507e116863c08a1b0efd167e3a88a410e9d165e6f283971bcd1656330865f067915a63d985688b171ab451986b28b0f21043f745698f620cf22b1c8e307e515863c387891365153e3018a2b0c0115364a889571365152e38087768a930e8c4fe83a48a83269c0ca85408a8f1fbc52487e88a8b0b2c1ac420997fe082460045438ef229043bb421b843626822a0c45f089d085e10b89a08a7f1b2c356453d8f6e0cf2246c3970919044608889a2811b02344cf45398e3e1b943a8452b86b213dc37d877e8563268c1cf83a7012e0f1c1ab42ab85620aaa293c4df0c6a182a292c7e7055e1fb228dc3830cb616bc2d44517824e0eda28ac93f1245144e4cd822700f202da288c64b0c9e134a287c9a1044e067410e450d8b92188a285c7050fcd141e3f78a3f0fd914164ac87990fcd) (ReplayFast.packedGroup 6 0x1dda4dbc6611332265c2ca49b581ee03d44d846af892228b435749af8342067c4be45ef8bde17b419e45f18be222d24d6c141067126ae47486370c4d26a6121822085531ddc3bd82a90eb926662f585e90679265e26e839c932b00c43764991849202342c0498f829a1aec2f38584931b101c4c5452f8a5e14624c5c8b513d20fea376c99b04621bb24c4c23d049e26c2363c6c70d72162a4c3c1ab03520ce24c2c26d04c1048609088b882eb05d40bc83569307117422945bf80f216fa4c0c3f3080e268a4bfc5530d5125f615e82bf067120c641587ce8d8726842f186bb0d6114062038456873720c41cd86c30a0125ee4cd80bb139e02d24bcc081016d25d66b88d8492e335c46c044b59aca350c25a496b9a3a34ba4b4c7bd1a19259e6798d0c92cb33cc68348f1999a338a46fc48b196d23766518cb68fc3328c65e47dd8fc21f7246dcc05183523666028c2091af17cc5f748d397b22fba468cbd917e912a62548bca87670ecc5d348cf971e2e9a432c3b3174121665c78ba090af1f7c4788d1e8fbf1ef446f8d088f7b1ef446e8cf48f7b12c446d8ce4896312944328cce894b122c3ef8cb889171ef424584a5096231b23dec7bd1949122e429848b11b230ca429c71911ae307238cc6bd11a6301a35ec5f311a22fc22f9c5f3119e2f6a2f9c4a910b22f32254c4a109522eda250c3b309422e8a207c36300220b9420743b3892a0ecc5c8452d829a26840a888528a53006400b8719133501ce1b1807b034a01ca25cc6c3073620d4470894b12f5123e42b852c88fb25e4294427d891e09f2020c48f00810ed61da8b2108fa1af459b4495876a125425c8b2288c317cc23048f791ee118247dc5f311f5258e47b88fa92c336346ce495b9b1636724aacd8d1b35253e6c58d9a929b35ac6be49499ad635ea4a3cd3b0f65250e68a8d2a9283344c695493d9a2a34a249dcd131a5124e66758d00926f33b467f492f99863362495ccc519b124a66628cda924f12cc657441b984e106a492cc290835248e5fd8c1092432ff4609491797a62f92005c00b1785240e0058bc0876b240c1da8afe92072bec58844359bde10d2257cded0869129e6f78df2893f37b46f94417882e2eaa244c4171751002e20b800b175910662448b92882f240c24f84af094e106420b8b5c920712245cb48fd89122e5221acdf10869165e6f1859688c3374c23048fb9ba2118243acdcf10e923e66e688748be736a42f948f79b4e17ca3f2cda50fc91f366d187e48f8736843e147b39a921eca25bcd47096d17466a285d10f9a35422e8c5d11ab923c668288df99e2237667088db9996219665a87df8f7a3282259cc73096512b663884ac895731bc25547dd98d612923dec4b10fba1f7c63487bd18f11f7e3ef8c868fbb1f7464a441b9872106a251cc370945126661a84988fc330c424544b191b212c43f08c2f10ca30fa3f0c7e11899236660c88d79806234e5f688d197ae233e5e48859976612a65cf84a187662e3224acb3508f90ece35e83b3095212845aa8b3309290ece1d98b808d7b2c7c25ccafb16190f6e54a83da89272a4c1ed4435897210d42498dfc886b10d470244b989721af42498dfa8d7b10d470145f38be636f435e8db28be717cc6e347e58fca36ec35e8db08fcb17cc6e247c38f8636e435e8dae8f8717cc6e147b38f661f346aa47b38ba2358225bc4b70f9a354a25bc5d11abd12d625a87cd1a9d12d62e88d5a896712cc25a87bd190112d63ef8c8e89671f7464e44ad895a12cc3de8c7e89671f7c64644ad8fba326a255c4ab095a1ef463e44ad8fbe322a255c7dd1931129625284ab0f7a31ea255c7df191112963ee8c968837106c2528865188d12963f08c54894712dc25188651889128e3f08c52893312d424c8865188512663f08c50891712cc24588651881122e3f08c4e89131224256841916b21292244c3b3170911f623e84ab094612645ab447d87662e0a1edc48b0f661f0c24483db08fa1f92389cdb5085236da373c7f90fea1b9c2694095812a267a370c36301161c4a07fc3830296048407f451d80021cac38186e08a330d8c28e85188a430d8c29085188f2718c43c9481386c601e4039470f93421b2c42c437f90260dfc387481390260d42466c383020a03fa465c363011601ca464c9a112ee2162463c1a3048a054c11045bf86c61c4a085c9a30792042a0a4c3830292048c07f4009801216fa28bc95912b6145c4cf45bb801216ea0f6c99f075e0ec40f644cd87061332281c3830a05136e26d89a68873157432a8438893b10ac0048379093908764d0821913ce0872227c44f134d034e06980d68a9315244d145cb90d6172a2c5c58b1341029e1c280a6918b113c4d348c38892269a228c451134d1b5e00386d69183000437048bd872623f245dc39712d11c76002871c892f0e6c24b40b7816e266a357c6af13411aae35589a08aa30e142a84465811a1192130c00104c11426001850890bb0e4442e439f873e268a45cc38301fd177e1c685de916f0d8c03940bb8176266a059c0b3133502d605a899a817302e44cd402d86be00b21d3c3a713450e8e1d189a287430e844d143a5874a268a09ac38d026910fe1c9843e87f30fe44d248b587e626921fbc3f713490fd61fa89a48b530e0c2d441f183e2267a0f9c1f3133d07be0f7899e84b3))) (q (q (ReplayFast.packedGroup 6 0x7c2592c23103a12c8e083839e9643268432b86bb11152c7e11b81d0963309344cf471790821c5a383c7050e0e0efa58bc03906ad2c5619e84f90e0a1c9c4604b1392b224b2535c55b14d6266a032c43700ca0342588c86119a10c0e1b08303140506ee3ac81bb058a0d62587c55513b92c364d384870f56226a549c0b300d602d2364c6c915252c2607080e3136126ee36589ba8897269c22e844a9053268c2038828892b0ed424a8abf16352c1e22f8a9c960b12ec50f44ed8aae17ac2768996955f23bc2868aaf0a852a3e069833b15ad14fe2ad853e8127024c1db4a5791d21e2452e44939346124c5474a558926295a508c493142123de24988f6928f29544a344b59ac6295425a47c389261f0a2e8ca550ba123f638988fc8fbb294c3ee448b8e26294c1ed848b197912ae52984aa8e331c4c1ed8719184112b652984ac924f294c49344898e26122220cc71308310ece1ed87130765105e38984168f7b0f6c52987130f7a341a252c71314a60f6c25248df87b61c4c52988de91af1c4c1ed88d68d7b1c4c1ed86bc8fbf0f6c52987130fbd12c61ed871314a612c4671486587b61c4c43248538e260f6c4294b0387b61c4c38c8c1a89531c4c1ed84a889431c4c1ed84a0892b1c4c1ed8494876b1c4c1ed83b48be71c4c1ed85f317e9245e005891692d31c4c52983db12d1258e249896288c3124c23048fb892623ea3f2c4930fc91f3624987cc929b358c4a649499ac6252225bca55096d1ece52a8d3d0f652c066b18d6695ff358c6b44afd890a108c1be825107a52bee09288b890b7216c4d04af793360d9453f4af5867a1e9c37287ce95e7054c0aa833895e319ec60649c58172271405b4aef8e06299a576c7d1146a1f4a3d3c7a50f4e0cf2575c9a5085e053c2ff4ae993360d9401980b295cf13c44778776851b0a343f8421d9342089c10e4ae58d9618b210fc9a1029a090c10f4ae3934209143594ae187b61c4c25088810cfd2b7e208814511692b763968adb9082209256cc083010a1f3a56bc99b016a273405c41d980fe07fc0ec4415821e1052537c47314dd105601d841502d52b561738cbb193e329a566c59711f217345664ad38e3e1c8c19e4ad1844e0872565c0831335240e42788410ac5002e389890315a22e745678acb00152b46244800a959f05f45c5471396a204445a944938e2626921edc3db09c2124a566cdf508692b2e20c8416819f0edc1dc80cf141d2b260a28ac7884a0ff2562c55909d6265a561c99b045200c40594ac1884a0eda4cac99b132a298255fcb3101ca2cba55ec36106a92aee2aa855906792ae6018802c956f06140de858286d7266c1b580f7016d2ad621383fc91631c24458440b8816268a559c26d15630a241304aaf8e060cf2556c6310b8e18922c8c45508a5163e2c8858f13652aae4d281451553102445a4aa784962672525c4f714952a96094844c949329243ac4aa388521dea550c95914f92a7e3c588e2953b12042294a9b811601ca54cc6310b6a10f450b860a80eb021c03a4a9787fe26c2518c9a1048628c212ec23304ba160a54ac63106b1289e3f38a270fe2094c1ac4a938c66189a548c38306792a3e6c4896114222a362d38d9695171b8c4604a6f810629ba12ac255040e160a544cd831b252a1e2368496950b342c69043b596160ed2541c4e1016506060c080ef04b12a066538cba94ff02dc01e80b282fb2ebc0be8bb094fb134c31785070dfe14cc1ac49ff877227fc1de4a7b89e221341548a798ff614cc3f64a779ae6360a4c9c07f0e2109ee379899304f5083603f820d10e129d624f84ae94e72ebc3238bb094e301e44384a6f821e0742536c45f08a529ae06f899c8dd3345c3748d1884c7094c10387d284af098c12b87d294d3043c1d2425b8fae096c3e74a678dca2302532c2b905660ce2531c1a3034a0ce2530c19903360ce252fc089014d29763bd8a3b0ef9296e273877a91c7137c471875494b32ebc31f8bb094af35fc2d3894f1b0e365c5084a559a7e20dc6a04a5398ca1bcc6334a0f878a283a527c7f104a61f9a111c22b044626c2526c5ab0b51292e1ac87670dd6292650b8756948f13c44ce4a458c6218b431285e70b4503b65988b2f01da03cc1ab4a3f8b520cf251ecd0f1a4901d603a88b69473349469b4a37934a0adc4ea4a31829a085a515c42507f50a2e1458260945306340bd8582944f1bec3f882c50f01289627b83590df61e0250fc361069906c630181b10c11286e5128604942b35dc6c38d9694270dec1a54a1192c61f342cb88f9093e17342574a0f878626c216ac2d505b20d2a506c2451339280e1a88a030699282e5ee8bf29317262c4d247558ea628d43aa4a098a3e1aa24ecc9a5084e2762502c4f10c25280629187d893fb137419e49f98df60d624fbc001067927ce26983590df61fc24f8c36106a106ee3a881bb0eb1176626a84d30a4617624f4c4d306b21bac3ea49e7934a05144f0c9a508121b72219c409086527564ea89a493bb14d435449d9934a05342ff49d793460ffc22a89b093ab053421785fe93a3107c1ff83fa939f2684111823b0d65271e1ac84d30a461f5223ac4751345270e4ce824501a1270635d8620937f07c44f081f2873b0cf42f7839c937b06ac0d4897c93771aec2f186b485d30ba44d9460f827a183a4dcc429084a) (ReplayFast.packedGroup 6 0x162a623c3d70b291956692865498832ce46c3472b8e561cb419e436f86de31024d6c1471359311646d87dc988704142a44c4180720b3a61fcaf3116930f6277877c98771bf43be4c3997aa19ec5ee8b44986f117c0eb4c35848a051411482209867117c29d459d832e28cc518459b96622cbc2ce859b136530c61bd834e86a70dec1a94c2f95f2267458e8abf094130b6186834a81ff041c07f449595f21252615cbdf17e62f62614c4f1109a1e0a613c8470f0529a65808cbe942b117422589f508a119565b78a148a77268c2048a6888fb0d841a8446588ca116c23e853a8ca7194c32a833c98430d3c1a588370f6a1f5a60ec82b0fad179639485e487eb10441fa4c1b829a26a260cc08501061f42609c14b029e135a608c37506b60d3a607c1470282135a406c9a304de20344ef83a694a7268c1ab82710561222e4d086571115233624c8c09183d215e4df8d728e2704141cf45d1824a23321edcaff0ba21c4c52983db10ae34d224ccaff09311f7657f87dc89472bfc251492595fe249220dcaff0835129657f84a491bf2bfc46f44b195fe12c2603c93f0f9d30164d18339020a268c3888548954710945514c03809e00b2600c847055125ee4cd803712f52ffe4d2840907ed2ff609383c083cf079c0f18870844b08944d44a11934e24fc3cc88ae926f0adc21783f082f3329c66087a3125233a449b8cfb1276343c5ac8d25129e2dbc0bc8a108a2b269c3d0851497f7269c4bb8bf58f56227a5f8c9a3021a0f241d2476789ee1d9c26f875497df11cc0e84b6789d22d9a5f6c5c70c7618aa5f2c9a50822051445a4bdb89e21b2c33e4791998e1e446644bd98cf630225a9c1b116a618225ebc72d09de1dda5e6c3ab1afd2f2e009800f09ad2f263fd82070fd92f0e4d28a2b13ca18725e0c60b142f285c3044ba98266055c4f444cd899a2ea42d44bbf94f227ca5dec6b90d7e26ca5dbc4e90c6a189a5dacba707cd2ece4bb865713752eb603f80bc812f025c1d34bab8a6a160252fc07f14bd2ea60948ac0974f08040fd89b080cf022403345198a6214625d1c2370d6119764cf81fd023e07d232dc65b0cba0cf25d0c99b01ba2d5a1b6c37306d92e7e3e386a89737269c3da889e97331bac40387d4815726741bd8051005a02ac21b4aff985a08dc615441795fe105c4f68ba4882f105c5de49ed975e2ec44f68b9c972f0bfc50f4b95844a051444a4b938b2616641ac4b9183222bea5c7c083046207440e7c9ef039d19661aa836706b626c2183c99b060e0ce2142c28504c1112632b8659133e269c24082ff0891290e2a9855706791fa63f38a430fd101b6427834a80c701ac0368063014d2e360a6822097132684114821a8bbb09241228a470c4d086e4d085dd043526a60c789a8970f1ec42854b8590da34824ebc4d306b21bfc3f8494d9342089c10c492192422fac5fb42f790561e8441242e985ee0ba2337c8ef0cdd25264bb82188293041c0a440c7818e275a4a3c94712991ece3d9894c89571ecc4a44499893212aa244c48917792bfe20b8bbe929b2bfc4a64b8395fe35e2259c5d11a3a34d2256c4ad14a612cc6584b81895a32b2580c4ad195517462e88b00896f34e425b416589c205925bfc487133d08de11b899a961f089c0a689a8961b1e5428f8b0e95670acc17e8ab2958b1204586409387de024a2f2c5e515891056118841491eb23d41fd4aef8e3e2bba56fcadf1349183e30789a4938327044d04b7d8caa147c4bf46c78d8e26824c6c9a5055a2632424c48110912cf64cd836109f5103e006840e856b0ad455847ad8f5a2c3a1ebc4dd16790f466c78d9107a20f5a357c6af134117a632985af0bd216a2280c5011349116e042845a919f23f4467497992f2266a5bdc99d011203525bcc38306712d965b2899e96ef256444e4b75909e21041a84b73927e226a5b8c40711692dbe69b84b696db13c43114b6b8f3614d42834033933600cc05c4b698f32269a5b3c6350c512d9612284c296c7014406b4b618b8629325afc1a715392d761bd835496b72674122837b01a927264ce80d51392035a5acc9471291272e01880ba80cf267406a89cb0bb5018e031806703a92d5e4cd807f0d9d2d5669089bf960234cc2e8406f937e267a036c06d011e0752035c06b00de075254ac63515292d4e14d835894bf007400d80150dde297a5a8c01d003603b44cd4b4f9a1e28e651c84b6940f331c3c68cc892d7331c5038cc8896b25ac25a46d18e521b425a6c847169713c43bd4b49933a211c2c04b478792047c4ff4143933a091406a413f827e050c19c49c5938a266a075ca0f01d603c43884b4597e630220edc4730106076a24ac99b1616125250ac7cd02f32bfc50a416b806e05e40b54b43841608244d84a5f8992297a377c1fd0ddd118e17f846308a502861db80a10779113e4d38481032a113a3d4c7a90f5a0cf25a0c9a112ee0cf42ca855d09212cfe4d1847304e20ac21e6c0e101c60f342644a97880a2a5a1ebc3d713612cf62f284d88a7f14fc4d04b1389f22c4a59dc7fd09190db61b689b096732bfc6bb4b37884e0ef259ac55f0aba0cf2599c08d0fcd2cae4d0855f0232045459589a0965b012c069426384c61462042c08513352cae35d89990d552ca601c8ad685030a043144b278e0a23024e9c8410c2507d64cf81f513a6)) (q (ReplayFast.packedGroup 6 0x216267fccbf19fb33545dd4cfb89ae204267ac03b06ca02ca4dacb31136a2cba679cc9f19d532d65ea8bdd11a232d2678cd111a4933b63b1885c99d71f844308cac889f117c2274ce98aba3382668cbd50d7a31144c88b02984b06ac6124ccb81ce283a61fc0dd01c2037c6654c359056307450eca1d0fa91fbe1178a0e85e71fec3f74187830e0962176cba705e60bb204ac01d01120252612c99f049a133a31fcbaf0c7e2ec25ccc4e50c4d2ac61848ab085730d64269855081570ae40554939934206744a6492590662e620a4c199029112b649284ac8837106c2564927924a249a2cbc41b124d129e2cb84a6893f165c24f46778cee24e25e7c67719f92eee33b8cfa891312245e74417882e2f3a251cc25094527d65dd89f49847308c4cf4c218ac63082268c40b09a130ce61f89a49767069c61a4ba982ba2ea2515ca2b134924de2ad8bb28bbb24dc4d242438486177259fc01d00322cfa5b0c13d08122ad2587c18f161d1c8e61989a28bc317845b0416582220592276c72309d90a3e385828e88ef044423b4c2b99a2267a46dcc2b133d215e59c8d2110ad1f7646d87dc8cab343c32a4ce787be0f842644ce58e1a13da671c2ff08f92c8e06889c3164533864158ada978f26745848bc7136132864ce8b0901a9308e5f58af11856307e6118c1f09463282596c99d01be2cb25f6c6c517d9337e03c88ca8cf32cc4597867901d9337617f83611405336e03c8b1e912f117c44b42839a4a340c687426185060982370c08b01a1089604580da80fb01f4370413982720892581cb030fb90f8e1f18d8e90a72d64692885299b3257463b4cd39812236251ccd111471039e073899c99a32fac61542ed85da1bba38ccd031a15126638c8498999f0d8425d8a02990b1e2c274878290a332145d446d38da62142666c67f11a1175e09d85d691b7235c33d88da94eb1f343e18a74950b2a1425b4bd199a62f4252acb3914a9332e07189a315fe0ac2664c33914c62bea655cb31165e32ac07649db93460e9c4ed83a090af215c2494cc7882611641b38239092d1d5e37587850ead331649f89a68f231e443ee4679800a2e4a09bc1370cf1330e12680d097b32f644cf4cbd9706361a3c8c87511b51e3e6638cc90f221e3a381c70315cd2c465888bd0997332ec65640f7966203dc5974cb7934611a41e283a0996b267c33d8c0881df03bc0754cb193360f241e689928b7b267c11e85bc995f308c2514c37821e30da378c65d0de12ee65dc89f4995b33445e84cab871a2e4a176c2ed174d329642c867e9947067c0d0833899432c0424c817893df27bc0f743e387c6364264ec67f17bd326e3658b6c90eb19fc46945cd90ea173264ccca91975325e4df8ca71a4232ec6858c9599a22f4467b4c939a162d52648cc1f09312b3633f8bdf17e5214e5b7894f1672361c6cb87cd15990f9642987dc87c70f8c1f28356991f134c512835909ee28ec646c6eb0e39264e56b899b006e264c4e24bc7848210da33cc1a9178d13fe33c84fe99172c2406c4b238492124244ac2271129252e4d1845f164525164a589451365322619e8b7d8a6a2df2643c52f067923c646f84a511e20b9e1738c9e896312c44d14c85943a1762641c367092d320646e88f098ff1b9459342a3855e0a8c3eb4c7d8d02202c38e45d7825e134c29985d698f71fec5764af995f2268a63cc56315d928564d382ff142931de36688a698eb1f7c43684b498e713c433748b9820e22e24efc9df13452efe4268bbe98e311041ac84e510f51bfe37f862e98df16d43054c6d92a626ca635c08d1411319e5ce886518cd1f963f28acc98d314d43f44a7588c221d453a4c67910219fa428c851114d2e460fd81f68c8f096c27b463f8c7e191c1ac428185320a02081c1031721319624384811139314e08188b882ff05fc0de8626826b047c09a4af9821e2be2628c4bf04ae0d625f3c4790b212f4e46f88f080db2104036478f8f1e0d6253ac5970b9a29d247cc8f90b992f164d3845508f2231257fc45508b226c257cc475073d015e279805682f33144629817887b731445e28af907b5124e629849295c32f1457c8ae094ab314c52a48f198a223c2245cbc515f22bfc245471995f22f1438c493998a224e22e9cc510ba50ece57c83b28f7b314457c8bc515fe1ef246fcaf9178a237a46bcaf9178a235a35ecaf9178a1af23efcc51178a2be457f87de90cb2be4432485395f22f144294b0395f22f1458144a995f22f1425444a195f212821dacaf9076919fe5e2867e8be72f1457c85f2922f2f1448b400b978a002c5e98be692d331445e28af915fe25a22cbcc530b2d173662985cc97a331446734bcf978a2f424facbc5179d19de6288ce889ff19dc27f856088a3269c22889f5112d257e4af87e898c7041445c44b1821e117c1cf40e7847e039c5bd44a5978a314457c84a511e231542584acd98a623ec56649918cf62fa2378c99f023e267c0fe86f1132207c2630c6531381317e278870d0551236646c849898bb041c5f74c5b89be0d62600c70d180131664d387a116e5315e0878bee98ab25ac6594c539bba2dfc6ef4c5199ba1e7466f4c4f97f2218a5e3c10502412f165e28197178d2bc64cf8beb17ee2bc20cbc197133d31361b2834c8897269c17f844a93bf0e9c4ef83a298971bbc4384c49846e) (ReplayFast.packedGroup 6 0x106420b86bb17aa125412c459d850e0d5a02ec2b700b914564d3865712ee14522c4c9a70cae24fc44c40638dde018c1ab452d92b21ce2249c9dd109a1c2429a87c70fe503fe0c880fe88af1624510858288670ce438d80fe80bb178c02e40f18dde03c45d34403824e2cda1ccc70b0fd1032e2ad8d2d092a032a11ec23d1721026e41a809a858f27fc2de8a0e80bb017416384568713156c4218388872b1fd426984df0da90e2636882f68523269c32b8b7284f70a4413d431189da2bbc2ca40cb8cf62f5447e841717c22fdc6068caf1602169c6bf89171246165c6cf80cb1716357c61c8c91061f329c3d18cc1177624a468786771286214a13ec53509f106060c08356839f073c58f41c38ec22922065c13d17fd028e23d8b3680bb01744cd409b92da24d4459405d933e070c02e8433133a20ac0e189a70f321bcc2178d7b0806268c1fd838907fe101404d89590146015441584f906c60dec42b40a397f6197c33085950da22c9a04dc42f133a01546c8812701322cdc6ab847b090a022c645405d933e070c4d38799085e124c4cf81c3134e1e6421780cb00aa09345098c3106f6028c04d832104f609f4188830f0116017403080db099202bc1c68b8d106e269c3cc86f31af617fc1fd813d13460e641ca81d10d76195c49f8a1d1a96308426f896d12e61fe43fa86d48927267402a824d14260dec05180d101360c8413d808b1ac5100e39484028867269c4bb855b10860bdc39487270b2a10bc2ff89d507f62bac29686ab13460e241cc83950926210c4d387990132217c6c887390866226a249cd570e36336a219c4f90f5a1f1c5b540cb81962c6c1da88fd082e327c0e189a717d6268c2198b8b1abe2f8c57889d5182a32bc5808d4f18222d0a149c9b1174e08b40ea40cb8386269c4b9896d133e167458d83b511fa105c64f8dc90de610bc6bd89d50bfe0fec60a813d1716357c5f180cb0386269c4ea8c15193e2c6c1da88fd082e10bc2ff813d1716357c5f18aeb07f6267c2ce8d2d1a0637241ba837917d62bc46578b01134610141c483ff1ade36144ac8493142221a44358a430d96263a065c34b0136355c1b18c11069e032c5f58af1195e2c044d1838907fe35bc6c7895916861aec49f8a11052630826c7c24f1b0935de1908a1e852713e43fc87f509ba0a4c6bb4b43885e275460a8aeb1a5a267c0e18d031b92124c127c485049e1272249c3fb07120ffc2028b431ade0e5464f83b511fa105c00585ff027a2e2c6af8be31242165c6cf886d17aa30e46a88c910e36329c04c826d0f4633046778bbb1252343c2e989431a4a2ff45ac8b6f08f62ce44da84931ae626fc6908d0b19ee33ac62288d316162b826c2cd8f193e275460a83b5085e17fc09e8b8b1abe23f420b8be3001624842cb814b15d6367c696886d1a0635fc09389ff08f62c144da8cef1b0a308a6c8c1270775358e6b1830e9b1b169c6c9404d809a0b726a0c14d1a82263a6c5c36506a936165858ae0951335fc2d38a889b0322ec4d94d7d8bce0fc26bdc40b07f528762ec84d3143932262628c889aa7053c6a94d6b88160fda42bc6f3085e0fec6ab840b013235aa164cbcf19ee24a433b893d1a1e342c5ac885685870b0c1648ad69af319344134d778daa134a6b8cd9f0f99047608e8b368dab1b543024d6b85ba1c843c68758807f138401f41a18342204a509c2b714250a4613e82909ad328a455b860680c701fc0314c1f9b3e17fc0bc813d192230e45c58d5e84b3357c5f08af11872307a0b7c16f04b10fd609e83f49acf08dc0594d6589be1d3a6b1c27d0621194e35d86530d5535860ca899e968b2f745a28c909abf233c4408bb89abb13e459348b98296067c09188b89ab71c2c3f340a3813e028c16e4067933a03740334ced823a0f244ff4a4d83fa33b22e2c5c5149935662f385fe9aaf10bc5758d530bfd1b864ce814f02961b8419c4d5586f60d2a6a9c14b067133b608686de8ca301541bd878d05b9070e15b842f0386304c2ff41c3933e06542408a6d134506f632886d5037a070c4138cec9aa310141ff8399174e1b7a6a7c6570d76352a577c86915dd226644d8a51113135364ce80dd16f5352e3558a210d61302660484a299ff2c0467f4241961226c412080da94c329845c64d49934e25dc62c4429885226926a3c99b161630ba6a2ccd50ced350e65988611901350651186b09a7f0d941a64d3d86b60ddc1a84d3b86b6283a641cc83134919162698645104d2ac64be88b485670acc5584b49857a22d2523ca471691320e1568be4894f11bc6414435894e10d251dc7ed14761faa69cc9770ccd34de0cb86571185343627b8d0c99cb26743658721133a156c4238b4d09e2339269ac475127e1142699c725116934560ca82bf1a2a25f2231c19508c528164268a049a631c244268ae69a5f2fac24c4d2b89e21c32694c6cb0bda17bc5218baa98f7148c63d4d1f8e7a095457641bb84b606ec3eb46678ab6199a68ecd21096d30064ce86cb108e30025c4c9a1028a2e2268dcb81197d345626b8cde9a2708fc12c48cb8356232a686c4e90ef928063fd8a009a1313dc51284e914b9341e14c8358947f17bc51f41038282040a257c55b174226720fcc12903f1127e24f84ae90af34945b788569a0b05fc1ac463d96622e4c597463b8c7618f44d94d01876a)))) (q (q (ReplayFast.packedGroup 6 0x9061278287161211a41f040a3934e19441208aef0eda13742ca80a311350ad64ce837b00aa093403280d3134610bc127812707320a2437082b510ed0e666c882dd008e1c4215ac3ff080a266c4ce8b2d16121c443b042a185421d42065c5dd0ab6155c28589a70196197c3d382b50622142c4d385950002354c02f899b133e01e40cb89a3049e049c11e87f3046a267c093842f18220fec41d82c6856b142c4d380cb00ba266c2ab85950002354c32f87a7032e156c4d18813011a0c444cd899f085e0ad4127822d046a0d2c4cf8127109e0dd41638a0f16fe0e641dd483b88f62a5a3f9c99f024e093c4cd842f10e21fcc100835b152e0fea3f9c87114fe07fc3778711050e0eea065c14d182a179c0a5814f0aa6155c28589a300c201746a58237133e340c436852d056a12ec6778beb1b9210bc2808c9f019635ba15ac127049e053c4cd842f056a354c38d8079102621c40ef81e5107629fc1ad8367058d14b64d384f90a590c3e681886d061d1da657f83a08dab041c36f46c7909212041c388c4812f025c1cf43e181c2038c264810d073e0e841f08a968a1710bc28583f08d7f0de423f887c8acf1c24282450b9346304c22f8d61153a267a23cc4d71aa90bae4cd823119e90b262e9893a8517267c0ca8479040207ca13ec8e7177905d637782eb174d05ce09e817502e5026e35f809a84b311fc1c083d2848319443b6875480c301844cd41cf892a357a04ec237039d018636a89a705161ed44bb82b7085e1bfc1fd85ff00c225644d1898d07fe101404e86d5134e01841208709109a13b413e8504813b267402a837b0e12221c608899f165a093406880650dc2023404e85050fd60b743b687fb0ece0e341ab80b1133a0dec02a842f049e2ff423d8bc684831b544d382b7051610bc2ff8a3300c2268c4c689590dfe1ed445782c90daa269c14587b5056e2bac21785ff029601844ac8a33115e268c4c684bb146e1bfc6ac897312da09043638258859326741bd8887133e10bc15b899d0e120dec02a89590f6a093406886e1011a02743f585050ca21f043b6875884b324c44ac884d0e12124c2768aef0ac229e4317833d0f761f1c3e085c51aca27a2120c6d5134e0a2c51980611346263464f89771a5a267c1208b1b0e1215ec2ba85048483269c3da842f056e356457585ff029625641208a110cf628dc60a813d1716106420b8bd517c22c2c24a8d5f17ba2fe44318caf1602002c49085971ade21b425d8cef1a06367c6e48ae117d632d44698c91188a329c67587a319820b22120cb31165e159c2b2859914fa142c42940618daa269c145897700c20adc4ce8c31182210bc2ff83fb13460d9c4ce837b00aa10bc1ff899f049e09345e386e1078a02746c8406180c226344d141798c6a181a030c6d5134e28dc21782b71ab201842ff813d17162bac145814b097633bc60a89a302f2169c64f8d7f0832105c005886d1a06269c6cf89771a5a372435d8bd517c235bc490859704b105e6365858a81471eec3f940618daa269c15b8aeb051610bc2ff814b097604f451b8c1507f61bfc6cf89771a5a28cc6e4868b18222c2c0bc890d134635bc1ff840500c2268c2d3840507fe35bc5c58419082e2c2c24a8d5f17c635fc005842f056e35643da8001013a290c134899f0c12093c6c883c5136a028c5708b1b0af615d453c88b28147327c490859710da33bc6818c2280c3355c02f8061133e093c09380a3163601541bd824d13ba0902051c3ff080a028c2d38c9f1716106420b800b092a357c5f189210b2e35fc4368cef1a062b846114179856e10bc4d387b51a5a268c0bc8b1b06f615ec2ba88870ed21c2c04e899f0fce355c093824d01162dfc03087b88ed3269c28b8651115e1fa43f687690fe505e621782b707f62bac2ff814b1ade169c20283ff193e28dc60a813d1716106420b800b092a357c5f189210b2e35fc43684bb19de340c6cf8dc902f20a1c4cf824f18462b8407689b508f633b20bcc5a70832105c00584951abe2f8c49085971afe21b46818dc9134e145c5088bd517ba2fe44318caf160205e46488cb515c22cc45978b5101e61c446c8899e93bb11ec3dc40a3824e2cc45978b51136a03cc38880a29167149454a47f38f822922145c99b0daa269c51b89771426267415b828b13460d2c1bc8375133e10bc6ac88b3085e0fec20283ff0d762e9c3f948b38d96162a42bc2790c0d1fce575805d046e0ad46ab871b14e11eb649f85d885171b544d38977092a23f420b800b056e10bc2ff813d1716357c5f18921146e30544d1898d193e165c1fd840507fe35bc37f886d06960de41ba8a13163626746818d9f1a5a28cc4b9896d1b92154c2ab868b143e2c2c677828b09f235fc2d387ac8517284c4ce8b0b085e0fec20283ff0bfe04f45758d590696213c4d3879900ba1fcc4ac899f115e284423a8ba710ae00041458a430fe217141ca48579aae1c6c40983e7011a06c45c38a7d10a7171452147f3943e33bc24a88fd082e002c21785ff027a2e2c6af8be31242327c2cb83fb080a0ffc4368a131636340c6cf8d2d1b9235fc2d387ad933e308c0938ae1136a0f143b0c47b0779182e5de860a872b1fe41ca47299946225a37fc40b07f51b564d1805d056e10bc2ff8c130566355c4cf8481035629b22dec4d30dfe0d6212ccbeb133e) (q (ReplayFast.packedGroup 6 0x307e37984b08ccb1f5c129866497ff304c3084bfd85fe1772537c4f111de1432246c8eb09191db6423876c90a7268c204810a8b77266c264885306ad123642a85ba87bf08041ef848c93f708c4537405d93462fc44fd805c912f225c4d347d1825e04ec26987990fa12fee0ab813b157e18f44ce4a0d8cf6267a1cec33d09d60e724f5c4f309e22834068448989122ebc20b8419171627ac5d8435387920d4a363c6c7134d06f632781bc8d7b1b4435e4775822e1dd25fcc79b19d12c1e1bd884f0e12150a33fc195160d12a6254867e8933354c24c48678952219a5e3c02d13491ca639489a6973f04c46864b919aae26925c6c12b1ab92df6694899c94e321045384b779a9e268202ec05d134508f611e899e80c71e5403143f587ea26925a4cb4913492dce4768cd88bab1e5c63f45cf934e173c46142a18baa269a11cc23905410c4612483108137238404d445788ae2672577cd4b13411e963d28aee9687064c66f444f889e269a59bc79b16f90dfe1b4837e81df03bc68b4b3396ee269a52ac9a31ade2952592c4e1016527964d285ff13ca0fea58cc40707f52c5625b886d1a412c0e3798ad88907065c241891511852ba66a986108ca7194c4d04ae3970a12da564ca9508992a1e57985fe913322644d3497992b21fc23f7c99b14fe01323f2cd931b921f921dfc3bf13c60eea1a9c99b078e13244bc82390fdd07be4be8b96811f0adc1a94069811e01a40f74a71909e0d424edc27113b525ee240846281df1ff468c40819346020438889de81d7298c44940e981d603bc074871092f325ec4bc871094c303744bc4065856e019251bc22714c1285e52e815f0ea90d4e1b0835281cb1604072858c93d32ba419c49dd934225dc32b8b2b0ca526ee4d2840713151de642089590e121eac52742c5811a130a157c2af058a1de24dbc40b116926462f388b492bf2e745c58881194923a620e8423161122ce4778c2882e705cc1ab48af8e12256426987f0913b268c1ab826f05611b0e4d086570d8521f64cd803901be02d2433c67f1921218e2e689751b1a1f0a08ec3570e22047217acb330bb50bbe420854a85db242c38741fd83fa07fc17682ef05ea0d5a29ec4f30eed14762af855d09f20cf429e851c90a702044e2483b8f562c52389c71313451fce03d89c48f7b1b1436688268efb0ee40948a3e8eeb172451f476d8e420bda3b0c97708a10a861b882a08db31c843b346bd867a2aec4cb41358e220d5c37781348cff125447e8ba5177230aa328c4690a75104e3e684128c17178c54c45dd86c22d722b3c10312f9094e103825315d9142e6578c15112a267a282cbeb1605129e4ce808b1985126619c897d1805124e4ce8b1d157e2192243c9a30e2214ea0a4c9a5029225f44ec443f934a109c1fc442f993e350a209c8fb11f2127a1f0c5ad0bc60f845de8a1687c3178c2d6860a86d30da44cd4311811a15fc068430f934e25645fd42d19342066c10e42c78e12257a15ac885134d0a862098a86849f1e24474877c848320b46c0420d9342089c0c78ae283072f544cf8beb0cf61ef20c0cb0b1336267458e8abf19a105d60ca899e82db125447e8ba51772216433f8cb517aa1af424c899111b101962048ac880c32bcc44a402d856e142c4d3802d00c201943cc858880cb142c4d3802d13460184217899b00ca142c0168061134e05b432b89ba80cb267402a8b1906f61e641488b7f19da2674032843701be13240b9c711050e0efa0b6c99b005a1aec28589a713460184217899f024e1e6414884870a2e33b40508b370e160a240b6850b134e00b40308657144228dc361416d933a015412684c900ce034c06c871102e6213c046808b0006151c6a984d31ad6178c21e405d821a0f241d0402d8bc600b4030850b134e01744ce8b1906f60154068808d02da25643cc87090fd6159c4d3879915de1dd43b68997136e14b45cf889882db0ad44cf40638e423382029c469091900b6285802d134e2564285802d134e1e64188850b00ba018401689a70f32226424984ed0a5901365268062805b266c4cf8127049e268c030850b134e032c0c08197005a121c163835b02da198432f8389069d00b6217818307ee060c28589a70302198432f819702da268c065899f0cf62f5448b8061161e2fac4918c150f32093c07f85a71afe3724217840b080e10241ff8c9f17160e242cb84191a5a105c5f08bf7181a32bc5808d6f009a1c2c31781cf187232446cf830f19de1b643e487c510ce22741af8053005a165427082a0809b36441e3838707161b7c37781750099060e21783fb133e19ec030850b134e2c3c5f58bd5027a2e2c20c841717c22fdc60689171246305465784ad029e0604330865f02da268c4368d0301fe169c6bf8dc9085e101c64f8389160234b41a584bb19de35bc24a8c1e83030174030899f161e1b2c357416d9346032c4cf8127049e10bc4278375041a065c1638b7f08f606046c8870b05a20a1c3f4808d047a26c454b843f03061bbc261816d07ed08364cf8b0f00ba018436586ae83030f0c1e383c9141e2e9c4c4822d041a0602065c405046a129a051c10f164901761f0899b085e018428580cb133a269c02a899f0f320ad44ac837b049a034404687090a0a1fac20589a3080e028c20283ff01a6017412043e1885e0fea1ccc4751499) (ReplayFast.packedGroup 6 0x25e43f5899d109e02344e48883069e02b426b8c1318050b8e47785c90a1a22c431584e905360b8c2a286e7109e1fac1a783690cc90b5660782d49a1b23bc5db844106b134163cc835909a61f4410387ea85eb10dc42782f499f711d44964cf58d720e52676c9a3061619fc4cf4ce986160682431ca210aa6290c2f78a6e886b268c6b78d73151a1f34230886308692e164b38b8499cf012406c4ce18f4a0cf266fc0a5073d010e4ce83570992010c0694b1f832a29b2336c111010a19b458f4cdb984608821e9c48507a52c3600e8015044e1bbc03f818f10e11e5e32d8b0c8cc71e5c33143f5934a109c1fa476d8ab625dc3b64b8d825a15a45c64a23952a178c35d8a9906b2137c29386050222102c1cf45858d62288c2c24cd9881204f443b4cc39a0635bc67c8d0b1a4e12ac52a84b710da34823acc40b080e1d620edc10d0dde076a3f9c7f31335062e0c58776997f1c846844bef84a628ea543c42710ed011e0418bee806b00d402380d294a31ed44d3435d8022003425d835c91bb2a1c4d24381995a2f4462a88dc866f0e0421883d2863b0a24579431380022bca175c99b00f20baa17dc337063a0c4c17d8633177a1b5a300c6010c0d1d0639a87410ef514564d3851514a2352265cc4f9134d174653185d1067111ae041846a95bf08dc35d86b28b9f2dfc4ac85ce82ef26941568ade812f268c1398407012e0ac416f836e82cf05dc0b384ca8e5f0adc3974cb5934e1e641484c1f8812307a38ac99f09021c520d7c1af13411636278858c946f092c51b42a586ca0a946184af98eb61f4c3798af892ff19844bf4bad81ba2eb2652c1450435328e5ce888118c5280e5788cae8b0f0da450142db89e60b6c2a1453d811a161a02ac99d00aa14f40684811930e2042633c41d084626c25ebcc6711a524ae38488ef17ad0a1e14383c7077d24a6494892b18aa32fa532ca6517f9216624a88588b1b21342c64c8b857a0afc651405580aa0dec0684bd997b2324263fc97d0695318e5d28bb8916710a44594c4d88e6293261cc07b116d30a615b89a4925b25643cc892c984708ec12389b0981b0d9c69d4bc388060efc1dc812917852156278885511e6150a07ec7211a71014e07e8ba700a530060c782270d652fde1cd856097eb08fc6504bc388522db22a5c84d0a963222310c9a10d961882406c80d0ddd2e6e3ca87d6972b2fdc606454f8b5e153a5b8ccb310c232e2324cbaf1762190c32489b295bb2f5433d83e48317062c3c04ac3934a10945614ad1934a0adc30e4ac3856e17fa533c9a70902173a46cccfb134d235e46b867b11b1296e2788c00948f11d422f8898945b10a41fc49fb9ade2ce2130c26704c1225e3cc879d112d27c62888d7893df2dc44d249e78e160efa1eac6cb0b5a18aa1e7c10715f50f361e683cf07aa2c224cacbdb1a09260e4ce86cb0ab6291a461c4750a7522ce2f385fe8e1b1c3424d81bf06b108ae11582209113047c1de48539342178c3874601945a1802170c77705c21dfa41dc41d07860efa37ac9a7077a2dfc5fa46ed909e211c1a8425b84b61f5c40583588da326940a2886e8d7f2694156847e8d472dfc4ac88c28b771c9445a454985fe260a24bc361150511fe4d2840707f509ee23a845f0f42226208ac1150da209ea207c72504f50fce099812f152a137c30243ad89ca18d4265431b848e10ac35f430f909a1c2452787e709ee14d456988b285cb269c5bf88c5034e267a0f5c9a5111217fa0f4c9a708fe269c0d388c4835f067456841ad86fa2c2209ccce7161103ae1158496819f065c32b88108183268c08283a280e7102c21483f880cb267c032855b172a2672032c9a30812019403982fd0602266c1b086ed1346214c06089a30dda04e434b86a3028a13c44268aab0e4a0afc4f340c1933a27bc18d808080e7266c1b0822900ca03ac37681390d2e1a8c0a289f1143e2dd439282bd057e298c4498221133a08ec27889e707f2268c03d8073137208e44e281eb03d21c2c06080ce80cb01944d140eb933603ac4d381ad01d6269c4cd855b133a2ecc4cf41ad99ba2e5c3928d31133a2ecc4cf40eb93360d844d180eb081205140d781ad18c604141d68548835f266c11480eb13460fcc3518145061e1bcc1368995035e00341af81ef0b76157441d41af85ca0ce40d7840f04421bd40f5899e861f268c20484b0860713e418740eb934625644cd83f3133608a434f86a7028a0c3c5cd889f143e0c0c15e82bf140a2674075899e87e71024114814510d221ac1f98a43133a2d2415f80eb133d16ee2e4851a863709c418d85ba93df266c56189c501ba30124f3c9a3081221bc602838505511bb64cd803706c21bb24ddc3610b75042e08589ba827304e44cf49db855a31324cac99b132a27ea4eac78b14b520964d282b717851ee642685a083e302340f8473f89022d1a396cad314cd13664f787b885b30b6c16c80d082d3279c4d1415f82be208c1eb415f82be1eac42084d9134a1cb4412816302d223bc42087090f061ddc3c58785056e26844ea87930ef20d6226cc81707ad0a3e277861282bf157c14784d912ee1eac2af8add0e5a1c24420873f02be23bc3c145eb856e2ff2147c119022a17ba13dc5eb132d026604c827b051d26ee4d183570e22276a155c2ab13752bae5bf8541133d0aee4d282bb15d5))) (q (q (ReplayFast.packedGroup 6 0x6a438a487990f22a524e3c881177125864088af092bf210465f492d97d221d23c1c8ef0e121e0a494c99f17d619ec5f98c088d2b26742ad8694876b0ed45dc89f513da340247ec51d194523ae4408c9c8a17245c28546658fb220444908af10cc90ece28e83b291cb335c5dd48df99ae2f3a33bccd70ced236e66a8bce91af237c5e848d3970224a2468cb811981233e580892891672c0466044a39816128a43dcc0b192112262448be090c712245f1400b8912002a20bc41717c1204620b8be28fb3105c00547d595c223423ddcae111a51e8e5708bde892b12544674775892a23f21dac3b5119d03e6205842907f5025e153809680a703e402944a98952235a1c4c977071105460a88d408ba320444d3413f827e1742181c303134d1cb6096872c8ecf31844d0439d94860e723b2c4a91a5d1d663908bf88d6b178c36286b90d690b0616089a08eaf33644d24753950e26923a6c14118a51d2660089a0879f06441e743df94c2266a172c46907bd045e4ac82e4822b045c08a4717825e2e7a28cc79b0a311a8608c8b8c85b710a416d4099813e026234aca5b1339180e3a6874b0c05187e26f874d0e92287221ac72115b50fd626385d885c7269421a82ad092a23f420b8c150c3e10d424a88fd082e30541fa82e317c6106c5788cae8c3f328c1718be308362bc465743f59abe0fd45c5450b9242187a21ac50b16360ed447e8417134a0ab46418b8b1abe0b8c4ec895f086a12b461584a28d1708a4652450b934a0ab45f28b8b0832105c28589a5055a2f945c58419082e053465182e317c62fac57884ad0946236c24a895e8a17276465182e317c62bc428584ac8ccb32bc20d461f9406106a2e2c061133d15164cf8beb0cf6248a28ec3b511f910d65f18bdf189d0bee4cf8beb0cf62e52171c00b17c6248216cc70912f10b5623a845f05410a5e2f68296858317b442d42978d9629ba127cc6707f501f6180807c846726741268054841f20dc05b41ef91de2d9a060c0c1133505fe2b089b311ca1e020b8cbc90fa905860bf82fa820b065452640c191de33b44d289a3018222e44cf897d17fe19fa060c9a51346041420587090f3203044ac85e302c20e345ed84410f2618c44ce899f04921a0c279860905ea182c08880e309920f1c22f817515fa35441d041618bc626944d18105080e102c38481ef0f3203044ac8171109e206c4258ce30f4a026c0b0872515a61dac44381c903962ea451d87fb072a1a0c43d416181362a7c26987eb03960cf40b0875509ee2fbc119820f1262058c2b041718fce293c0e58ad3190a27ca0b1c6c505f504164d28ced020a262c15e8d53150d04160f787a5166a26943848799020a05c44278ce3107a212c04d89590bc60a5c15b82d90fd6072c19e8163049e1e4c52e84f717de24c42d689b30d8a132a14bc5e303de0a5c3d28b35148626744d28799020a05c44278ce3107a212c55f809b01822e2c6768959116a0fec443834b17962bcc60a82c11ade1e9459a8d2d10da340c6778881173a290c58e8b0b10ce327c20c84170766351c4fa8be315c22f7c6278c2b09462c0465387a31776343c6928b6f1672110c0058921124e24a42e9893b16b2178c6cf88610e1225641af816102c6135c3ab8793133e2fac04887dd073e0e9467586f3179a33dc5248d871a161d943c589611a4232cc68289c7137e060c48282d485830cf40e481cb14761fec16082e3152a16b437587f712621f62171c78911aa22f445f876685b3178c38487fb0fee0b0454a8b9f0f12235445e88bf09a50b5625a843482e31c244ac87e703960cf44cc81630eee0adc5e3817107f50a5e4d28297055a04140f7879913160fec2f8817085831fdc3de8d0c852f213c40d82aa82e31c244ac89790fce293c3fb808d039634341248a210d221a5416c877702c60cf427c8b130f822c9a082c1ef0f3203040b8872512b22b4c04d898b0be2072c2dc8a3b10961dac3fd87f710f61e4c34187bd11aa0e52060c9a5134633b420482970182213c16088b507f225f422f810508120eac1d240c18e1225643cc87e703960a5c0f789a3134a33b456980c085570d94156834e8183030415b89e105aa2792060c7090fce072c47784090eee062c0b185c709f20cf4458800105560f2c4d686f301822ac2160c141181e31fa155c119000226b45c6872511690a5e0f78b350dca14720f7c86b0cbe0e0c4d28ced12b225f40f7829705821e64496802d0556213c426834b069e26745e58c1306d20d9424c84e1015a14dc4e4859f011a1f0451d42ab934a268c1c18ced12fa0a5c435865f03de24b449a82e30f321c244bc85450f761f0426982ab0a86262c0bd840b0b3d151621488e511d622cc4c58cd9104e102c67a42c1852e0e0c4d28ced12fa268c4ac87ab0ef21c5c410881705c60aac160418b8316289a171c65f05c6054430842e390d61712160c4f71316102c3ac87530582316a14bc95910d6197c4d181ef19f60e0c4d28ced12fa04b408d886311de17bc3ba85c9133a044445883cb052e0e8437985b116ce0b8c5cb8a6512061de465f42e38e121e6404d84d30a8a1fac427884b107a221c340861f0fa907be1c189a519da25f443589a30e122564482896d12e625dc35086950d16246c0f782e3123625dc4b9896d10d6197c1c1898b0812102c2e283950c5e) (ReplayFast.packedGroup 6 0x33bc1b0845b010210bc5248067081a1f2c1ab8ac5168d02064cd8361133a101c13982cf010202e406e82d308ee09cc203899b0e220ac404083bf08da119c47480b888ef1c2c2d0445b94d62b5a169cb2d05a61c445014399963a267455f8867195233cc6568407197632cc212837b11650e363c48787134e026c2b0854d1262226a086c155028e269c4d089770162179c29f899f133a009401187e113362a3c53580dd10aa0dec08681551342269c1af85950e4e21a42ea410d9336268c32b835f0b2a1edc32f8661032e25dc206842500860e641c6810d189a241c14e8adb106230745e087fb08ee116c24785c090ab05544d089a712ee053c2f380b10a7e26744cd8dc9028e0d7c6cf8b0b163a30544cf86570cf62f545f5888119662e2c55f8b9d10c22f4c6808419194632745588875188a32a424588d719f220445788caf11a2237c688866511a62e044a185950f4a330a3f0c1551342269c4bb8062881b109414340b182aa26840588689134e25dc03140b1881a02c401383fa881b266c011840d15960d846b3440d82aa30544d081470d762f540a78b8b0832328c5ee8881173a216455889a712ee179c38781811952268c2038c9f0fc220445788caf11a20e0446f850b11a62e04677840d1b3e35bc4d18155134237241af8407193e10bc1c08cf9170a259c6888d27128612ac25b885514a922ce4d1899d01a6037c06e871113be0efc04f84c917e2047c23a8ac5077910360aa8c151342051c35d8bd5029e2e2c20c8ca317ba22045ce8859156220445788caf134e25dc2f3870f030232a44688cef12d633f46b789a30a16234c5c08dc906be21b449e840d080e367c64f88550fc20e0467b8d111a4a12ac52a84b71a42340c685440d8162009c1fd40b182aa30540a38b8b029e26844d389770bce1c3c011802706be0fac058899b15960d846b340b1884a35bc6778d9f0832328c40886bb17aa2bc4657850b17ba22045ce88591562234c0c08ca911a22e046e48cb319762394459899b06ca26744cd8ad701c60384058840d099122ce64f842f19d633e45c289671a22349c4a184b70956295442ac9a712ee1d6418147b181a6267a058c9a304de277c05882ce881b268c2118bf108de11a4206478197e2294a230c9a1134e25dc181855d0d550f661d685bc83e709240f9439f994e22ca0b5c13d02d50b0e4cd899d157e2c2c58e8c1511022e2c5f587dc837702141074093873e1e0460a82c30e3e35bc38087b11a06218464f87a519660004095845f0dca21b439689131212266c230844505fe0c2c6778b0b0eea21545ce83d9174a124c4ce89c7157e20444fa8c4f195e29a467e8d0f1a4a06ec049899e88c319fc4cf41bb9afe169c4368d0305fe33bc4308cb3193e2c2c3ba87d907b22c745d289c7102224842cb892f0ba624ec255894f1b3e2a345c5888110ce329c65d8cad19ee342c69084b71672361c6cb87cd08c2127c2e687c3151235cc4df8d2d10562b8407c81ba90ab22e44be8ae8873f1b943d882c30e3e1c044608919123e244c3c087a500022fbc4cf867b05fe21b4677830b0886111452c89a11ade340c0498bff173a2a345c585e3039e0e7c278862f10aa2bbc52b87f917790e7e4ce8b1d0a3a1f646cf8c1510c2327c2d38d7f19662fac2a28597125e174c49d8961195e29a467e8d0f1a4a12ac4a7839f08122e2c4cd8b0b157e12a43ee8a7497df19fc4cf4afb937a0e1c1c58afb10892ef63fa8bbc951b102460788b494eb329c2178ceb12ca33dc5c284b709662ce46b98d8715122a3453a439f9b3e30544308c9f0b4e35fc65988b5135a2e2c6808c9d17e623346538cbb195a33dc6858d21096e2ce46c38d970f9a118424f85cd0f862a246b984b312ca10bc4cd8b0b157e1f72049c97d079e041c1f6809301320e7a3c0c71f0e0200044cf878109e221344dc867f06162bcc46e83cf12f91e064ce899b133e1204030830b163d182e35d860a87b31ee43c58bbe874f102c21f42c385860ab44f7847f0852267c203800113360d9438f83a7088e261c0118d8b059e213c3c687010f010e9e22f899f09021e644cd871f06ca0b0c15689ef0bce11fc214898d080e0004095845306162bcc38089a10e5a0f641d3891301220f1c26b802317de2f6c601899c85870ab423f842917f2111c3808c0b133609bc4cf84810cba13241614c0b933a13c442685429807266c32e84c915ad30061b4834e97f3267c2408b1e97df2b84580818a859b0b343f54be599521f8248ac90f122a2bba258c40909612f8e4d0865713812f860978bc909a910364d2840d049d2f7e4778c3c97a30ab469f4bcf856e2f3621283fa970335145c086769777110c1a54b9f9102340443a4b8f9a4a343c5c6ccfd11ca2e0662a8cba965b26741bd8b2c96c71b2c2f18c70963309243658216854f10941538b18964f2a5c1fd4b1396c626724fac88119391cfe4d2897d0c211bd64d2897d15550e66143871106ae047c39f8b470dea31940cb8657073120360ff8711101927b64d1840913bd125624a8bb913ea27b442c4b01909e0d3a570c8410315222e060888a95b718e409a44978106125a558cccd119a21ec543c67b125929965dc8acf0769298643a8acf0f75296e2398b8e944f0a245604a03884a0efa179c53305e51c5634286088c8b1fe431d86448353)) (q (ReplayFast.packedGroup 6 0x23e43e68d9718822dbc51e88c1023a32ba225c75307e2112c32a8927125e174c49d8b59129e258c24f88f90f9a365c6208b6f147a23046578b0f1829195620c83b510220472225c2bf084e120457d88488577109c4d389bd0d8d04766278b0b0f4501d64d28427134e2124396838708a100f66bf89a30b4e34b46b780fb10da26944cf8d0319de19d40168cb3131a218464f8b8b08322c741da88111242053460a8597125e174c49d8b59129e052c4ce8d9f13160af44be808b007a01d44b1811d133a106458e83b510222afc6278b0b0f45047624f8caf11f2230432a4075829e049c2138481130e304c0508075023903ee22589a31566269415b82bb01f62e423efcc9f137d112e4d189a5131a218464f844b196619d45c584190b4e109c6bf8d9f1a5a35bc5478799133e21b442681271a062fac587897b151a19ec60a8b1b0fb2165c1da892f12c232bc5348d4512762d644a78963093e23e43e68d9718822dbc51e88db16e2329c4668bf30c161f7c5c581330c7a2c2c3d147df89a62efc5bf8517077a1c2c1e582f309ee32341ac43db8fbe348c1ed44b39a4212ca4b8c9711b2925565c1895495c32e0c6c44adb9672255256acb391b112b2e6888d269283343c4a049239a1e349a3ecc7d91245245e48b892292431f64490400b801624824b1cdc912c523ee6e488fa91f3372447c4ac59b96258a55acdcb11f11aa604286a8955325dc4d34a9b964e26923f0c8990fc1203640689a2952704ec5f041db802e076a322c7f50c8903ee0088b0480a703ec02944b18962268a3eacbcf13491cb65ff89a4825704ac39645f38f4617ca2c2c5851341136626c899e835306a44cf42a7854e26923a6c7a30fa9067e0cf874c822b157c08a439987321f0a3d1c4950f452a3e4d189a5084e26744cf8a8d934a03fc03e897d07e2053c582444b934e268c1b082ff0896269c4d28c8b0699271e4e383bc892f089c24b4a6586022a6a034c06914bd048618584810806304c1c38120871f022c53288ca82430e3c55a812112f905ee27b8c8f02f629724e4c99d01b227242798b0695131c2c1dc43b387662ee2512c5d3127927564ea8a248a9326f42a4443f982610fa53acbc10362341a538c84d0efd2996427884d14e2295605480d493f7210458049f58f0e15324e3cb7f1ab60efa453c8f3114d06fe0df8a290ea926fe6538b7119ed194e59a8652937726744218baa9287267c0938c248bbf267c0348a5e88db14442ef442187fe10841fc4371880a11b41b880ea92531bcc1d048e5880e102c36c45458016151246bcb4f1183327c659886119fd1b6641586d88037007400d80151376266a459c4f718760d6242ac9a308be215444e47c39966346c3e1488b995232ec58848559346117c5f8478f90c22f4a2bec12f02621e3a2b9c5730afa263a418c4d30f351f8644d8b7f01411f0e4308cfc8f6f2fec2544675934a109c3ab45df8cea177a3cdc51f0f362bb23d6c4d70cfd1e464d3895914211df615b85628ed333341614727870233da387cba514c904de09b897d091d1c1646a86048c57195c4d345f5931a268a167cbeb059e267a2edc50709021d7a2eacc9d12510be617c8c6c8b9b01f4219445d85fe11745af45c1995a237a29fc7990f590b3638282cd170d0b1e04682c68733346c1cc4185994e14fa0bdc18502f61812167cc9d059d16a664e8ccc8a7f23445c6452193f6361a25bcca716de23445c7448f9552269204ac5cd1b3e1f0a022c99f002a025201ec019002e26742648ce6805f00bc02280d2805300a401e80d288ef268c38889de88c32e7447e886513e9104e4cf8beb0cf61e421d1c88b134102060aa83a30102268c01384131341116e39386e50d41104e3ca882b086a03044cf84810a810e8e01389a302aa26844bb899f090215021ccccfd15aa23921c6c67b16890b4e473862a859f2fcc161c67b11990206040899e83cf2f54558410d91ea257a040c0810b66268a05cc7950bb102c6161899e8103267c0138481134605544d0802306be02040cb85950cc2197c049840d0cfe0cfc6018389133902064cd8155134225dc01280230bce1c3c4ce808101ba022406985db067609245d18a928103009c240899b134602041a28b1e8103268c013848102aa26844bb814f0bce1c3c0408841133a024c57e87ab004a0d7c06980df01c6038438880b1008600140868155134225dc0a785e70e1e267407080e31082009c4d1835f08520fac20e8c3f15fe1bcc138826f013e0e941dc8111013620ac390875902521df452485b1122624243c48c77017104361df83bd0e16027c09482cf12260434124831101a20b4c0888a3f0aba10e429086ab046e079a169c9a30ed20ffc1e183a2859f1f9c5278311159104364d089770d622d0422685f50b5102e64138b9a816305544d089770bce1c3c4ce89a3004e2bf4240811f077a0fac20e8aff17e102064ce8b47081a0dec021402782aa26842f380b1134e25dc08686ab182a051c0a78b8b0832328c4088af1195e19945ce853f163a2204585899d13362afc43388d3133e0b0c65488d117021ac40128023004e0d7c2308d6f04921b1436689a712ee367c4308d7f1336340c40b881b104220745858dc9110221b44d1838d1276169c1cc88db1a1e3494255894f0826365c6c38b39096e34846858cf719f2) (ReplayFast.packedGroup 6 0x365c13f432f9aea2b82195c5ad08990c9e68b8d19065e0cd46334323933e22043b4432199661e3a18fcc5f13390bd663383fc85c318c442b8628858f0bfc33f42bb8e1223bc27487170c261c94481429b8eea328a14cc86315e109fe56d87e4847b00c45d64233909a27520fbc37907a506f60418a7e836323e424f41ab933a2c7455f874c82f7329c5b78cbb192a33c20b7c0850aa1054656b8b57162d04f621d8358815b02b424a40d986ea1962067c7f70b6d01d61958331136101264b284b2807b268c01e8049133e1db42274049807a1e5402480cf133e268c0248709007a2104390845f01b2117c4bb80750ec1036603180c100ea1142067c9a712ee162203ac541058e0d144778232809326944d18427133a00f43ca80cf133e049c02489a3134a267c4ce8675005a1aec067803d108201d4390897701260bdc3ac8b3513320e0c2d78bc112861cfc30c81508093269c6a48977127e2dfc28b89570fc2100c38583c90992049c4ce824d134a268c33a803d0136036402485df0e21036635d84270f2a178c06980d9068e14f46bd806e824301bc46a8826819f065c32b89a7133e12040678121118904e60f083bc826f32bc46040ad959e318a02ac5af1669013e1da8acf076500f6027803d134a00b4502404f978e00f44d2804f00aa17d44c5840b015a269c3cc893f18f6195c4ac8a110c1e1aec65a896d12e621ac4348709084e22944488d7d00de25e43cd883d15a60cf40bd816f142d02b60568055134a013c4d3803d12b2268c4c584050bea102c1ff87990e1226744cf83611206158c1938321064a1fa44bc837d11de02343df87c51392167c09c8a83038e0e82056c055009e269c01e8959196a183c35d898b08161c243cc896d12e6220c42789790bc601be1ca85b513e22f0202ac9a30cea268c4cf899d00aa213c01e804f134e25643cc8cb512da195c50889a5055a1e9449f883d10960afc15e872500de31ec0d581370b6a1aec4d38959196a25b432b8a110bce02b45e0878909fe04f209bc16f026e10ca0d5c9a7134a0ab415f82bd0e4a13dc0568137086505be2da86bb127e195c3c484ff0ce6147c4cc8bc1027b192c14d8827048104de1b184a709f213cc26e8a5d01ff01cc3aa40ad933a093437084f3114a2972037c99f134a17344d14055934a0ab4392803d009e269c4ac8657133e267412689a3142232d43cc893f12e625b435d80ad00de0d0c63d8055027a0d0c3cc82bd0e4a1c244ce824d0bce354c370836309e625e427c82e10efe209c26e84f70a2231ba02ac79912b21c243f48979035602343fc87f50b6a01540bf88a3111a11b2056c04f134e269415f82bd007a2564384899f13461fa4046871b102610ca037c2bf057a1732027c99f134a268c09b804f1346267c4d2899d057a0afc056806f061610ca037c9a5133e0afc15e89a3049a0e3c219404f80de213c4fd834b01fe013a037c99d134a268c4c5840507fe00f44ac899f0e121fa4046816f088a111c609806f11de0fc44e4842d01c62e9a0b7c99d134a00f438489590fd202343cc89a3131610141ff899f049a0d2c69e837d032a0a2c5d38a97035a07dc116816f05e902b64cf899d007a1c2409b89590f321c944d1898d015a06f44d281b1133d06f630581ab949e062c4f98a9f145904de09b899f0e5a268c22f8450826f268c4cf89a5057e0af409b830b086504de4d189a5057e0af439440ad934a267409e8137198e23bc3ab842101160c2c0d589c9085a2f9c584404f86120c2c4ce84d70932013c05680d28363052c68a40fb86460c7c38940a791f2127a043c5a715b501de6b98ad4807b00f44cf89a513461aec03a8657010e178c4d289a30cea03ec03b8753131a109c1f88725153e00f44cf8075127e1e6463d884d037a182c4f940878bc62c3c5774077934603ec01e899f00ea25cc4d2898d127e1e6463d8675084e179c0de81b11346269433a80fb007a267c03a85e7037a052c4b98725057a25f44d186750bce26940a7898d01f600f44cf8075127e1e6463d809b005a13b4093884d0d76109c03b89a30cea179c4d2814f007a267c03a809b0f32195c093802d109a1aec21385b51782032c38d829b0532192c326882704821fb43f883910f0e02342b9870b107208f415d407789ee2efc00184e709be29c441c87550e161c041e283c707860f2c38888d5076e3224377808700ee032c38d84850b5e130c0748bc11312029c32783910ffa10fc12041b19af60fec2f38799166e1aec0d885e7013624fc3cc8657109a1aec0ae85b5178229d45a9864b0c9a209c3f688bb048215843b1885d0ada15944c741b189ee2efc47181b10b5e2b4a0dec973127e1e6463d809b09da213435d842716fe24344a8851708061c2c1e5812b191216bc28d8bc104fe06f427b85d909a60d6451a871c887f19ac57642bb876e12145074075934a109c03a89a7134a0af415f82bb087e174203ac07507f504766598861125d00f64d289a30cea03ec016898d10c2327c213899f1a062e2c20c8b1d076a2044490899d157e32cc4368cef0b4e35fc6cf8d2d1ade112c4d289a30cea03ec016898d10c2327c4cf8d031716106458e83b5102224844ce8abf196621b467785a71afe367c6968d6f029a30542cb892f0ba624ec5ac894f007a0fb408e84810e5a2c7a08ec963093e))))) (q (q (q (ReplayFast.packedGroup 6 0x267c07a82e11056327c60b899f134a1a2c5c5841905a22e744408c630cca0a646578b1b0586234c4ce884310da03cc15b8425071e07dc3d08d7f17d6179c0aa89a31ade10342d38d0307f635ec1ff89c9072e269421282b707f610140aa838f03ee12ec5598abd15e6298c1ba8c39139e023454d8a0f138e119c23d8a0303c61c2c59d8546872f33bc29f8185144a05745858cab0fba1c9c68588f1034e120426b89cf108a2f9c06c8afe85c303cc28089a281e7267c0798227043503ce4cf820d134a054c0aa82d110da268c2d38d6f182e2e744cf868b171610644408c63053232bc65982e1193e29a443087210736199408e8d7f133a2c6c27882c314ae2a042e0874d00120e5c60b82d1173a267c4d2868b171610644408c63053232bc6598c9f14d2218458d82c3150217044d185a71ade35fc22e80f31a0610bc43c88f0872f33bc64a8d031a161eb447842e1933e08344d282ad133e1a2c16889a3080e26444d282ad0e4220ac4ce84f1108e1e8449f89a3080e23d45a587450e861cec1708a0109ed03de4d28401083a0fea07ac227043503ce58d899d05a2267c34588811716305c5f58b9d16161f745988b2f16a203dc2cd8227031e1d24239801f01ea03cc1cb8247121927fe4ce85a316320c7a4c2c9a512fa03e44db854302aa2bcc38584bb1309167654a8c710d6e09243af458f94b2214209ec58f0279047e4ff8a03023e16724a0ca69150223ce68185c110ba1f944a0400992ae23cc0044a11810a2c92381c5330e7a151a27ec84709e21c0c57386fd09f91e5e54489b889fb2aec27e451b8f2e0cf227ec4fd07221c32067c13302ba033c4f9875f1226146a4fdcb5512ca12d419787cd12b61f843bf849f118a02524f8cd7f1279279e5c58b9e93c318d45cc49d98f2a20ac40742c397d6267c4a282c293ab0b445c58419194622045ce8859059d250e5f5899f1286251243fcb4d09e210a44f3887e9393137c31a8a1b02f126fe6808882937b089c0c784fb003e13224c7c04b01be10da0b9cb4702e5262e68188568217037c06e810a92f30a6c5ce886512f126264408718927b268c6b785a7127925e64408acc92eb269c0d38a6683d707ac4d245cf933a211c69541eb884a07aa0bcc4df02f102e641580b887eb29f45bf85cf07e9203e40785d892e320ec57f4963841a267245fc8bf1179214653988510c7d0c3e4778645061d251647e8b9d171622046808acc9287083458d494196de24f65ac81b09277342c47842d1934a053401e82d1129a06644be89d891e3248c478492d90da33c2494cb1b17163404494492b89ee309a494c88110e9238e03b85a711c5243654b8a528a13137c28448f19a3a23c2148c699052123ee26d842503b523de579821a91e312ac0d8cc4115b606c2475ccb31a3620e246fcb6f192a237a2e9c5d31a1628f45ac8b551a3a029e03b80a691c725540d8c0410fa606c2053c0a70b4e268a46fcd0b16aa1ecc46848db808223e2053c955014d234665e895b0f1e127c47c857380821f842b98a76814f1e3c02080a6918b364c2b98970914b2dbc451cc410081002e244800a911b218c005488b8e1e218a441c5a9058624b443d48798fda342a439cd0310ad21764368a3c90af1c142b68d0b16291f665f5899f0cf61f62188c37b06211d763fd87bd0eb9212e14b8c8890932104495483990c21da2409ccb31932204a40ac775009e204438c8acf0e511c9e5f287268e9b21b43a6480f8902131a3c9c649101e18fa1e9ccb307a519163c98a190881190626986410c89204e43085c08fdb218438247e59a0619da245c5a908750c8e5ea832288631d942828ca9091507de218824703ed02b63ba80ad05351c3e47e851d0e1d1f866cc8d708fa7365c47d40419b2e35c201fc041007d1f366ba8d828f8b35cc4ba47bf995223423d1cd9f15891e3e6cf89628eff367c47b477d9a8a250233bc6771281174e2e989408ed3351449d47578cee24ea3a9cd4512791d3633b893c8e531e8c6274719993a313a1c0c38111bd1c4e1c08cf88e0b32b467c46ab846e089c35546f188ea24a228bc8f106410c8e37883228947145c4d3417d8de205f20edc4a31349007e00f81da8c97192c4d246f592b22baa1c7c38f134904065308bd680a7040402946f1809e23aa370c4ad02391b4e285811c835302340d446c78f2a30b2335c6f106ad16d64d28411135a22d2230c4610b691956319863710f1013e027829a834b092426c41a38346069437a464f8e2e292a0f3cb9d094905f60f3817d09410c4602883108c9b21cc4be464b884a27922faca051339177e3d18bf28ba321b45aa4499893226922dbc8270b6d1736240881507e916de4a287d28b6b2fcc5ec459f883e0ffc1fd45738b4e35b22b6c719159515466078ac68a7b25cc36945118a22209a28bc5950a5914363cc87c912060b6227fc9a3080e11da250cbd5171612545ee84a117aa220455844e792ee0dec3be44c3810a1d6a253c2b706f6158a251c2b706160c2446e4499935a2782236c6f313d9112e2d68705136511161b183b2887f13dc284443b98122a1c251442d90962dca210c70102550ff633f830b134a040c2048c0f12fa22d21e9c88b19ed0ece477850d19c10e464778aac871f054c2ff437d82a60f3a1a5c24918e50d1e2f0833c866b13c43c98bbe84ff) (q (ReplayFast.packedGroup 6 0x182c27886bb0bc6213463d852b191216bc29340f5933e25ec032c06502d203d44d28065056e031c4d38657133e0b442f181bb06f61e6428a8589094e1cbc34c86a7106e182c3c881a30a7e18d426584f309c6270c63584f8837703d44d28065056e269c06382d1133a1e640d1c9a7127e178c36583ad126e195c59b89590f2213e427584cb0c62134c53e85bd109e148c63c40f5934a019415b842513ca26940328425056e269c06385e301ea068c1bd8d7b0c16221c12741a3818e019407a86bb0bc6269c4d282b70f3224fc212899f03ee267449b89a30c1a08441fd8d7b18f6182c04d840513920d6426985d90dd62bb46108369106628440dd884f0c0a03a431b86331406153414640f58346269415b8425071e129c07a80271585068e4d389a5056e10941c7899d126e333c0aa8ac280cb269c032893f018e195c4cf89a505a21e6411989590f22226414889a30d4e1a94502899d04aa08a40a281a311250956477893f0c162edc1eb883109f108ce4d289a300ca269c3cc893f18f6031c4cf85e304aa08a40a286d10812068c4498221048616ec4ce86310465095606385e3134601944d389a50c1609b4156825484db0b445ce8b8b0832328c14c80c71102268c2d38d6f10c2340c6bf806510da33bc659854517d6267c64f8927125e0b241368abf050a33bc4368cb310c20a642a28c9f124e24bc16489a7110235fc49b8d2d127a2dbc51e88c110b21752142cb1d1a02175446088f11a1632545408b0b095109b614c88811afe269c4ce8b1b126e340469685d511ae24f212ac799127e31ec20388f512be0aac4278d090e6e1cd4127c9c90a7d082e12e82550ce501964cf89a500ca1c24502899d14ca268c1278229028a10244638b4912fa0ce4481820b07e1093e4d2899f00ca28144ce8a65049e0af45798894849f01944d2899f018e281430589a70b962674384895911de240c1478569149e257c151889484170b6c55c42098ad2062a032c209018e267c4d282d10bc6093c39282bd057e298c105822900ca224c110899d0492213418f86d11345082e4cf8209112a32cc43080c7134e08241058c9f05a22e742a28b8b0832328c14c8927125e182c12787250bc622046bf8beb133e26944ce8b1b0d9624dc278884d1a0226ac69685d51346169c6b789410f32026c136884d153e14ac58587b684db21dc2148aa30d9227d453d424f8412267c44a8cb310c2031c104820b193e0b445ce8545134a22d44cf89a308122e2c20c8ca30532249c497860b07e210a42d38903110235fc5f5899d163633942788d011a5a150c2ea86fb0c7a2c2c2548d6f1281082e4d282ad116a101c4d1420986c2031c4cf89a5028a05540a98215042212ec5ba860b0412031c4d289a713460d840aa81530976267c49b899d14ca25f4579826d050a26f2104cb0505461c944be899d00f630e4278808d08ae02dc2cc85930a5503664d389a506360adc0d3845117ce116407980d9136103ce2cf89a4818f031c4d38939133e031c4d381a7134a05540a988d8818f267c06382270435031e4cf85e7018e1e644ac85cb041a0b44187899c818f2694079815302aa093c667886d19de340c1688c17173a267c3458b8b083222046318299195e250c33280c706ea0a9464f88cf0592269421281f7056e304417088cd1346082c1048a9707f50dd64d280f302a605541278ccf10da33bc6818c17133e1a2c5c5841905a22e744408c630cca0a646578b1b0586234c16482e0818f26940fb82b71822069c26b8a2b0902114c4e780c685c321b46778d2d05c22dbc51e8185193e14044d142e19afe34b449e424f933e093c106899c8547054c0aa8b0514ca25f2127ca0510c2305c4cf89a50d162e2c20c82d1173a22046318665053232bc08e8cb302a605542f380f31a5a340c426893f10da1e641708cef18f60b244d18375048a2bf41278725055a0af464f88c114c628f44e78adf16de2a643d984f7072e168426b8a9d0e1634f44b8424f934a267c1ba8afd05a2179c17089a3182e1a2c5c58419173a22046318665053232bc08e8d0310da33bc16488611966054c0aa80f31a5a093c49f879918f62134278840711ea150c3a0870105462a5431386b70afe15e42b883d70cb6282419e85c306b2187c21f424f993e230451e8b6f0f660e5c0d384d709022a742c889cf1a7a116454b824e872f33bc6bf89a5133e1a2c60b88d113aa325a1bac2d11afe0b844d18c17133e26943458b8b08322e744408c630cca0a64657811d1a0621b467782c90f3224fc42684f110c232cc0a9815501e634b458d82c30f8628f45b787b306ea0ab464f8a81192a342c5aa87ad11a10dd64d28c7b10da054c0aa85e71a5a267c3458375034e135c2408a9d0b22273c1a68459106e0d6c63383fb1af60ffc4e48c23101e2b7c54c4375982e267c4d2868b171610641688b9d1102318c3328299195e047467782c916360b0c3e18a3d16de1ecc6bf8861196623445aa8d0b192a2a0464f84070e9223d412185430e820a8c54a42e190da340c4308c17133e26943458b8b08320b445ce888118c6199414c8caf023a32cc0a9815501e634b425e8b05193e25f45348a650ed22c6c1618a810b8221745b789a308ba27c2079c0f3041a267a079c0f3133a172c2f2845b0a3503ce4cf820d01e503d625d85dc81e7) (ReplayFast.packedGroup 6 0x19e4d18081031601544d086cb0492019c102808080cf096415b837b165a331c12889e500ce2d743b0841f06b6022c22a8aff09322c241178261030e0d5a102c9a30492062c12c825300aa268436582b706f62cb4663825113ca123c0338b5d083e0d6c04589ad04c20d5c10289a101822c82102c45108aa2bfc584822f030f08140c3408185221e5402a89a10d9a1b1435d8a2f010225bc0908c350de6094c305882b03162064283831105610206148805513421aec30587951056062c36686c5145e12e40908c350de62b0c04082b1884a0adc1598d7b130e27242e642af8732315467e42918bd6062a146c5c105ce0e02142cd171a321ab43ff88031392137c470844a84db1c8442084f70f050966215825884ab2e744f3418b80aa2684129818b07fa268a0c5c72110821c242d087890f0e274c30a884911de1b14517860b0d762f042d787a903160be44b784b884a7094c212848100aa2684365824906f62cb46a681731345094e02a89a11346094c17f834904a2182c0868447089d094e4d18481163d0946607848e849f094419b423385e21b6a0edc0550d862ddc0ed422b9a3a340c685422984920112111cbcb134a0ab418585b484232f2c4d189a50616024c0368b3501022de2104c77f012a127a0f4c78f1882236c24f41db8492019a0ddc72705ce3252063c0c710a1022e465808b14a906a64ce84f1109a0aa4299873d1475069e41587ab166a10d20d1c4d30fc62ada09fcc8f06b2292c41a8680822f1c243bb84ef0b96256410440d9909e210415540cf87922222063c8330c91030e54088610592230451e88de8173201c2d640ab9346101c1398529056101b64d282ad13dd019601f805900ad015602a882500d9015602a899f00ca01b44d28bb3140a2672036c055133e01940d380c7134a178c05c806d056e0c6c061860b13462f1407980cf06f60914363888701b20c2c1848af3044214dc115822313922c2460885d9143a11d437986eb0dca288c2eb8ca1086e02ac04684f309ae10e408a8a9081b3269403682b70186033c1bd888700ca031c4cf805513461b1c12280f30172069c5e282d10c160c6c35d85e316ba1a8c06c8d3514260d9c0708c7b0bb203d44e48527194210dc20585af011a022c2798c33087204544fb40cf934a01b4063899f00aa268c03282b701e602e40d38bc50c160c6c4ce813f061a0c2c18481db15e610a436e8117080a210c60880ce822f0b442f186cb075a134c4d181a707ea141c53e882b106a20cc5bf895312ba045c60883d508b2308c3af413f818e267c02a82d10c16178c4ce86cb075a134c03281a70d46198c276884a819f088c66d40c38172267c50a89a280db267c03281a71346225c05c899f134a031c0328055027e0b44502806d0e4a068c30588ef0e121c5c15e899d01860c2c03040c39a6a0dfc2ec406d934a031c0328055017204fc4cf89a305a228144ce8245034e2f1430586bb0bc604340d1884f00da1b1c1a7830b06120d6c57988dd044222d406780c308ea07a411141a3934628144ce8245034e225c305861309d2134c38488ef0d76178c40785db0fe220d441985b112a62574225873302fd0436086812f13b104fe4ba899e81eb178c36583d88173031c35d85e3133e01940d389a5090203d4263813f056e109451581db081610f44e480b8827f019407a8799133e12040d384c705a201542e580c70182195c2f187a50c160f5c19e851f14122bb412988ef133e12040d3813f133a09143af8b6709a504fe47784f1109a0abc2ce40f5933e25ec0324055933e01940d389a500aa051409f899f00ca069c4d28055028a08a411082491766209424080c701ea131c0d18725035104fe26d830b061206ec15f813f134506ee24789a283531e64168899d09e231ec42689a301261b445be82a88347269402a8145091e268a07ac06512f6267a02ac99f00ca12044d281a7018e178c35d80f5098e015415b842511f628ac0ed840b087a272405c405580ca267c24081a7134a03d426380c70d76178c02a84db0f3a0c2c1848af30c1631ec27b80cf0e4a0afc4be8cc902222f0429386370c662a542ec84d30dd61bec41a88330e3a16843dc82e9133a28ec12281a8817302e42c3853e819f31ec4d285a3136e27242ec8831110e213c6848ad30e66153a02ac9a5133e031c03280f5019e0ab44d185a7012632cc1688b9d171610644408c630532151464f892710c224bc39281bb157e1e6424081a7098e33bc6bf8beb1a0621b40d182c91ade2c7468085d5118228f4255894f00aa34b45b78c4100821dfc24f80951b2629dc5aa8d0b192a2a0458584a880ab182c35d85e312ee210405c82f700aa149a067ccb305a22e745c584191102318c14c854501ea06ec4d18211193e249c430892f018e182c2d38065134a024c4cf8245157e1e6424081a7098e33bc6bf8beb1a0621b463d82c91ade04346968b59129e093c3cc86bb0bc621342768c890b5e033c119424f963a34042ea88c1147a2dbc62080410efe127c04a8d9314ee2d546858c9515022c2c2544233952a2f02086c8e5021908464d2899f00ca27bc0aa81530f5906ee03289a5133a213416884f1018e178c36589ab01ea1e644cf8481034e131c35d8b371346024c305809b18f613b419e85af1782149c31985cd106615344f941a389da))) (q (q (ReplayFast.packedGroup 6 0xbb658f89a284fb266c4cf819504fa1ebc1a282ed133a28ec3fe84050206297c26b804301490bb62ad86cb0b1a09f43d788430a4a29e40b586cb181e0d2c1fa85e3132909f64cf867f1345035613e8b62814725dc3ca899b00ce06541188073069620bc19d89a308122c7c22f8c370146307c2f881e103ca02a456c82ed01a90d2e1a5899d0692266c4cf83979686159a1a5c3490eda269c4d784db133d05ae0b5899e83272c943a8416b934605ac0c8819312fa2d820b5c60f057e0af44cd803d0462268c0d3810f081210cc0b58079189502ee21384250852266c5c487210696268c4cd80cb05c21eac41580bb1336268c06582668697178c34a42e19336268c06f80dd11d211a424342679346264c23682e08177266c5c4882f06c20d0439089770cce034c27989a3084e10244cd8425085208c452e8a570f0a17c404d88b502b602ec042875d15f1069e4d1840913362e2411880cb003200740d38103089e0f1c23b84870de6027c133847508d220ac3ca876d15b20efc4ce88e906960cfc5a189cb06710d2e4cd8b89034e268c22784090032007423b86f30f2a1db44ce80cb078e027c1df882b05c1069e4cd8b89014a269c4d1834b12ee09ec32f87a5034d0d2e4d18409021e337c29d432988ea2c0a0b8c4d302e20d62178c99d163a2afc02742b985e20ae44058648862725244d342ff9ade238c4d142b985e21e4a132c799177d01d613880750651085e203889c835f089c11081af154d07c62f385e3043107660d7839706962aea0dfc2490d96085a0d7c55b043906861138c1a827b04f415c419f93fa0e720cecb9d171634045ea837f1102104c393407380e626920c6c97f067904c601681ae81ff13e44508c68814318c42654073934606344cd80ff06120c2c579893907aa267418682ff134602842788073086a04c4184830b15e6168c4be837d133d04c62f1867d177e24045688130831b16cc4cf4131933a213468f89f90a8503fe4d1845f033a2a744cf40a193362c3c4cf4073933601cc587899e80e7266c20f83d5133a13940018435033a10dc31a83ad13c218b42148129014201cc31a843507aa267427281d909a203fc316899b00aa2f5458d851d082e2c2c09881330c7a013c5788a73173a21942d4843b124212b45c5816d11a627841d68d7f086e15f42b2818d172635a43028b3d04ca1a346778c17127214140a981550f7e135c6818cfd10da1df451e819f06ca276c28983131575067e64f81bf0e4e342c68e87b30ede04bc09886d9085e34b44fd40ff886a0f544ce8073075a27842148635086e13940018133025e04c44cd8055033a089c24d85810e1a063404681a1033e1c9415e82ad01fe33a4579419f93360154113819d086a10a4316812909a2181c088819e8143160c4cf8481014207c20ecc43507aa26741d684e50c6a18b409489e1085210dc09781310e4a0adc27b85a10e160edc240899e834318b409482b709a2181c088819f933e076424080a10cd501ce31a899b028a10dc1ea899d09ca04bc09884350c5a189c094842902ee067c4f2897d00e61c9427b830b03420234514875481ff03fc154443787aa21344ce443593360f544ce82490d96143a101c203133d0f564cd83d51345107e2f385e312710f564cf867f06120c2c1ea8af3134910164cf84810cb910062d9899e87eb10a42ff43d98eaa138456b43d5912a267a1d1c40d00990e6e264804b0f61095612a8cd2872f156c359438f80aa2f544cf88951636147420b82fb0cf62fac1138c09141626a447e403d807a266a1bfc3b5173a22044df41d388ea24fc0e943758332317219bcbd5110210ea195c64714910c8e04d85e306550c6e5ea851d082e23f45788b9d17162204680848a8623147420b8921134635bc2d388f105922bc437040c39966030a17cc02d17390ac61588bd48187327c49780c285e3201c404863e85d301fc06e80b685cf2e8427f42e18846268c4cd82d11962194447442d19346266c65889c511862b62159c99d157e30bc58e832310ce0ac601e8b9c83d3253c68e81e8814b1c8c05284b085231f343f088c5041108d6041823508e2075201ec055007a268212cc45f08a1081627c82a083e31bbc0f840959346267c1fe89a3133e113c681886d00ce267c240820519de21846598b8b0832015460a89a1007a328c332892f05922e7414c8caf0d76178c2d38d2d030e1e6449f809b1ade2d6412c8c9f118228f45b7826115b62a0464a8d0b16aa01dc020877f093e02546c98a771afe172c1d180c112e62f8c1eb86c5067a04843cd4261971610646518881173a305442c82ce84b331ec02a89a10bc6182c35f80d90852342439a873713921762102c549172d022e2d3804080cf267c4d289a300ce065c04580551342195c50a88250409094e4d086cb0bc62322033c05500ce26844ce86cb0ab62702045c0551342019c4ce803d0d96156c42387210116018c2408253032e34dc34e8c0f069227fa129c9a10ab61b2c4e04251978216b4405865480cf268c1fe8066845f0d2412841878126268a033c0551342178c03386bb0b0a065c0458187040b178c305882b0317109415b85cd1af627220c3c0670bd6022a086cc990519022e02a89a10bc61aec2c28657032e182c04580551342178c35d84490b09022e4d1810d0692136a040c6531341) (ReplayFast.packedGroup 6 0x26842ad8d47161606ac58e899d157e205419b88cf005a21840be839f19662a042e0874d006e283414f855d0abe13e421385a71afe35bc44d881b02d6327c0188b8b083201ac01e8bd5082e248406b89a7103a208c44f89a3010230542cb89a10ab6351c58581ab163a267455f8815066e233c016886102fa0e7c6598a810b821d3401b80010aba157c27c85a71afe35bc6a9815f1686267a0b5c3f1069225f45a18be90f76311421787ed125a12ac4a7878f093e23e40208c41034e33bc3e487f082bf0c046778d03192a21b4685892d095607a201bcc9f01ae269c40e8823113e268c035808113422c2c2ad899d157e2c7460a803d00622e2c6a3817d17aa06ac40a8337073e106420b89210b2e233c2ae855f09f2169c6bf8d6f1136208440b803700d6207441180d7113e268c04089a10aba157c19e82690062266411b85850c322f0201bc03719de00b40c28cb310c22a0464a874d125a12ac4a7878f093e23e4020815f188100de23a836101060f7c53f87810f96102c01b4081829a06bc0cd814880d7208c40e80d71ade268c44f889b134e327c410881b00622e2c20c8b9d19462204431888d02d632cc430808117aa2bc4493892f03262a040d8816b10c232cc0188b8b0832328c5ce888d10c6208c40e80d71ade268c44f89a7193e2bc4493892f038605ac411881d01ae0d8444d84751042205c24b8217044e268c0418375092e0d8423a8821102e206c2788b3d14fe01ac3e58750842f26743e5875108162fc459f84c909f5070e4d08c150ab615742af8caf09f202c45348d7f070210bc2d387e50fda15b4255894f0f1e127c47c804110e631020d8ccef10b232542d4833714d223043a6892d095606c46598861193e2e2c20c8ca3173a2234431881b1046208440e889b113e02045ea8af1124e24bc0c98a8119de216444085a9066e2304534874d192a208c40e89a30abe227c4d3855d09f2169c6bf8d6f031106c660b81c30aaa156427c8d7f0b4e06c40d384131a85070e4ce820d133d069e4b38ae2832722045ce8b8b034e305c2ad899d163a2c2c55f87648103269c02a86c3165624cc4d086c5145e1b343418bf70b420a7c04085af1782185c30a8a5c80d7268c20589850f02066c035416b9046207406b889b006205ac02a8bd50326305c0d381c3092e0adc4108817084a35ec3e587508387064c411881d01ae227c4d381c310d621a455d899d041a267a0e1cc9f00622e2c20c8ca3173a218c0b5805517aa2bc40c98c17195e33bc0c2839f111a249c467888101ae35bc4d18d7f0b4e070c0c9820d133d070e58d8d0108262f94393874d0311069e4408b8b0832328c5ce88591105064e0b58823103a035c4d1889f113611d44d3855b0aba157c4ce84f906f62b0c109898f1586085402a82270746267a0c4cd0310da24ea0b5c9a10ab6267455f80d702d6208c40e889b1042205c40d87c90f96070c3f8416b904620744d189a10aba227c4d3855f09f2169c0188b8b0ab62c744408b9d182a2c2c43384191946218c5788caf01621efc64f8be5070235fc4468597119e35bc677874d0e4e24b4255894f0f1e127c47c8041188205ac6818d0a82d721b468e415f9a0621b454241358fee195416988268227256c14840d781ae267c2d989a281af044c1a480d7133d044e07e872d01ae267a07ec03100e626840608c9f1716156c6a38b0b163a10640338bd5082e267455f872903560cdc60a84a1073e21b443089210b2e234c68187691afe2e7444080b117ca0e0451e899f17d6120433d8463094a33bc4d187ed12ce01242d3822b197a1ecc4ad80410412364c53b8d6e81af19fc4d140bb8802268a024ccef10da0122055c55b133a0d9425780aa816b0d5c52f899e8157268c43e805d042d00de17480830156064a018c03113362e244cf4031806200da01ac65f058100c60b58035133a1b2c2ad8031069601cc41285cf0a6a028c27888470d96156c05a84f10bda17bc39582ee816b0aa45b6881f0e5609d424840a38852279201bc82b006a26743ca80fd134d00d61a589a3091e00ac4d389a308be303c228899e8057268c4cf80a3005600be4bb875902be0292015c02b06762bf44cd8795105600bc0658cb106762bf44cd8231021e032c17489ed0a76069c09a86f308d20d5c0c481ad05a100be01b80df15ad00ae1a5840902d623d42f88afd016a266c3ca8031011a0d54417836701fa042405d8c0d01be00d4015802f01ae09242d284f30cb2188c23d812907720ef4385884105b502ee117834b016a266c55e8355105e0d9c1b28afd06b61e5407e8267017627b404c83be8213044c0848bf484cf332c388422f8696192a05ac9a3133e10241a2834b01760fea052c7a50945028e051822f1345028e4cf89a31336019c052845f046206540518105009a132401b80b4847b2c2c432403193060d2c4cf8031134e27944d187ab1336032c170882b01760cec133411d9a0621b42448beb133e19ec5ca8545195e12b408e82c90f8628f4255894f134e1db4249841307a6342c68e8c410fa6127c02088f881cb043c52d4031847a210c365855b1336267c13e8b7f09e203941ce803105da0cfc56b439d96fe01cc08184d707d2120c4bb8852847b09f44cf899d032a10144cd899d16fe08c408182ed067e135c11e899b02060d1426b80430149)) (q (ReplayFast.packedGroup 6 0xd8464f8cef0dca2f941c0872710da1a845128cf11afe12ac2d3894f1a06342c68e8c410fa6127c02088f8803b268c4ce820d0abe00844d38595006607340cb881d1046205c40d801d006e00fc526865d08ea2dfc6328a93053a0a7c3e784650fd100fe4ce89a3003a208440e8021032e08342af86890d36269c2ca8037102e0d5c264838514be2b5c3fe803f0df21b8c54589070fad00fe54a816503a61b945cd403795fa008410680330dde032c2af89a70b2a00040cb8c4d010611cc03e8357099202dc022833912fa297c1968333045a009c54b8c6707ed00764d38021003a241c4ce820d0abe165440e8701025500764d1801d07c603bc4308031110200844ce820d006635bc55f8b1d16161a7c60a84a1171610641da88110e5232bc33d8bd51a8e2fac0808c450f7e157c49084ad11a6073440e8823006e35fc20687111966204c64c875300ae0efc2138b9d064200fc3f6847319e233bc25581a712ce310413f8d03009100fe411881d004207344ce820d0abe00dc02b89a70cbe205c01f808501062bd2024c04914ed015e4ce8abf163a00c41068b0b00421a7c60a803309422e2c20c83b510221ca4657867b17aa351c5f58101188a1efc4d1840d102635fc00e83e3013e340c27f80ba807f2674106855f0042269c2ca89a3081a1c0400e871115fa35fc1f18031110200cc0658d6f157e2c74585869f182a12845ea81971042206c41d83bf084e26e45ce84f3007e11ec172833119de047201fc99d05262c241bb80d2806f269c27c8b328067019c3154021933e268c0188b8b08322c2c24a881100ba19ec6818033193e00dc5bf8823019602ac2ad855f133a2c7455f8729016a305465780e900d203a4055855b133a032c019803716fe00c40338b1f0a821bd419f834515fa00841e6840301f90086185830908be2b5c069802109ae10cc01f804500b21bbc206805680d3269c1818d7f17d6169c57e85df119a0e7c08f8069173a178c0588be5070202ec2068b47084a0dec1ab80d300fe076c5bd80e700a20924358823705d2312c606885f0e3501a6201824d024e01a438840bb910202ea08fcb8b16162c7420c84951022267455f8729182a32bc1cf85a71afe248449388cf1a0603741e68403023e2e7465980ef016221845408c810ed2204c3898a3d1a162c543d9894f0f1e127c47c8d6f114503a6055855b006e2dfc53580e901c22c7a074c033193e00c45c58b0b0156156c58e8419092a20444ce8abf0e5202d460a8caf165a32cc53488611102351c2af805d1a060c0c6bf82cf0b4e2a042e080ba81c30cfc1a2802915ad02ee64f8b8b08322c2c24a88111242156c58e899d157e1ca44938c15195e233c6598a691a8e0b3c54086770176104c15880b08177327c6a187131a16248c58a87b3129e1e3c24f88f90082148205ac033193e00c45c584191616125440889210156156c58e899d157e1ca4493855f00ba340c01b8b7f110201540398b0f17aa0c0c5ce831b032635fc4678beb073e2b745f283810cee02d45358b2d167a350c677871310da259c18840b58b4e35fc0398055161a327c38880ef023e350c3898d0b11e235ba055c03716fe208440d80311716268460b820d110201541138073161e2c344ce8b1b17aa086c4d387490dea2e742f3824910b22fac2d38413015600cc64f803100aa2c3c18d8bd503260e7c5f283811a062e2c20c8b0b092a20444908597119e19dc5ce8073110219ec00b801901da12943898d7f1ade0622055c711023e2f0c43f870b09e21e1438189b9152a2a941de408186c206f2035c9a1044e23da02ec55d0aaa258a022c1910da900ce1b28081133a267c10680d715fa268c20380cb00d608dc113822d01c200dc4cf8081133a08340358227046e268c20380bb06ca035c5bf826f04d600cc01b8081133a20744d1826f04e61bcc035836501ae2dfc40b8475036a1f5c32e87fd016900ce02e889d099200cc38d80ab008903864ef84ff141e0ddc6a680ab8492178c2c2406b9346032c05d83650102267401b806b134e267c10680d716fe208c25786cf01560b9c07180e104f611a41378c67019e0d5a05dc365010226744cf820d01ae207440b807f139a02ac19484fe810301ac4cf83650ab6268402a82270e92086c123802702a6268c20380cb017601e419c826b13be0f2404040bb9346063c57b880d10e102061e380e902a101ae1b280731342156c4ce80d7006e2dfc41189a3080e117c2f180ab10aa08dc0ba82290d6100de01b881d104600c45c5841900d62e74651888110c622344d18d6f0102269c44d889f18b211d45ea819315e2267c5f5867b1416302425688d30176156c2ae855f0156267458e84f91616089c55f8d7f07ca30543df85a7163a2e744ce8abf08620f9428088130642281c3a687ed125a12ac4a7878f093e23e4020898b1881035e06f8b288177101c156881d104208341fd89910e9210a41248501035102064d1845f006e01cc4d08501017605d44cf8211153901ae01b898d134500de40e882301ae227c01b829f00d6269c4d18081134215742af84f9084e156c4ce889b08ea205c40d802d02be041c0a58123074e0fc429c834109c22b5c53580dd0e221fc41d083bb0f9202620afcc9f00622e2c20c806b007a2f5420b892101ae269c40e8823113e268c0408c150b2e) (ReplayFast.packedGroup 6 0xf2c04c851900060edc47788b10b8e323a003c057008a25f41fd8007078a2cec51d8aed011a02140f98c4910e100862408195134629b4185800d1336032c049845f001e25ec00e809500e6268448e8afd00420f9c0ff81fb04020124071837706b60aac1a7872512fa0f5c1c183cf067a0fb428c803f0222117c2f1815d04f22b241d286cb0e2200a456b403f89ee0f62010c481032a268c536830b179600344cd80cb0126117c2d3800f12f6007403989a10042247457e803f03f6080402480e306ee0d6c155834f0e4a25f41eb838315ae0cf427085190eaa180431884f6807f024c22f8cef171610644408073039e204460a899b012a2f5457886d3123221b468182c9195e243c4d0891d120a25b44b985e30f3206546968b9d1966011419c835f007e327c460886102f228f45b788590f66220c5408c951a162d544aa8059109a06042178965096a0cbc02082091b261f146b740598bc607d40948a3f0a3227cc0ae86310e2a2b22003c481032a29b4185845f15fa032c20e80490526001c0428aed11aa209a02bc481032a29b4185845f03f60804024c481152e283c63386bf07f60fe44be812501220f0404c83a8807f178c1b282ab01b200fc31a86370c6214444f98bc915d900fe300860909c21a1456b844d018a02fc0fc402582060afc26b839680430ff44d1401d801a266c55f897b0f3233bc33d800f1a5a01cc60a89a1173a32cc44085e316422f54244801d02520f5c04d802109221ad442d86cd163a2fac17d8b0b12f22f5c65786d3119a311468d87c319320f4c3a6892d16de1ecc4368025109e340c6858b55008635fc16c88ef03de1fdc3fc88270caa01242694025801a266c00e80731342178c4bd83d70042216c0c3886d173a2c845ea8489182a0bec58e86d3195e33bc33d8b0b17d62afc4bc88cd0f8632cc68d8bd7188a32643a683d3125a003c6968b6f0f661aac0928799032a0aac217896716aa00fc2218d0312ca12d41978025011a078c1f381d50d520cf408985031afd00964cd800f003a049401f830b12fa0d3c1ad836709ae01cc4d085e307ae0084248824910b62bf459181090516009463385fe8093158446a88be808732f455f8d2d00e6305408984b512ca10bc1908bd104462e2a01fcb4318fd008603989a1030e165200ec48100e606544d085e303ea08040fd8b2115fa1e644cd83d70136061c2ca84910d561ad412486cd099e1364046801d040207ec1b3835b18ce2e9c1c988271476268c4ac83c30779007600e8377017e02dc56b81c10d52114c19e8bcb06860e0c4d1833901962a5c01182f4803b0f5c03989a1030e16543cc8195001e120400e8443069e25f41c1833d0d52074408389a2803b29b44d1400f80e626844cd800912ee018a006c00d0026003c3d689a2801b003445c89a2801b007400687ad134500766a9873e802b2c6c00a851d133a32cc2408073182a26845f587d912c232bc370801d085227945c58021173a266c27886cb110223bc6808a4516160b3c6bf8d1b0eda21842768d2d007e11fc4d1403f993e2a042e0874d1346169c06780930cf21f742178705125a2dbc3d9894f004e2f5433d82c712d233bc68183db18ea32f4148402793421b2c3618767123217a45214021803a10a42ff814f02961eb44d1401d933a01cc4d089a3003a18440a7814b0f5900762f18c9a802b23f41da860f171500264cf8021032e00542ad8a310062268402a820d16360c6c5c5841919462e744318c1717aa142c42c88811106234c11386b3049225340a98073004e273c0f889a70ab2073427889a3161a35bc00e8cef10da00fc0108197002a156c4d082270d66273c039894d004e054c00e89a3146207c412484f11356269c004820d0ab2073440e88171036021403c806b12fa000419e8275089a2db4522863511ea13544728931126a055c299825d027900fe0218a07067e104c53f8d030f7e312c1f183b30ed20abc2068d7f007d010e0108197002a156c4d082270d66273c039894d004e054c00e886d19de35bc4d18a31006201541068b1b06362e2c20c8ca3173a218c60b8bd50a162164440888311a621c40f081df03ba104c45b87bf00d60abc0008a2503b235fc51385a707a6062201fc3d3031100764d180cb048e089c02a8361010612ec23987ef00ea0f7413883ff13bd00564d1801500422674106869b0d22207440d801d007e0014098840d1a1a1c2437a8a4e807f00844ce820d002a157c01b844e803b00844ce820d0066005422f81050abe132400e8b2d006e038412c401d88be04144ce84c9041a065c3778357008a022401f899d06f62c4c00e403f806e12042a040378126165200ec481108900564ce8abf163a00c41068b0b00421a7c60a803309422e2c20c83b510221ca4657867b17aa351c4d38beb020231143df801d165a204c4d1855f039a208c01b8821003a2cb440d899d041a157c01089a70b2a1c042d08a6b0032005c00a89a300021a6c3448691103a208c40b803106ca0d841a0833f06762d0c02180d30dca026c0958787086613cc4888907114e1f5c195825104f2291201bc0d7014a35fc68185a7017500766b789a3133a2afc58e8031041a2c2c010869f182a00cc2508b8b08320ed44088729195e19ec5ea8d47134e2fac0808c450f7e157c2ca8921095a234c410801d06ca)))) (q (q (ReplayFast.packedGroup 6 0x742a986a70d3e14b200ec79912b21b2c2f1802d075a000c022801d0f32256401685e30d96191431884cb009230a404d861b028a013a024c02d0bc619144ac82b701fe186c0a280490f32256400185e30c8a03fc150893512621b2c31884cb11ce171c00e81350fea1f1c35c83e10b560a5436b856b170e0632024c66316d616541a3404589a603d43318595009214bc022896d0945013e2f1864511ce171c365883f0ade1dc431781350ff2058c14a83e080931e644ac85e30d96134c07a86630b2a14bc360844c808b00743cc8959000618c431986370dce2a8407a8663107e16544d9852f12620812021c09b133600b42f186cb000617942758557132e059c20786310c6618dc550895909a6007441f884f01ea18bc4d98563110e24c41508257111e22ea01fc5e30d9613c44d588ef0d92189c5ed848d052e026c27687a5076616543d38a430c4214bc2fd85f906b213dc37586fd0e9e20cc63e8762806f104c393403589da0eca015c019002e0e6c4ce400380062692014cd0310da324a001c003133d009e3758681059620cc3eb40259616013a010c1110a050056155884f115d003e5d38870801b073c5ce8c1510b2220a003c0671335000e4d180731342266c001800912ee018a001c003001a003c15b80731342266c5fe85e3142630c42238369000e182c0c54007802a0ffc00182b7084a0034007899b1af630c41b38a13088e0dec5dd8c1100e626842f187990902093c5da8ba702f2011423c805100420034001899b14260adc1bd8bbb182212041278c3106ce00541ff8ba7008a11e4028835f088e1b7c1c5807313422ff401685e3001e10946bd8bb502f20da43cc808501522ea406980250ff62cec2698a95153608fc06d808d12fe001c4d0890b12122404482885b0bc215ec52187070fcd001e57a865f0bc2170c003857715c900964d08aed0eb6242c4848901120a1b9442d862f14861c2c266402183aa08dc057860901a618c448a8bbe802b000c15b8a2a801f01cc4d082b7005610242a88a12801b000c412899d000601cc4d0899b056e109424085e3001a019c32b8b770d7635ec54c897312da241448d890f0c422724060855719ba31ec03783590c5e1c2c37c8ac10252009a006c0731342003c0608d7f000625ec6778c15005a2674585845f133606545268425050e03b40068d2d0cf6340c4368b1b17160ed428e881117aa2bc4657850b06fe234c1648b9d110214143df82af147a2dbc3d98501193e06746858b55197a044c25a896517d61292007c07313422674365800f12162414357400f802a000c4cd845f032a01cc4d0899d12f600b436585e30b16001c2408a6d001a34b46818cef10da305458d8b8b076a14744088bd515e232bc285837f11a60b243da85a706ca0da464f8185033a28f41158d0b0f662d544aa80210cbe00d42f089051ade01dc02082091b2629dc6bf83ad001d0086001897b10da340c58d8073182a2f545c589a1005a0dfc1da851d10222bc46578cef13360d9464f8185147a12040ca8a6d133a178c0ce822b0b4e142c46982c90f6600346968d0b16aa255436587b5004212040ca8a6d00e626844ce85e3000e1ed4210807313422674276859480431abc4878d6f00ee01041048d9314ee0c3c6bf401580060adc212899b08be06545268073134226744bd802d10c21204536800d1a5a2c2c4368cef0cf6340c60a802508be065403989a1133a1b2c2f1858b000e1ed430e802112b21ed44ce80150cbe0c3a00aca35133a1b2c1d6895908be005418740218042027408384d70046359a012cd7f050e03b458d8b8b076a14744088bd515e232bc285837f11a60b245ce88810a0a1efc67e8a3d16de1ecc2808c9f033a342c5aa8cbd022612d44b28beb0949008600e808515b230643e888330fee1fe406a401d92b223b429e40158bc2003e281866d09a9003603989a1133600244bb8253006a19841c440079232247c42d4003801a2e740018b1b111626744bd8cef0cf606540078d2d00e630544cd8cb30902340c04a886d140a2f546bf8af10da632bc16480211102268c585845f14da04145f583fd000e24a44a28b8b002a21ec62285c30f860f4c33c8a3d1a1608ac28b8b550f66259465e801c8043000c4ce84f100e6268436584ed133a01cc4d0884d030e290c5d5833c800f0afc392899d09e201cc4d086cb09ae0e0c426818714862eac0cf4003801e01cc4d0800d1336000c0038d3d01c60ddc1ad830b05560d3c15f802512fa061c1c18a4315ae034c0148064800f266c4bd8afd000e268c0658056803b12d40894007934625ec6778d0310da00345ce899b012a2f542448073182a22040ca845f0dbe043c5c58af10da60b2465789a1090229b41858bcb008a0ce41af803707ce024c00180c11afe1e6433d800f1a5a001c00e879900e62684480891303ea04a451f81c915d9007651d8575163a0dfc6b78b0b03021f0c5ac83d3147a342c1158b5517d6010a003c0731342178c3fd87f7152a001c3418bc0800f1fdc3fd80731342178c564812903e9000e03989a10bc62bf44bd8799032a003c4cd8481003a25cc4b689051232247448780951346117c536809301960c2c010840b000e102c240819514da0c2c22f837706b60aac1a7872512fa0f5c1c18125008a041c1e783a512960cf40ff83ef0e22) (q (ReplayFast.packedGroup 6 0x1664cd803d133a01646818d2d157e2c745ce8b8b10b235bc077811716b204745b78127147904ae4cd803d133a213c02c8d031a5a2afc58e8b9d171621646b780ef022e2d6408e8b6f024e28f2094c407055a0fea093c055182a00f45ce8b8b08322204631881110b21c646578cb3133e2fac0878d1b01aa2c2c3ee41179a0600f402a8b9d171610644408c63111a204438c8c15195e1b8416788ea80b301544d0860b11de015c08b8ad303960a3c02c4117822e269a08ecd6f134635fc2d3811c808334b443088130ea62d644a78003008231045b78d0310b904965c588588247267c5f5838c823f282c669888110e9044e5ac8112823b253c08e4113929e044a08ec8a30005044e452800282232a64142410f80aa00f4130410d807a0a6a04ac9a5012a266a019c033000e1452054c0070c563522001c00301521e3a085c82b180104260ab813302ba213c4f9410589fa2672080c3b5131103fe3ed81a2812f025c4cd40fd93a2269207ac68b134103a602a876681cf00f4161409b80aa026a071c0550d86269a070c05516ee269a06ec0551642269a06dc0551381035e0dd83d281ab043440940d380aa2c32019c03313350346171899a819f0b8c4cd40c5861a2942060c9a100aa2f543ba8416817f268c204810b138902ee5c5837e8007000c24f40b9909e20641a740b788520fea05ac9a115e6253202ac0551335000e47c80031569008601089a6803b00744d340b1800a269a01fc03f134d005600a89a6815f09944d340ab9542269a054c0030f45029627389a681430ecc4d3409f8a7e269a04ec0031429026e5f189a681330b644d340938eda269a048c7d1134d022612089a6810b1e644d3407d8136269a03ac799134d01ce3d289a680df000c22740699842269a033cc07134d019617b89a680bf2bd44d3405d905a269a02cc5b9134d015e2e589a680a315a44d3404f8b16269a024c951134d01163cc89a68087255c4d3403592da269a017c973134d00ae4d684148043269401686cb0bc613c401a401d934a00160028003005d00160018021008a268c3cc8049113234b44cd804f000a340c286886d140a33bc4ce8b1d157e2aac4cf8d6f1966218464f851d00aa2f5420b892117162bc4493892f05922d644408003161e2e7418d88c1147a2dbc17f8b551a1632540328a80800b268c022899b182200b42f180210f320124523895902d201641a78005025e010c4cf818f0006266c4d180210092256439c80450f32274460880cb133a09143fd8afd11522e9c16287ea800b267c002801d09d61b2c028400580aa063c4e885e30196089c015804d00ba00141ac805f00ad010e3cc804300390196585816c80bf18d42f180550d0e2f041f9899f1af6063c2158bb480bb178c0658055044e18c402e82490d0e2f044cf8111031e2ed436f81d1093a02a40f28b5a80bb0574686405992b200b42f18799109e0dec4ce801d09d61b2c53c8051814203d2027c0451346266c1558407109e26041fd82150426221404681ec80931e940244045808a267439280210006266c15b82bd057e28dc3d28049009e1e9402488ef0bc6026c010800313360f5c27786970996267c319806116861ed452e842d113224c42b0404f933e01841b1852c80931a7c62340458f4a13b42ca82b70f4a1c944cd899f161e0a5c2f188ef0d9613c40cf879914860eb4220852f116500860228977134a1a9434c86a711de015c4cd802106d225643cc89a307ae28144ce80590882134c51d82d9011a213c1a782bd133e27ac222806080431a9434c89a500ae00844cd80830d4a1a641138055134a011402b88ef12b21e644d18375140a267402c844109a628ec16c808d0c9a240a010c9a50042266c587899e8043269402286a707ae1e6447789770d4a1a644cd84410042055c37e80510556193c352869902ae25644eb84d317521dac51d81c50765008634c88ef0d4a110451986a707ae1e643d28359009e012401088ff109e05c43e082d880431a644bb899b134a1a9c1eb87990f4a267402e869911de1a9422083590d4e0f5c5198021009101761a78351057a01741c1866f12fa267c02f89ea80bb0cf41b185c480b3089c4d2814d049608840cd814880af23bc5db899f161e266a028c6fd11de213c2a184f1133a2564260404f852e321a024c00304c613e44ac82a0804323fc49884750d3223bc352844106b2266c3d286a707ae25cc51984d30a320cf42e4899f00420c8a022c9a50d4a1a64016804502760574686404592ee266c4d282b7009200744ce8c3106d20dec01584e70f321a9c4b689731466011431a86371346014423a893111fe16b402b822700aa00144928085009e267a02bc6e706b21464010899e80a325dc4d282b70f32012400e899d09ce30c41b480450c6a0dec4b6897300a21a9c519800304c613e44ac82a080a30d643758c2104b602e2010c22700aa063c028818f044e0154046820702861d6c05486e503a2008419e40518a0e0b3416b833d0a0604441f381d1040605ba027c18f189501164d2802d009200744d189590d321a944d28977056e266c4ce837b099613cc3d880dd18620da401584e7044e01543cc868f12da25cc32584250c1a1c445e086ff042a084c088839501a2011404688a90fd5012635383d6808b000c15082d50de2130c0e8401d8006) (ReplayFast.packedGroup 6 0x2c744338d03018500c601e80551342006c3058015005e148c27b8b0b0a3e2e745c584191946223460a888110c6049438c8caf0dc2266c55f8cef15a600c4277811509da35bc6968b1d10ce1f0c4368a5d144a23bc5ac811d16de340c51e4031802a00bc28f8ad3007a01544d0801b0c16148c27b8b0b173a2e2c20c8ca3111a30544408863012a049438c8caf0dc201f435d85e319de21844cd8cb3067a01cc37280310ce200ba018cbc10a4e18dc3198a950dd21bdc2d08d6f109e00c402a89a1015208cc61a40319a5a0aac3dc8c9f11822894159803a805f00bc00d801500aa268404a862b198a01f401380350b5e2b4c6b78aed007a2e745c584191946223460a888110c6049438c8caf0dc21aec2f1860b19de2184659803104be13dc0878049003601544d0810f007a182c12f84f71ade2e745c584191946223460a888110c6049438c8caf0dc2178c00a8cef10c232cc4158d2d00b213a44e4874b193e23045348a8110da297464a874d11de33c4020405980aa268400d860b09a501263e187cf097e017c32a84ef022a13743028d2d0e8e21b452e8c9f144a23bc01d4031802a006c02a89a10c16025403e8027198a00c4576403b95022d6464a8a39023900d6576805513421aec2f1860b0a4e19cc128883318a100c6269864109d21e2c284402f802a02546628aed0036009c02a89a100fa1aec2f18031003602546b7801500aa26846628aed004e00f45ce8b8b0832328c4468c151102218c0928719195e1b8403e86bb0bc6182c6778861196620ac51a8d2d00921f0c4368091072a04843fb8a250e961b14686802e80631f3c25f80310d8a0482018cd6f012a005402a89a10036009c01e8b9d17161064651888d182a220443181250e3232bc370807d198a18ac35d85e30c16266c55f8cef10c232cc2c280db1a5a154c58e8b0b10ce1f0c4368c7b072a28946868747005f2d6464f817b0239009e02a89a1005e1b34071401b812a2da401e8b9d1336009c02a8031021a0aac42782ad0822305445a85e7007601544d0862b002a00f4477858901321e44147802f006a006c3fa87f9112232e40448bed0c76147c52087350e6e22f42db403b80760a64657403b97d6009c02c899b00620aac00a886d1a06266c1b2803b157e33bc04e8b6f147a1f0c585807b163a032456b409d802a33bc681886119660344497886d0592251c08e407b80aa305401e846080bb2dbc03d4049807a2e7442c8055182a0b3a021c01519de218402a8c15193e00f45ce810d111a165c4368cc518f635fc021804900ba0b3c68180c280f7251c08e405d818e20d42c74027804e01644308cb300aa305464f803d173a15142cb892f002a21b4677809d1a060a641648caf118228f45b789470239009e64f8015198a01646778055182a2684430803d173a32cc2c4802f006a0174013809d111a01ec2cb8a81125e32544368d6f1a060a6409b85d2811301544d0862b002a1e4444889a3081200f44cf8cc500ba162401a802f11de022428f879b014e0d8c081897c814f1fd43fc85f113ca2fb41d5817f109e042c03386f313bd022602a89a10c561e4427a8073007a23bc2f78cb917da13bc5ef8a5705021e1c4138088803701544d08035005e23bc315879109a6190445584e90035027601e8b9d0159009e5d78bb114b20ae43218aed0a4618fc27b8027191901ee02a899b182a00f45ce8a05059e2c2c249405d915a22a4150401b80aa268401e86250d2618a200ac99b002a02744d280bf00ba006c4d289a308122d241b088b507f20afc20e842300f6004460280b9014d017601e80151346025404e89a5017e21bc02a89a10d76178c204862b133a13c436580e10d9226ac313802f0bee21346998b4b05521e1c02e820a817f266c1b081470282056c0ac84bb060e0af41a6407b934608e41b084bb067211f403d87f3035a119c05f40ef9a161742028c2c91182014206ec5c110b902e607d80df1389029e4d18361143e34f44be83531885027600a80311349026e436876880b300c46964051947a01065ac8b6f023900564cf89a3013a01544d08059134a0f5c4cd80dd01361b141b080410576015c02884f511de01544d08aa9133600d4017862b0d76178c30581210f22005404c8a3b197220f405c85310e4a04fa020c8611966015460a803d173a2e2c20c888118c626842f186bb00b219944978961195e18ac0878d1b01ba00bc04d86c513362aa4310899d133e04446b78abf163a268c5f58d7f0b4e010458587dc80b3025401e8055134201642ad89a5182a2e745c584191102318c42c80a71336020c4d182ad060a0d7441482fd020e071c4f440a7859e01544d080590aa6288401e84f10aae178c4268aaf173a2e2c20c888118c6223440888590e32305465786e11ade156c6598d1b01de34b44308c9f150217043a98b59023a2dbc6818a3c80b326944cd80091336267455f8b1d06c204ac1a8805900aa00f45c58b9d11023054585886680b3016402a89a11a2e346418b83151002201451140599ade016402a803d134a340c6968b9d171610644408c63111a204442c8719182a32bc3708cb31a3620e45ac80a71616266c01e899d157e2c7402a8881171630545ce8beb022d029e6b78cb31026326442e8b6f014e21844cd870501b210ba053cd0b16aa029a08bc7dd133d))) (q (q (ReplayFast.packedGroup 6 0x26742788847080e02c447a81f100d6090c1b180790c7221c410081fd0e42179404e80c50b4a006401c836d017900064cf899b00ca00fc4d08001044e0124019899d09e2063c35981f104920024477839103b2173c63886fd133e0194019899d09e21c8449540099336267c032803f1342089c02a8033163601245ce801313462aac5c58d0117aa305c05d802b19de12245788caf0a1622046bf85a7001225ac1538c9f00f6104c0c287271ade0292004c99f133601944d2803f1342063c11386b30492012400989a303e20004019899d09e2211c004881f063e10a407c80c300b229142e189bb0d79004e01f89a1134a004c4be899b133e00fc4d08055044e268c0c786b300f221c40ef83490b7d00ae4cd899f007e26840c78055134a089c04189a310e2011c04a89a5057a00aa04acaf30d66077c3cf4047933e266c01f89a1044e063c10c402b933e266c01f89a1044e063c032804900662674278802b11de031c04a402b9336267c01f89a100aa01941138083031e268c023802b0716269443880910d660fac0ee81388057267c4cd803f1342268c02a818f10c201940198b1b044e01245ea8c170106315c05d8b9d09122bc465780c9193e0e7c0688cb31502170428588d30056267442384f111ea150c3858b8b1a0221c40fd89a506e211ac4408d03019e01cc2098d7f1a861fb442b83fb1076342c3d980a108460c9c4da84b31616060a068cbcd1349033e4cd899f007e26841138065009223d4019899d012a26443224095933e0194019899d09e2025413640c9933e266c01f89a100aa063c4d18c4d01a60194019899d09e2211c4d28273080e23d439080c90f1a0b7c3bd40c986de0a9c4cf899b007e26841138083031e268c0328049006626742788847134a1acc0f88249018a29bc08240c7872219142f381be80cb26944cd8721001201944cf899b007e0834421899c818b266c4cf818f044e015406988710e2207740f087970779030e4d2840707f502f64cd899f1342063c11380bd0d66091c07840bf99de00c464a80a48173269421281eb063a0eea058c99b06e602c205bc2b702a6183203bcd0319de01dc164805c816b21b46818be507021d5c05b40139336089c0cc8153043100464cd80110026066405a407d9aee266a031c02900850186030899a807f00fc03e8062816f00f402e40b188de03aa057c88117aa30540928412807f266c00489a4805f2e2c0174033933601f4106402b8b821d3200ec0330055006e019801d0d96178c1d6801b05d600fa013c033004d00d60198034815b00cc27a4005806600144d3408580660212055c033003902a601985d2814f00cc058402180660082052c0330311028e01988f2814300cc468409f8066029204ec0330141026e019809e813300cc04c409580661de44d340938066162203ac03300e90246019831280cb00cc032408b80660ad2044c033198901160198044810f00cc5b4407d80662aa203dc8cf073e00ea03bccef030a00f2039cd0310b901be5ea899f17d619ec08f406997160ed45ea899f17d619ec0d08a0b04a9014664f805103ce1c4a033c2f90925017e640871301dd000e65e895b0ae6000a02cc5cf0db1015e6598c9f10c22a0406e4051993e2f94389802d085d013e4d18d6f0a022d6464f84b7023900ce4cf806f134500ae27a80ae80371b2c2f183ad003a26944cd803f052e006c31c85fd0056013c0008a42804f2694016803314260adc1bd80c5021601f430586bb004e33142f1809f1392149c46a80f90cd219c457688270f7a0582024c9a1031e087c4d240439ade268c03b80870116000a020c1b9036602ca006c881001900f643682828077340c04d403596d20eb432280aa806321b4512402f910205b200dc4f10d96132a00ac055182a165c0678c9e800f269402a89a10036267400a800701250056696801b002a340c0184015806a00bc00d8015012a2da438f87350e62331401e80551342267436584f100ce1f5c28f85ef15a62f6c64d862704ee03fc1504035805e1c940518055182a00f45ce801b163623f40178095002a0a64657851d0cca21b468188ef1afe1c946968cef10c2268c07388f5080e030a017c0350036267401e805513420054502886d1a0600bc6968b9d163623f444684f119de305409681190a9635bc14c80a3195e1b841568050806b005404a8cc516d231ec00d899d109a00bc696803d00aa268436584f116fa0aa401a8411055a02da01acd0300630054677886d10c232cc02a8c15007a2e7458d88fd111a327c2cb892f059226745028299195e230451e8b6f128e0472017c09500aa268435d85e3005e149c305801b133a005466284f1109a2da463d852a805f006c4ce8055134213b42d7802f0c161c0442684c50f720bcc27b402f80aa26843658a4301d1006e04a8b6900aa26842f1899b006204b400d800900aa001c4ee89a68037005400d802f0a4600f402a89a10d76178c01885af17822a543758527012a015c0138c15171610646518881173a218c0928719195e01f4662860b1a5a19042ec80350c061c94021810900d100d64cd8d2d007a01544d0801b0c16005435d85e3006216bc29386e9005e148c5e08a95012a015c6bf84f7161630545ce8b8b0832328c446888110c6049438c8caf0836331455f8cef10c2176437d86030f72) (ReplayFast.packedGroup 6 0x2c6c4e78249048e21844be86ed116e327c278831b0da602340ef8a811a3600742c1823510e235fc1b58d6d07a2028a001c99f1342063c0018a311349000e4cd8007002a00240058017133e007c6bf886d1a0633bc0608881182e2e744d28b89041a2e2c58d86d31a020c6c1648399007a2dbc3d980030052104c1e9401f933e266c4d0818f044e087410682190d6626742f3824911de213401a401d933e266c005820d0be9006633d899e802f2f54003c00b000d0056659800b8016268a007c20d163602ea005c9a5133e003c00c8b9d004226840058b1b0e1e223444582b7003a3054212840d02520fc43258c9f171604942cb88810e3232bc467801514060a2438d8023002e1c3c16740178012266c000886d00ee0d84239807d00820e8200ac009133e266c00c8b9d0e1e22342cb88cf161621b400e83c901da219c1cf8077016a0d840418ab319a21c6c0db80230165003e4cd8019173a00844d0800b163630540078231024a220400b8001133600645ce80211342002c58d870f111a222c00782311102049438c8c15195e12b415b801d045a10944698027002a071c3ea81291822007c64f8379152e0024000886d00ee01f465b40278012266c0108c1500322e744d0800b1636222c007823111021c3c0928719195e223425688d3003a10943df80b50252327a00bc70f059d00565ce80ae801f267c010800f0002266c15b8c10801f003c1bc84851336267c60a8019173a26840058b1b11160adc00e801f15e232bc2068b4701da0052007c99f133600645ce80211342002c58d870f111a222c0078881003a103400b80ed047a1c6460a8caf095a0adc325850116162e2c64f8867119e0204016401f8002158c0134015801200645ce89a100162c6c387851d182a199411e806f11a6007415b864b0a0202bc64f87bf0169003e4cf899b005600645ce80211342002c58d870f111a222c15b801d0bc63054212840d001e005432583fb0a022e2c092860b0816327c0808881139232bc467801f078a11ec0b9805300fe01c4199820f0135007e4cf899b1616032c54b89b510ce00b41b08083003e1dca007c99b133e00240158019173a00844d0800b1636222c387801d182a21b4065840d1a062f54007804d15e2142c0418469195e33bc44089b5047a220c46982c9009d00b6004886d00ed00ae15b80fc804300044cd899f056e304400e81f7031e089c02a80cb084a03cc1fd83f1174e003c03c8af305120efc1c5838703ad00764cf8001133600645ce89a5056e00744d08c17041a2e240088055044e063c0028b1b17162f544a686b301820c6c05d8d0103e20554285824911a60eb46678cef1a0601d4056886d004210a419a4021801201545ea88810186327c6b78185006e02a200ec019010e02b42f1801d0042046c18740199336267c4d28b0f005a2682006cd031071002e00089a500160dec15b8562801700044cd899f1346269406582b7005e2f5400c842515fa00b40948c110c9603f464f8b8b174e002c11380b701a600cc006807902e61c444f180b8801b00044d282b706f60d3c4cd899f0096037c4d189a506f60d9464f800d0512002c122822500c100364cd899f06b6012c06f8afd084a032c15b837b140620ec16e8c0d174e016c689400b80122e74005848915e2249c4368c15001a32bc0154019805e268c4d2801d0d9600b400c402f86f6009a015c8cf00ed009e4d282b70bc6109404480870dfe042c32589c90c16176200ec001133e266c58e851d16160bc440889a5004e019c4ce801d11021c640168b9d1346169c6b78cef084a35fc33d82b712422afc1528c9f124e27945c585f3181200ac466802f00aa3052013c9a5000226741bd82b70ac500760008009133626940028c15163a147458582f1102224844ce8abf007e2e2c0168729173a32bc44084ad0566234c022809f054a33bc6b78c9f004e06140c080310e4e2d642b68b6f00390116000899f133600244d28005182a2c74585899d157e14741788811007e2e2c3948caf124212b401688810566234c5ce867b008a33bc0478319010a340c68b8a5f01262f540c08d6f0f7e2fac21880470eae2d62023c001133600244d2899d000a305458e8b0b157e147417888110e5232bc3df808f064a00b44408b9d08620a340398b6f003a025c0284045933e266c00489a5000a305458e8b0b133a2afc28e82f1102200fc5c58729195e2484256802d11020acc4698b9d0cf635bc0228bd503021efc157803116b200f45b7801d01ae2fac2184045808a024a01fc9a3134a10243ea402b91a600aa01cc2af003500ce4cd899f044e063c438402b830a006e0048031007a044a00cccef173a2f5424482fb01563054657854508360a6c09188d300320614018802b003602ba015c00919de1c9c2b68b6f0f6600760048062803300642f188ef08820eb400e40199336000464f82a51339004e4cd80e5133d003e007899e800b266c4cf899d000a0832004cd2d0003266c4cf803f182e268402a8bd5044e01940248b9d091200cc58d8af1195e142c4d2899d031e220427889a3005633bc00086b30492002464f8861119e024407a806b0bce2e2c05d85e506c634040c2809d1afe169c2098be51ade02fa004c99f133600fc4d0822700ca063c4d280010d66091c11d82490026268c02480550066)) (q (ReplayFast.packedGroup 4 0x1455f851d182a105c2cb82fb125e32bc46080a90fbe0094091400d9afe19d42d38b9d09120bec00686e1001e006c4608177182a0a6c091400d933632bc60a8145071d00064cd8003010e268c2f180010e1202b400680d901160264527808d0fee0042006c009002a005c00580031ade21b45c588810002029c0e78419082e305436982fb195e048c68d800d16b2340c64f8861140a2a042e0803d16de010c02f8d47082500464c681291a1a0ec41d781a48003005400480170032002c4cd8001133e2e2c20c841705f635bc4d18beb122e35fc2d38011161e2e746518a0b18121b8400e800b002e00640008015000e266c4cf8beb122e2e2c20c841705f62c3c6518a0b18121b841be818f0b4e032c156806d01ee04a4155815508462c14677801b073201a458e8b1b06ee03345d38b64803b327c4308a69014600ec540805d023e00f468088c1163633bc15188948023005c004800b002a001c4d18b8b0832105c17d886d1a0630540e78caf02461b4c68d800d00ba00f402b80d5131a2e74057400f802a001c68d89a31ade004c2d38cef0071000e4cd899f002e268460b8003134a2c3c5c4800e8007269400080170016267c00a899b000e0024001808306c226840c780c1044e305c5878b89002208344a686b302aa2c1425d84bd133a) (ReplayFast.packedGroup 2 0x9a50032001c005801717d6245c4d18d6f0002004c677800d0032001c00a80090016005c4cd89a30002004c677886d1a0635bc5f58917000a266c00189a3010e036404c87f7011602340568709149e178c0084005993e2184502899d163a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x41000a0a0000040a0001000000004000084084000000020000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x41000a0a0000040a0001000000004000084084000000020000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x41000a0a0000040a0001000000004000084084000000020000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 86, 91, 98, 103, 122, 156, 173, 175, 182, 205, 207, 213, 215, 228, 234] 0x41000a0a0000040a0001000000004000084084000000020000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j16.mp hpred)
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f88e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfc5f13e0)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe0dba372)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17e2ec4f89b)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x111e1c436)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd4da2246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622bc5382f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x132834)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15629c51883) (leaf 0x148860))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5563234)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x11fe38270)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcd593242)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc558a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1025fd260)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe6dc6250)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x15623445883) (leaf 0x117e2826c)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2744d88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdbdb035e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10d613266)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc778df)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf55e3258)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x16224446889) (leaf 0x13b846)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x120890)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xff5f725e)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc037e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de3ac578ab)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x13224444809) (leaf 0x114e22442)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d81b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd85a9248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10a60d418)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf15db256)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x13a844)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd159b244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b45582d) (leaf 0x151872))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x131832)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb155b2b4)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x11be3026e)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdedb624c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10fe18268)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf95eb25a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x13c8c8)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758730c)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12f8ae)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe2dbe37a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2dc578a7)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x113e2043e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4d893) (leaf 0x141852))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2bc5582f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b414)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x12b826)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x121e3c272)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4e821) (leaf 0x14685c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc838e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1378be)) (leaf 0x1ca31452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdcdb2362)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc56891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x10e615266)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x85)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf75e725a)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x12964b276)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xcb58f240)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x19222424809)) (.fork (leaf 0x1d62b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1005f93f0)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1288a0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f63cc5d8b3)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1368bc)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422744d895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12581a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xba16c2a853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1338b6)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12c8a8)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xbc5712e0)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x14224447889) (leaf 0x125643484)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10c16f) (leaf 0x105e04406)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844e891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12a824)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb355f2bc)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x11de34270)) (leaf 0x1de3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdfdb836e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bb))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfb5ef25c)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x12d653278)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 24 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc6d8623e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfcdf23e2)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394568a5)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x11361f26a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc4782f) (leaf 0x153876))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1662ac51883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xb6565234)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x1398c2)) (leaf 0x1de39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xce595242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe260)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe75c738c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac6d8cb)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x118e2a26c)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdc5b1360)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc568a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10de14266)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12d82a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x16228448889) (leaf 0x128649276)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xca58d240)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b45582b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xffdf825e)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe45c1380)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1722dc5a8b3)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x19224444809) (leaf 0x115623444)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd95ab248)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xba16c2684b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ae0e41a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf25dd256)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xba56d236)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x10d18f) (leaf 0x124e42274)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x105603262)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xeadce252)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x138840)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdf5b736c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7))) (.fork (.fork (leaf 0x106a0b) (leaf 0x110619430)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12e8ac)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f23c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x12c651278)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc8589310)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe35bf37c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x114621440)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x124898)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x154878))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x109e0c416)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x122e3e272)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122894)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x103e00260)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1298a2)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x143856))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdd5b3364)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x134838)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x87)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf85e925a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x12a64d276)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1308b0)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe65c5250)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da394668c5)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x11762726c)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x20238440861)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x10ce12266)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xf45e1258)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x126645274)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb615429813) (leaf 0x123896)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x620bc1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106e06262)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xecdd2254)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xb4561234)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x11ee36270)) (leaf 0x1ee3a4738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe05b9370)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x2bf))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x11161b434)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xfbdf025c)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4d82302)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13d84a)) (leaf 0x1de3b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc658523e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfcdf225c)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12781e)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2d4568a5)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x1358ba)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd55a3246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45788f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1328b4)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16629c51883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xee5d5254)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xb5d64234)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x139842)) (leaf 0x1d239c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe75c7250)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac668cb)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x19623445883) (leaf 0x11862926c)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdc5b124a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10d613424)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf5de4258)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x13b8c6)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc9d8c240)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12222408809)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xff5f73ec)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe45c124e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac5d8ab)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x11562326a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd8daa248)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xde19c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e264)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13a8c4)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1318b2)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea5cd252)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb1d5c2b6)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x11c63126e)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdf5b724c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc54831) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x110619268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5a034)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12e82c)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16e2644b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc7d8830e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfe5f525e)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe35bf24e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c578a7)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11462126a)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac4782f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c264)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2a4528a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x12263d272)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122814)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1035ff3fc)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x129822)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be36c6b8d3)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x11a62d26e)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xdd5b324a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x10e615428)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf7de825a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x129e4c276)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xcbd9031e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x130830)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe5dc4250)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba354668c5)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x116e2626c)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12589a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10c611266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf3de0258)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xbcd722e2)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x16224447889) (leaf 0x125e44274)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x123816)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x106605262)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023e4748b9)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a8a4)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x11a804)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x11e635270)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe05b924c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bd))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x11161b268)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x6b056)) (.fork (leaf 0x1722a453889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfb5ef3dc)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4581300)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x12de54278)) (leaf 0x1de3b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16a2744a815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc758723e)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12f82e)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe2dbe24e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3945a8a5)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x113e2026a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1de3ac738af)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10960b264)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeedd63aa)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb6d66234)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x12163b272)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xced96242)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x150870))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x102dfe3fa)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe7dc8250)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1b235c6a8d3)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x13783e)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17a2844e88d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdcdb224a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578ad) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10de14426)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12d8aa)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x128e4a276)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xcad8e240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x15222414809)) (.fork (leaf 0x1762b4558a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x128820)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13683c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x133836)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12c828)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0xbbd702de)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x125643274)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd259d338)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105e04262)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e891) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619431843) (leaf 0xeb5cf252)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb2d5e2ba)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1388c0)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdfdb824c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x110e1a268)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x6704e)) (.fork (leaf 0x15229c52889) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfadee25c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f2fc)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x120810)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfedf63ea)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe3dc024e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1622bc568ab)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x114e2226a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd7da8248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d264)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb8d6a236)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x13e23c4580f) (leaf 0x12363f272)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 71 [69, 79, 7] (by decide)),(inc h 32 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd0d9a244)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x103e003fe)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822844f891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe95cb252)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x11b62f26e)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12681c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578a9) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1348b8)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x5602c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf8dea25a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x13c848)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1422644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121892)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba1540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x101dfc260)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe65c5388)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x13623445883) (leaf 0x11762744c)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb024a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15687c))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10ce12422)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf4de2258)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x14224446889) (leaf 0x126e46274)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62744d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd45a1246)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x107607262)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16629451883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xed5d3254)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb4d62234)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x11f637270)) (leaf 0x1d239c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2844f897) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe0dba24c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c456891) (leaf 0x63e))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x111e1c268)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xfbdf03de)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f80e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x13d8ca)) (leaf 0x1f63b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x103220dc1530a69106637a8222882f053c0bb822a882711bc4bf846c882323bc29a898f0a6510363c3878f11f208ec13d440b839e08aa203c8fb0e7a26b439b416796da059c5b743d387a623e21f8c8ef0c5214741f8434d869a23f21fbc6690d850fc647783c1106614d21f7c0b5064a04421f6c24f0b3e133c26343e98af215fc1e843e7849e133c28c84c687cb23ec340873487c71cf44d0873a87c323ec3a3889d0e6d0f7e316863312110f7615d83db86de0d221b8c37111e90f463a283d087b30a4413d83d7848a091c10443d387561c4c1e8c74904550f3e44b888706a10f2637086e504450eae47c870f039e1c4a1b0c3610b8d0ea6121823d847a08e4104424383f60d1a120c243048208221d3c227045a08a21d2cd6f1afd0cb61968bce87470cb45e643a1865a2f2a1cfc32d17910e761968bc6852b0a54571439b852a2b821ccc29515bd0e5e14a8adc872b0a5456d42cb85962b521c9c2cb15a50e461658ad0871f0b2c567438d85962b32169c2d3156d0e2e1698ab487130b4c559438785a62ac21c2c2d3155d0e0e0058aa686ff0bb452a437d85da294a1bdc2ed14a10dde1768a4e86d70b3c51942dd85ba288a1b2c2dd14410b7e16f8a1485e30b7c50942c9940a0bc416489f686c70bc44f9435b91da0f4a052c8e701490d1e145827a868b159426a853a868712bc2588908867719c43ec87b0867319c43ec8698866f2f845f183358d0623ea196cbc300022f1218cc03b11ed0c5e026804885f723bc29d896b0a710be65158a2d05c7101c47942d5883623ea169caab049e2ab2165cac9159602de05b88f4854b2ae449b8aba852f2b9457380e4852b2b5c1298ad8818b2a6454b893114dd024e0498a828017002c5498a830526002c17282ed152603145228a5514ce002c17682cf1526031454a8a7b14fa29bc5318a5305f2290a149ca59125e296a062ca831476248c51e400b85f603141768a5705ca29241718a3905ba28a414b8295054a0b2c1698293001635f46bd89b88017002c4e3429385262752169c2d313bd0b2e16589ec854b0a944fe4295852a283214bc2d51435031617682e5059e0b7416f8a6b14da296c52a8a45148e28f451a8a23142a0c5c164829713ea27dc4f889e5018a278a18bca05090e280217dc2ed05ca0b3c53f8a8114de0bcc5338a55148e0be65198a2b124228b2179ca6f14b224a452d42f185e2278412589e285e30a5c4f242ed9496094452642e5859e0b8c51b42cf85ca0bb416782c9052e281c5048a0113ea27dc4f889e50186278a176c2df142d0b9616e8a2485c70b8c16f82d514310b8e16e8a2685bf283c0018a1085bb28741268a1e85ab0a541678a0a852b0a9414a89fa854b0b2c15289ea85970b4c16589dc85a70b4c16a8d7b1af226da16ac00b13890b4e14989d2859f0a5416489f8852b0a9414a89e8854b0b2c15289da85970b2c1678d791aee26d2167c00b13850b2e14989d085930a5414b89e6852b0a9414a89d8854b0a941648d771aea26ca164c00b13810a9614989ce852f0a544eb8297054a35cc6b889ae854b002c4de42978526272a14ac295052e35d46b989b0852f002c4df4295939a0a4e47589c88017239c4dd4009801225a400542758012259c00542718012259400542638012258c00542558012257400540078012253c0054005800a24640034253800a245c0034251800a24540034003800a244c003400180022444001424f8002243c001424d80022434001424b8002242c001422b91da23a4482422991d6239c481422391d223b4480420991ce23ac47f41f991be002a0fac8b9001507be429800a83db213c00541eb8f42002a0f4c697000d079e34a800683cb1a4c00341dd8d22001a0e7c68f000d07263468006838f1a2c00341c58d0e001a0e1c685000d07063308002837f197400141bd8cb6000a0ddc659000506e632a800a83631424003419b8a0e001a0ccc505000d05f6281800682ef1404003417589fe001a0b8c4fd000d05be27d800682bf13e4003415b89ee001a0acc4c50005055e260800282ab12fc00141538976000a0a8c42f000d053e2158006829b10a40034149884e001a0a3c425000d05162118006826f10840034135883e001a099c3ef000504c61f68002821f0fa4003410d87ce001a085c3e3000d04261f08006820f0f7c00340fd87b6001a07dc3d9000d03be1eb800681b70ea400140d9874e000a069c3a3000503161cf800281870e7400140c1800e0e6c00240bf800e0e6400240bd800e0e5c00240bb800e0e5400240b9800e0e4c00240a9800e0e44002409f80060e3c000409b80060e34000409980060e2c000409780060e24000409180060e1c000408f80060e14000408d80120e0c005408b83da0012043c1eb000902160f4800480f3079c002407583ca0012037c1c90001019e0e3800080c30714000405f8386002202ec1bf0011016e061800480b303040024057817e0012028c0bd0009013e04d8000808f025c000404580c20012021c05f0009010602e8004807f016c002403780b20012018c057000900b60218004804701040024021807e001200fc023000100760028021000d006e002801f000d0066002801d000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x92c2b544b58a2223f2259c7d50fae12d425943fb849e0374058809c87bb10f41fd4345868a23ba19cc00506710e061ee88fc80130c9c00482a10701173e238897508ed173647985cf12ee173220dc41b11dd0d461a888fc86930d2447e435386a623f22e5c5cb11e517262e488f2800f001c32b453d8a7a23ba12bc25711f118f6000866284c7098c42b4639800a1a621bcc27506f110c612884308c671c5447c462d8e7a23ea315c73711f5187e39f88fa8c2f1c4447c41cb8002072a304c71311f10fae00183ea8c07093c04e425984b223e212fc25f11f1097612e88f88beb093402440258496009219ec2630679041608288ee820304044774103820623ba263c24f098d058e0b188f48a6714cc477453b8a7623ba29ac53511dd17ce13a88da844b089447b421d843a23da2f8c73b11f517be39a88fa8bdb21c447e45eb90ea23f22e3c00911c9171643688fc87e7171c47943e390ee23f21e2c86f11f90d2e1a588fc87130f8c47d437b849a0fca16fc00907010a4e41d85390f5900be01783c511dd01ae1c4806b15422a5c2548a9880d717141bd8a8305260dec54185c500d60b7c53a8a5d06ee15dc17c836505e216941b189ef123627c2149ca6f14e60a4c16f406b94b201ac52d45e9990213e464140ff81fe23ba2f3c07b00ee08222f2c625080a11ca2f1c0df015e04422f0c3c108b9177e055811f0235177658d856d1639176e15a82088bb300241c045d7908e175641089a3103516962d28a0286f70dec545458d8b1a350a2e9c58d1a8117161bd8a8c85f30be451745778aee28fa2e0c843104116fe68e88491a3d08be619822f186916ee640874b190516be00282288b572ea40d68ba68b532df45b08b588b4f09e4493828286570cac47b447b910221f448444598e8e1d0c48443db8dc61b9c1d6c3db11f90e0e143829d05050df619480cd06010dae35183b90d850bce28c851f044506b60d688f485db041c08686c085cb09943a588f88443088447b42d38a5a14bc11142cf84960eb2165c5290a46088a152c8f30b9e261c2e5429591e6221411bc4d30b8d024e61982371869002e15285a7052a0b2c16e8ac705a60df41b5800b059e0b941768aa7152e2aa452c82f30126296c54c84591459024e5198a470126296c54c847b1479024e52a8a4314a629a453d8093151d0dae1b58a630706031453b437d870603141be8a7b1522002c55445a7852e2bc2152cb051606169c57982a515e9169e16e8ac307260e6c1c5c29715dd0b761c585a706f62a4416e837d14f9169e552837b15162a0c5518a9912662a5a1bdc2dd14f229dc17982df8592297a16ec2c906d62992164c37b0b4e16a416e82df0b4a0b222d4c2f91461169e2bb8a408b4b23dc500803d13fd168e5da8007176d16565f7800517e1164e47b8bfd040e2ffa2c8ccb508ca32da2c7cd15107a344a2c6cd3f0a7234f22c1cd5f04ea35821bfcd67001235a21bec36b14d20dfc2bb82e514890dae1be858305f20daa2c1c577148505860b088f48aff23cc442857989b6171a2bbca3b05aa28f202bc11100ae04522bac7850efe24220e9c00103ee074a2b9c1d504ad074e0e981ca8ae31734479456f89b617322b5c435076a0eb22b3c0b705aa05822b0c433086a088a2afc82d103d15763d8899f0f65156e38688f88ab31714479455196da2dbc30188f282cb059447a454d903a2644411434f869e23f22a3c44f0c8a12522a1c8fd114e21b229bc53711dd14e644a88f28a63126409a852b894608aa28ac07d054609f2288c88310ed0c16182830f120d143616382c504110c1e1838311120d142e47b84650449142636986dd045504d624c81350929141e0c2818d129a187225cc70f11f112de1af82b106a912d625b84b9121112ce3ed87d70faa1f6411584b3096a2422282ccf70fba33e2281c82d0d3a2072280cb6d02da2dba1fdc3fb08dd121e2c1857f121101e647b8487065210a410e811100f213fe02b822889fb1a6c11144fb88721dba27cc75b0eaa08aa08bc939022d13de3ef87e3121113d620c886c89e71ce447d44f18d3a1b0a10fc21f11ed13be5908b3689d723ec45386f50d0213a639f897b0e71139638b88f888c30aac23041bf837e070436144e18d02088a22ac45511dd106e0ab841a89bf13b43e444c18d9e1302268c7531211133669382631a5113264a38184883b069c20e44c58d021f22261ccf719f21f9c3f4822a8983129c3d244bf91f61e641f144bd90e2266443b44bb84fa256413c44b198ae31a2257ccc104aa330a234cd4908d1123e15d83488917256c1a8448985620d2a243c8f70652087a235c6f10df209e222fc45b08be1f32212c4251aa511a62128d5084b7096c47c44678fae1f5448444658f3e23ea231c50d09da0fb2230c35f06a5115e22b849a88bf07740f386c088bb18a421b847088b7070c0e286c088af25c424e444d91de18a428e817591de14dc0ba853488171134477414d829a102a22ac19902ee14ca205c40b0455114e21983f2889b066c0be8532887f135c115442f91ee0ca4110442d8f1e1dec13d440b88160794360442b8b2e131a12dc25b12a20972205c14d081510a6194811485cf33dc1738cf8884f1d5c48444259a9a09c46a744198dee1062211c629086e11ba210c51d1041107e21f846e883b04f40c1440d8ef6)) (q (ReplayFast.packedGroup 6 0x8aa17ccceb19f504b658d812d16390b262ee8b090b1d031616480c505f11f8658d857d16391f4e58d812716390e2647d83d109d20e2433f840f045513a627488fa8f8f23bc26a857d0a7517c63a4840f0be11f1666d8cea8f870e2c1cd47ab840a07fc10447a9827204ec10447a7832603240c347a597a219dc5e941458c3e05142f747a38cea1eda0cbc1970322241a3d0c4d90fb61eaa3cfc4c7044505f60be85708f3731e4647404b809617d23cbc0e303051c0e01c870283c7078c0e54793851e09ea3c8c4d30445042629a81090a751e2e179881c8f1333bc67f47858546169a172c2e504511dfe35d8591084a196c1c5846907351df613f895704f51dd65a58b608ee31614299476988061c623b2c00104451ce61de86c50e7204344b9847486f70fe41bd47638f5a05f43da4761830624fc0c4475f877e1b14087853687670ecc167475d893e25ec24c4759905a1d5e33a86c302161b2a3a9c3bd094611d23a8c3d1045619bc319474b905a1cd23a2c4a1081e126a3a0c30d06f91cfe47c8675112612e239ec41506f50c7e18f83008e771e1c1e084050c6211ba287c6290a1d1ce6086810b08e105261f981490ae11cde25083ff08e51cd638487148e670c4c47784db107e1eca398c06d00e20822397c6230e421872396c32911ed1c2e09e870a8e5320a441147258c46143e287861c820b23bc080893502091c8e1db82ce8e43146c28b82228e3f0ee4167471b8162180a38bc401094211ca38ac7b50f6619c4389c4d9045507763d981dd0f591c46335863c8e1f188c28e861c8e1b23e420185cb02a21822385c0730cc11c263ec87db0455045e08b81148bb70acc2ed470783a2072a381c02700e2032c012446188c223f2051c0a302051ba609e88f48dbb050c0a082088db307540e546d7815e180a36ac2c305820822369c11f024608a2367c2b90d9b0d7c1aa46bf8d721afc3d64661834e064c064818c8caf111c1bd420b84160834104465599b233a21cfcccf195a0e7a329cc871931194662e8c768c9f3174638464d9872313a19bc3371845192e6078c228b47303c61445938b46164a324cb73170d190e5b98b8c8c832d1c5ae45ab968e2d8a1cac395166d0a5e14b8b128b4b2be45894595852e2c322c7caf9161916362c586571935162e1ce865519110e761c7865318e50e3e1c7865118bd0e3e1b2864f18a10d961b285ab18750d9619b859518490cde19b8365071e0e745ec4337866e30421b2c58306ca19345cf45838982192c5c444c1898219245ba44c18982190c5af44c1898219045a444c1872a169459c4395871a0e54591438d852e0e345874317849a004c1208316852f0e1414b8afa84ab1e0c12a84c08857148412784ed09a610aa229c6f707f209342d0841508a50dd646c858a814f0dd405342c98592198217cc2c9150e0be42c78a9e870b0b241c2858315111336266858c8cb319642c6465d899a197235dc6590cb91ace67a8d048d4b33cc682469999ea340a34bccf31a051a5666a8ce48d2733546714691994a0e8a347cc7f19291a3663e8c948d1731fc649468998fa324a343cc5718d51a166178c448d0730c4622467d9862311a33dc39918350cb65c9832c8cf32e54196466796d62e02332cb3f16a5002e0058b2e8cc7002c5964661950e0e12164c66105922982330ca5d14e90dfe6ab837e873735541bf43939aae356a1c5cd551ab501ae0358b1686c701ac58a400b80d6002c58c42dd86c62bf2035c66107160e6c1c9806b05ba2b12330c3631601197e1b18afe86ff35641bf44259a9610922c6cd3b0b19197669c858c8ba734dc2e9465b9a6a174a266cd110999196668784cc8aef34342bb45919a1615da2b5cd090ad50e8e65983a2874332c41d044af995e12bc2c88cba895f12bc6634657990a1956637865398b61946626864f986e16ae6108595866e30321cccbdf07310e5e5ee839687232f6c1c8459397ae0e3a19bc39d0b2616545ea833717c916562ca8bf28b27164c600432d974a0cb21c3cba3070d0dde5d083768b472e741b2439d8c9a0e742d18b9b0b562eaa2d1c5a3177119365c2864b96e219265ad8643968a190659a85a5963e0e56585838d852e2bda1c2ca9d05f10a5e2c78297072a0e3455e8a9b07090a5e14b8ae88b1f2a142c1ca5d14e10bc64f882f0874b27bc178437f874a0dfc2c18d6486ff0dfc6b643a5874a163c2c18d628b1f0dfc6b544cd899a34942c78d1a899b133469745778aee348c2c78d188aef1334696456b8ad634842c78d168ad7133469543a38746164465f43a3895e332a1d0c3a10b2232f21d0c4af19910e7e1cf859119710e7e2578cc487330e641cf833717d90e7e2ca8bfa8733164c6044397872e0e6419b8bea873316545fc43978b26301a1c8c391072e0cdc5f443978b2a2fda1c8c59318090e3e1c78391066e2f9a1c8c59517e90e3e2c98c02865b0cb41c785ab17650e3e2d18bc0870f0e8c1c385ab17610e1e2d18bbe86ef0e841bb85ab175d0dde2d18bbc86cb0e7c1b285ab17590d962d18bba86c70d8c1cc806b15820e421b1c29715d90be617c8397071e0e1c55f42f9852e2baa178c3770aee0be41b282f106c6169226ec4dd11e50abe269859f098d027612780df015e027213ac2751182236a031c24f055e028404e4049849a018c02a80488a23) (q (ReplayFast.packedGroup 6 0x144604b851092bb0a2c141495b8802128423a42bd857a0afc493451185e6144249ac3b508ed199e3338b6516b1212628683488db722143d6414788e2051c2374695912623ca1d1cc330db630d2013c02711de092c0128223005e21221c8c3a30d290dde1bb839086c70d8c59448b780d62caa34ac8b70d29163645b8ce0895f12bc6438c9e87330e7c3d282f1074a16321cbc3970f4a0e6460e4929872e306245cc397182d12be25788b88743328c1d0492780fe249a31bc63711e5248605c8920914b005449446ed886e1bb2386c70d11e51fde0ff82390fed028e05188ee8fdb02e445247338c4a1fb20ebc1d503ad195e185873287fb16641fe8656862f003418b4201840224d2075c6a301d5019601a806488931bcc224471b857e1c6a304c60911f110262cb84cf0a2e131a1fac59908120fd432b49598a7221741a746a9827e039430981828b4b197c2d246a78d521a9c1114955914e0f8a4a9c8330fe9254633a882d0d85253e15e82bf0411253647e850d0695252e040827a927f063c183493b8a1a072a49cc4cf07e5228e47e86e3114e228a49bc6310afd24d615e87e6926732841d0493181c224be01c8024925703bc23a49298daa1f9a493c0810411249647e877d06960204366492385420a0a490c70909b21eba48fc8ef076a22f248dc4d3098d03ae1e680ea92331f6433f87ca8be722442f946cf827a014a366c2b705720822349c6cd0d9e0adc104469185460a1211ac07f0be9032e348869280cb01940658026846708cc11a8906922f0e3427787d29223244447d85bb11f1245664585699172327425745658ad21592489c19b045524466408269190508d66198235186908ce61a8c33046623da11ac23511ed194e329839e921f241c19081250229243635382d289fb1a8427e483981c620e2485c7770edd034606880d50411241626d882f0f59081e10388f690ff021c114450191de0f0443f420b80fe082a0b3c50102ce241a481c6ef0de6088a480c885112d1f8e18487e291ff1c243e744b5914e12d2478cb6d0bfe2dba476c8b719bd20e619481108c4f189c41c85f291d71004115471b81be1c6a474c2e304b1087e3e8898b0f9501e603c88f700660ca410f802d0851239e312840508dd23962cd888710f1238e3d789850f6918f6340863c91c3221443c4079807601e2388c69b0e21237e4168840909b213411148db91b623ca46ec8a710f1236e2cd857e91b3229c20c8878917f0a3c11f877c8893112439e413f827e23d2181c303063d14ae250852a917b23bc26d882f0a691c963228724891323f41af8488807b00f447b4859887611ca3c9c23d0f250a4e335829280bb017c02e81148eff1e0c3c6890889cb23e427286168b7f16fc3bf46598b7e1962348c8590d210e7e6668859073d15ae2df856a895f2164257465f874a197a2c9c7a50b250e463d2839089830e9417884c117190e5e3d283968cf71e9433d4363874a0d8a16ec3a505b90a5e17883a5052d01ae1d2806a871f0bc43d283a5071e31c219bc2f1074a1e9419b439d85e21e941d2839c86cb0bc41d287a506ca313a2cac2f1074a16522c1c3a505e2160a45dc2f1074a13045c34395874a0bc41ca438d874a0bc41c64385874a0bc41c240c5874a0bc406246658016199235dc5bf0d7513362df84cc8cbb16fc32e45778b7e15da2c8c5bf0b211a5666686948d27333434943a190b20e821d1c859194e0e8a45ccccd19a122de6668cd2916710f4220822291631e342f946038166180a376c6250dd9008e07f8023020522be06e80e104111bae05a81628a5323e411186eb0cd212e2075c4350a521c8a074c0e901d60822455c59b11ea069c0c548a98b522d045a548a581760f2c29845ff8c0217fc11546ed8c8a149c30e46098c2e266c30446eb8dd61bb411148a3910617b2450c8ef0a7a261429b489f83ee07f4104425b91f20a3c12d489d953212a454b489994b210ec52d48978e121eca44ac0e3111b069c0c5487f8c6214d22f8c2f1074a0e3427783950bba2c221d8c5f111f50b3e1e383b1059d21ee0d38877816a046243acc1f11ee31046218873845e309c438cc0b182521be61e8c3f045e302c3254751884a196c23487508f1720cc3c541ed83da07bc3e7486d85061df40ff873090cf20b441146c58c4623ca331c66d0f59002e1d2866310b61b14005485b8fa62bca1d2cab909ba2aea178c2f107860e9242cccab0f1e32a23a8cd5d06fd1b1616e806a86d71d4447c41c987720dac0e486c490af035c42ac323060104ce0398792826304cc098849490a707140f2862c90a3307c61340a3823e028a427c4d9109b19ac3d6484b91a221e230fc1cf0386187a013c027004921262678534908308ac38a867103ce1b2a41fc4a3077a1d4c41bc97308e120ae25284a7121113964ba84e4901b23cc05c80bd09b21c540d8857090170c9418048018c620f0420947fd91de20ec26d84108ff7129431784768ff323bc1e0883305e605d23fbc1d50fcd1fd636281c90d851fce1e183c1004a035447747ef80720cbc05a80e102211fb631b8631030e032447747e983aa13640eb417787e605dc2e547e783c2072a0ebc1d7105a1eb23f2c029004912b61ab8354895712b42558908846308c4114405386de0d52025c05300951f8e18189068f2f069c3cb45658aca) (ReplayFast.packedGroup 6 0x23c40b581690b5d293e2c68cee949b1b344f34649947a19220e9c6cd03a5292e2958456937f26fc2374a4395ea23bc58487d3148529265c7838690ff00b443f4a47964a2822522cc3d14190d0e1a187089487163c2774823903e264c4114a41905a219c4c9881e947f13bc5a64a3d89de190251dc56b1473174c2344a37982a309a51acc3d141a31823cec79d141912e644184b8946719d44e74a31910621e23c4cb8b06ed1d46499869711da33bc67f85910ea1162e312858a8b07160c2c945bf8d2e23b43c485be945f33dc3ee8cf8945b12b40cb4a218cea20b451044cb8996138c3e74a2b828227b2514c8930e95289e2b4865a91231dcc34f876e911722444458908843308640e54a2584460ff620a83fc866f0cdc1b2864d144708bc60548e591a6229c4724a2189b21eda50fc64b0c992876334863c94370ee429a44bf815223ec1e8840f097d28663a48608942f19cc3db4a15865223da2bcc8f3112615e2509c5930c920bb65b682ed16dd1c36386822a8cb7339c66e823119d6196a508c0b702c906a60d4807d0305283e1dd84a30b9d27c647783c1106605d232dcd010cb527be33f84e88bf717ec48449e98a56173a4f1c6750ab526fe0838472852b23cc2028294846f1014449823693331e3c3bb827a92931d643a5473f880a1cfa0a7c14f0455245e3c386750d8522de19488f68f8713342e987c290df1b8c4cc479d983e23dc60a8c2710dd171e3ce85c6897319d425c4897817202f426c88968fdb19cc4f143cb8a561fb41e585a192f6127a294c59f0b4214a2256c3670959068e0c781a3031506960c781a50315196e2bb865d0cb61f0e21284690f8508c66738ceb0461226632d84688f4b23f41ab836706a1162e202873b129203fa1d2c9f1137d0e7e4f48899122d0e664f7889913d20e62178c9ef113227a445b839f0f4a0bc41d2858b193117c64f488990be116fe4f885be8c9b27bc32644c1913227a4260468793de1a1a258c9ef09610a5e44c8296871f27bc44c89e9116e0e3a19bc89913d20cda1cec9ef13d2226445b839c8b2b22642ca4583913227a42c148bb913227a445d4395913227a41ca40c591320312277c9e909dd19964f48664801727a40058b3f16a910964f8842488d327c42344a0d93de314a505c9e9167928264f48b3a940f27bc62a4a0585a620924a4c787078611ba39fc7870e7d206640c88150c390d4e47e835312920d2a501c4370a5611e2496c27b125a0a0a500c2a300fa09e24ffc4e70fb61f324fec5e704f127ee46b84450c390d964f489ef1132307c1b2475193e219743a849f9905e147440e49f789a61b6a4fac9e911321654277885b07290ece1e383b28c87190c1bb49f3905a20724f8c8fb1a8a22d46a349ef989227bc62488fb0dce312a4f7c8f9047e312a2d4cb670b51268e1ff8417882e172a364c8fd11a617aa2e5c47312da11da0bec1b102f90bb60b588f4821b0bb408689a30d91105e1f984170b9527b605086d693d723e433789d293d32cc409f8b3291532d645b288a893cf23f41af823b06950a46039829104f5122647e823b0911273647e89cd069127964768cee93c71f643da49e18c92164a471c7d911c5277e5b6816916dd26ae0d4807d0ec113ce47d84f3135618aa4eec8f70652080c10e49db8ef627663c7828293af01f43cb438d91322a0c44e838c870b22641c2499b969a2d844cd49d5917230aa4e9c8f90f0e10142ad49d18d3a1a8c11149cf905a1ed24e6c95f069d272e2cb859904450e1644e83849343211c40f46b18d5e1ac423747cf8a5a131a3e6c7cd13421f3a144c0df01ce0f5a13ec29d051209f2221c4430e4527261bb8b771715271e1f5822a80b7016c11443e387c61712021c2570086097a059c0b300c50dde45b8376873322dc1cc4593916e164a1c3c8b7070d19e645b8678865b22dc1964337916e0cda1b2c8b706c90f8e4cb83e2938b10e43bd876e9387136429549c18eda020c13d49bf99ce163467786b30b7e141467f493991e6101449c407b834e060a01ac07b006a00924dec35906ba25d21bcc35d06f126ee3d781dd036208aa170c0b505c126e601e83cd02211fce01c87f2936f20f418687f5078223ba4dac8fd110e1b8c2f649b3985a21d24d8c8fd11aa1bc42e249af886e189430e49a9879a260a4d2c5ff11e5267e58d85851639266e5bc8b410c81244e08489130a7508c62828cfa812730cc61a80930461266644188dc92df14f44b7853a82db02ec05f836a82c705b40b148eb91d623e24cac56509b60bea475c8eb07a5263e384867f0fa12636072841c9317167c2d082228a1330cc2848c34931323f437c85c4930b14e41af85ea92d7069c07183ee92b7256c4b58716916f2e6431b8b9680d722dc0358945162101ae0358b28928b2c6c58e8b0912890cce19988f693071104391459d89b619d43d643418a720d042f5432b86560c8c3e7448f8b36167447a88fd06de08ec247497d91de188c45e49798d3e211c41688248f5f1ebc4ce87b292ef111c225822292eb0494090890692e323ec2f789a70c5525a6071818c927323cc44386310b3e24e2264caf50b4a23bc59287d2830f13240c3496785461eac25d495d83e225724b2c4370c39228647d86f507c91d3e47783bb1141109e3a7842692c70c6408846f98df223ea450c0fd1141)))) (q (q (ReplayFast.packedGroup 6 0x92447287a5088e1f8a1f7c07304fa0ac42d382a114490a2618587870c520f041ee883d056217841f7828908fe121437488a50cde23d440789d10d82106c47d885307b6117a223c2a106da1762013c8fb0b3a0ca415880e3060220f428e844b088e23cc3118aa504920914013809f10612a96228827d0b3a0ac42d382a1144a23d22a7c1ad0a9d2a8636f85fa8b3b23cc449882f0b392a7e33988e289af20bc26b4a9d815608a2516c9750231286e398827a8a77188c26d853a89af135c3ed855c89e7137436b4137826e13ca0cbc19711a623f20cbc8d7032d022604480948fcf1d1c3f3419791a6065a4f7c8fb07a227bc1154197832e0ac447989e9912628b20cbc203032e0ca44f4830b01c60c024f4c203032e2a2c28e88f3153e224c1abc66d12090a2621b862902ea27a20cbc2031066147454e8741154a23cc3118203153a1d0447d88331436147440a88f5032e09141448aa1004e092c1dc83d70a6a05045514197953a23d41a983570406169c150829d0406038c1818073027a069c0cb4aa58c5210dc3c383c1141e256c0ba822b102a1fd2551c4dd01392a86334863c832f065c0c645cd91e6135429d81990b992a7633a883311e6224c26d87ac9437080c54e87410a3a23ec370883314352a7e47984050c4615e448f89ca943723ec47986230cea286c44984db0b2e05243db81090e1110fe38487b30fda10fa54ec8f309b6224c41786750f592a6e48987b2953303141c28a830f0a29ba4f4c62913d128b641d859c92cb23f42cd88870789125e24e8981092d0fbe314896485d7038c18040df81be082401c83ee825304a411442e985d60ba448347e78e860f441df87e68503179c1404751982626cc61689a90cfa31e4343868f0ea112d647e86e3096906d63c386c280130dcc0da80089437188c26d8a1b0af5009e12483fd0af6093c1eb87310072009a512c07301c6069c09e8303145a25a22bdc3c91449037e07380de8a9f02dc2a7811088b315ec22c42c985922a5e42d8a468fcf121c29b478584061e12042c7e70c9901d603a808504410f6616383d886871f543eb8342952b224c5044a93866a0882548c8f506de02d40b04a8f86de0b82375c8f506de1baa546c075010a142a545c31306f90b262d28a47059224824fec2a313f9037e06f82088d870f0441989d10d850f6639883d895131b8c47d4a05905a2812098c46502612a1e16985d491cf0ef42518470888311044734a85824e0faa540c3bd08e1274e4d389d291d7310434347a780e61e9a33cc1e30f91024e04982510a110a460f8829087270e4c475455f93a2157a272c1ff0cf10e4e33784e486ff0e4c1bf4a7f8c4a27ea2fdc8d7089e17ea53ec13f0b360d2253dca390e1128664498a1886ef2d641bb4a19880628621e5c0b907950e8664583a094f3249c20e4a778a56172a310c62108e51a46034869094eb24a46154a59991a0e820a1ca590a1101260a18048833b06741bc47698e921da2539c24d0a1920d62338909106a1ec2526c5e70d2116ae20085aa947310043a487189457051c1154a0b983e23dc60a85a3184e302c1178a449413088c26987ac873714e4441834a87170e2c1cd48e78f0e0edc47342db85b60b5c1a4496192c20d2a11bc8f30b2e189411b4a07818a163a446cc4113511956636864e8beb08ec145892c8ad701542fa44cd81922232173ccdd19d634042c884cd07260dfc51c856b19f633f41738cd70ca9214660585a28e1b214452245a38b461c343f3cc1f0c9519e612287e68997165c26543978cf20e5a196c32d072d19ee33c867a884b0cb433d4393884a0e4a1c5c42507151a1e5038686936f281c63349a9940e31921b1c363141501ae0358a0a870f2e441c34921964e2822455ca4d11f9212642488fc897312e447c416d818205b2292c5251351229618589b68a23023c28847f7817a248239fc01111491a8609f88aa85530aa4066830d1015067e31b819e8c6b0ae451544438e7e23e2086c6a10885041e083810c855b0ab43fb40a589ba02921adc03d06b5164e31a859294e308ec147877c94db1f340a9855c89c7138c11587090676054c3e644e38fb6138c3e64a6b83b6072a2b3c7cd0fa222d42b343a59a660e9245dc8bb0b251d460658c8f0ea129a612383d70d9a28aa321cb770c85299e5ac899a874b31ec647893307220e942b48c8b14cb31b463a486f91a621ba1e5c0bb0795130611d834686ef13041bb4a638d9a0d2a448c28f047a1df22fdc799112110c620784308b4313b415745318a561684298455196da2dbc2a885fa94c3339c66b85050b7d20c64e88a1d044517ce3c388310be518ce36683528b571d2431944ef89de16aa28ac1f10a2912fe05e84be8c6b2d0445d45f38c6a17ca4aec23b12b913ee468869f0f3213ea3e1c5910ad61f0a234c59108d1297e09e89aa94bb13b448d4a0d840e1a9c14144c989922822386cc3f141914a6416852d13a2208a0bbc8f3075614a40bb870c94b72c243e983649163230441886351161227e44f87e48ba714ac2b0847488d313342b584250ba60e4c234837e93db031c4f649499126252252cc2530125295e41585ca8c9319242c94a55905a26823b2c765124d294e3b0863710b129465378af511de2a0c44e839e9457031c51547138e2615720b5c8fd027a27320b4cb6d16de) (ReplayFast.packedGroup 6 0x59e5a08a6f0df20e0c64b86c1077a0fac35586b5104a11c443489c104f234c414682a118da059c1c782f1191a289a1f3c68305e60f0431883e70a7e02dc09381188d0723bc1798833154d0ed60d380e30652080c3a082b3068a249c4978039030e03d408a4303905a1ce444284d303ba225c42a42f792e60c0a113c28d050e25d2110c67704ad056647a81a7142a0ed437a86f702b221fc541872d0de21b8c4d686f90442341c37881fb0dc623e437c81328443088444288f28443031432f806b05922d44454800b0cce2d6444e8b0914de27d44cd8387072e158468380cd0626088c1258cd703f623e447a8c9718b208846838313044623e447988d30496341c0fd859b0bd6090c03f850d117908865c1824300fe22f43c488f316821fe417b850d1252190467387c71a62141447b822f08d21a0c63684b1183e30ac62089a918f2284c11480051a0e07ec113882d0d460edc44b852b04421a8431b85cb08e216d435f42218bd6205c391803d0bc608840ed892685cb320c48882e49427244434480cb0d2e323c49988ed19de33fc32e838b113215dc67d8ceb19b615a46458c7518c2284c3ce4a2d85420a0a49bc6a307661c221dac6f50dee05641da47278f92109e393872b09390ed647782f304460ed40e288f282b31bd437186f90de226b437b872d1a0e07ec47c828b04860a0c0ac88f30b5a0b4c46988f9049e249c0e8846500fe020468381fb0516221426986250bd6143449d8335084e341c0fd8a8b11ed109e4778a2d126e103c3ad840682b31b8c47c86f11a0e1be4121824f124e074403f808103f61bdc4d686f5084e204440b82f302b2055c47783130ff223cc3e48885066a2a72213c6e311f21bc468386f903f60a2c141846511ea04cc37a89ad1496024439688f31316221426982af154604f42f588c111921ffc0ee87b302e22aac31789730faa1efc556840f084e18aa556c22b0d7e1d4a555c7b303ba1b0435f88e6954723cc269888511f2341c0d380e303f604cc0c586370ae2052441686bf15452a7649d85ea945b23bc4178a25145a244a525c8f91a0e10ec1214a15942a093c43f86f11a0e07ec37188f9051626b437c82430506020c493846511ee2a7426f898f108e1cac4ff8a4a942b1bd437b80eb0445263e05f80bb108e263a4f8c13d0bd52156295822b081e127215ec2bd10a91cb637186f10df223e4683830b03f6090c040807f01c6176c396830093bb10d44c184810b9522f66838a1505d521fe3788d0703f61b8c47c828b0df224b2405c8ef0c520f0429a47f981c60af440547f58bb61fd20e3c4a30a5612840e387148feb1d0447b4669844627442b083b70fea14ac238442f93e203d4334402d9a0e03ac47782f308761c8c01e807d066a23dc101842f13ba09ac19480e3059e01cc3fc867f007a14ac115849b0b9609440d682e31372045402b802d10fe01d412e41c591de18c445e41c3838607143634aa991de2a9e2678500954b080c5004aa389a6221441f89ba954325b4363412b824204ac17d49838d460b4c4c14a9d83a20802544c983007a20e447b45fb8dbe17ea140c2a3050100ce08b811900662a7253ec67704b9008608c8021022128e649e811288e718942388473077a0ffc38444c9816e0442164c2c90991097e021887f04bd28b626d888503b924de12e82e3126e23ca515c59b110a17b249dc93b0411236e17188da944b136c44287b293e308244578039023926c663d868f01961a5c35d837f1132164467f8cef11da24cc5328c90931314e44428352848b091447d49658b9e11dc23882e30f1e095a2a6c82d0a99177652385dd0991137e42384de91c319ac31e48dd80e629c245dc77b107d16ee2dd8c58914b143c3c44857991a15a2429c59b11c120c645388fa89ff19dc0ea883b0f5900b601684fe901f136c36d47c7823e02ac08c47a5910a1bc446e470f822e23d2234c0cd06520d32118cce719ba33ac1188d0108d11b060a4817d0455065e0cb88fc8d2318dc0c9846e8cd322bc49745d9819228b2164c65f16122c441644031806200fc12c4041808a010412c45c9840e1a7c25d4279887609e22cec4650f3209fa2c2c20713e5143e1c2865f1622291c5334507878220ec29f44fb851e1a4222fc7871471112e05d83bd140504b65ac88ba82532c6c58e812d0251106e3bd86f109f50fbe47e88a713610f3609f807b11e90d360918033022d0d1649387a900f50c2611d8988860723cc44285c8848f0c4c42b424588ca0a8c3a240278406009a0cbc36f0699009e01388fd11e6065c5448964836b1e1c1e0846c832316141f541558c8a143a013c1910c52009c2ce82b1065214743a080e3060220f418583c10f0e27c41f883dd02aa06d44e886690cde1d7c4598a2a832306440718027027e167415883290a3a091c12288fb0e820c0441e88f30c46165c2cc88f50512092c1dc8209154614d20c8c191004e23cc47a859d056209f42cc85970c46038c09f83290a3a23ec3a083030602169c256883d06120a7448389d10512112c1dc871f0a6e00f41e6812b022d0a261e4883084fb23d41b68a7c84930d143e38114804f009c55088fa83232a8447d40278b3a0ac40cb83290a3a1d040718301051223ec194859d0562038c180851d032e009c47986230e1e1ba403988f5035a09f4283819107de)) (q (ReplayFast.packedGroup 6 0x8a236dc8ef09b620bc33c82f315351b2e48188e0841b22141e24065841a0192362c83b101d1aa616383d68d43033c199899106991a0e11d89888cf3136c41781dc832f23f41af82ab032d196e29c888300a608ec47c4655915e1072326c027053623ba325c1f111ed18be16c81108c43229c1f589970b8915a62b486551919146e28d871e8c3f23f44b0834e8beb1b8c51845f18a72212a2f5c8ef0e4214d22eec4370e75173601388ee823b06cc01d811c8b670fe42e545ad864a21da2d5caa10d95150e47e84190a850e7e2f8839f11dd162645a88fa86c710dc200878709420f043148478830b18dc312818485bb0d8c58d806b05ba2bd457989431639161e47781270b11143e3f388ee872723e43c38392872b0e542874585872a2292225c0b9089516062e688ee8a9f1d7c47744f59126288203ac59b00e9139604f8682898f023c4c144bd8d8a236a245c2030b090a6e0f98a8a833b0a6c0ce446b8b5623e2173ca1911f108c6173823088bb1b8450e445b8dc623920a0c2c30282180a1a4c8fd09160d221e2c8fd0bd626b41e2444d897a23f221fc2050e0510b644088b0884f0b0427243fd8dca0ff2172c2e519010b262ee82c8884704f40d143eb92aa23f200ec1fb0be9006604b809f11fa229c27a40178032005c094401b803a006c09443e7819221ea1dac1ad02c10e762528620871f210c39443719066144c40f43038e6e1d2a178c13f0a7221841a542cf910a1cd215ec8f3139626241f94279827e0dc4432834884ab187c115421d84a617a2033c21d0222019c027892683b71c243d8405b8232008402d4171905e10fa0acc53903ae134c47941338e9a1e5412a402d805a1bd437b82cb11e603ac2d0841880eb234c376402d80ea23cc4d688f70de200b437c86e311f223d437b86f505a604cc0ac8419049e166c4698d07040620b4442891b09a617ac0b380b7007a033419487b30f5a07740b8867703b6080c14785a71436086c16281ca83b710dc312852b034e172c08c83ff024e08ac1de88e70d6a0faa0b3c2b10e81056601e8982826701d4479859b1a0e00b406686f70dea0b4c46988f706521bc410186e311f21be44d7854f0266056468382d311a6166c31289af086e080c12586a3076e260c4ee83b309020ffc238842d00fe055c442874a82b30abc20c41578bb61d02092c52b12c9020e477883307821132016c15911de20cc37b86f500ea0b4c4698d0711ee0ca4378820311ea1b8c47c89ad0df2038c0d38133086e18a41e0844d0a6e020c01688ef10662aa4479402d84462744334898315120b3c3c1878d13b600f405b80b508ca04542c38581104a21143bf802d0e56103c09287ca805b00b43e581f5080d049627b822a81070f04314843710661bdc37a82d311a626b437c846b085a119422e842311ce0534334852b0b5a116c30e847f0c5501d637b80830dea01d447782f304460edc0e288f280eb1bd437b80830446092c68386f90de21b8c47c88f7040604cc552856102b2274462c8c0b17062a6432f806b05922d444548a491172002c333867b16b222745378b09150627d44cd8789182630b433e84b1136626a447a81a701c60ca464b89ad0fa623cc0b38cd7105a22140ab84d909b62bd42c985a318c231ec34780cb00ea204440b80d9024a22140e384a109461cd2092c5eb024a069c0718203131a04f403f82790315049608c887b016e049203ac89d17061f4c5848593034e341c19480e30f8e024c0b38cd7168223cc12582030e460ecc60f803d137228bc2f4864b12d604542f180b7191e19346738919068a24cc328874b0d2e23c400a88ed191609441ce8cef0ad21b4c32981db00ea196c49d8d3082af341c37c86f10dc623e447b82030266038c47a88f302ce2214458882d0dea1bdc0418223076e092c2b089d1034e0ca44d682bd1a0e201407186f111ea23cc47b81670db61bd437b80830446036440b881104961be437188f9040604cc2b081a7065205644d6888502ae02dc08c81270f6607740b882f10c6e1a844f8818a85e314ac11183b70ac219a423b86b507fe271a0abc0e30de223cc44286f90406069c55289ad05e21a84354807f02ae1fd409242f181c6069c19482030bd6263409e807f0316143431b874106fa20340ee80f70a5621ec39342bd8db61ecc0ee8723126e19dc01e80bd04a212841ff81150bc61b4c2e587fb0ba60d1431b87830fae1f5400a8a6b0d42242428688c90bd509e628680f706f9071e2da85b30b95059e10183b5056a1d020abc0e30652080c43d80f70579049644289ad0f92225c0e384268107341c37c88f70406038c47a86f7135a1bd412788f30b3e1a0c1da882d110a134c36d86770106204440b81570bd629e439f82c50cf1020e3788c971a0e23d447b824f0dea1bdc0ac86f90dc623e41018133135a2a944798683076a335c62c8c0b17062a6432f806b05922d444548a4911722d6444e8a6f16122a0c4fa899b0f12304c4d989a90016199c33d8c2d0cfa12c43e9832901c6069c2cf882d09a60f9c57a85931416318463d868f0196307c32586db0cee22143d988b103ba1f1c26380b702e220e408c80930a5600f401c8125024e19341a286510402324467389330f7214143eb87d511da1a5c67781670c6e18bc399818b010604f42f588c9102a119c3bf87950605) (q (ReplayFast.packedGroup 6 0x8c40e85d513a2132c48d84d30f720cec3d8822b0d5e239a011c07d030205e4228860f05a614a40008333124e008c027897b022200f424c40618942128c514882d00ce128c2508061111e1d2a030c4a309421c2403784a309421c2447c867f0e9614e4442888911fa20ac11d884300c20d3a037c52b09b21ecc3d888891056210c41187cd02be1aac1314067915a191c42285c680c316243e8405980fe0204018817f11a6231446688fd0daa20b402c880700c2128425184b301fe23e411d80670cfe1f442c489590e95019e25987cd0a5613640af87b30f62222441586ab04c501864168059100e01fc04088d311fa1b5446688c50c22186403e80730c4a00c4228806107fa17942e7878101a601bc0de86fb0e02088c48d8a6d0f7a1efc2744061905a0164403807f0102234c47e86d50c22186403e8073003e1894018845111f208ec030878f0e6e216423883f9077a138c2af40618506019c23280610936249c20a824f13a1019e47c823b00fe020436a807d00e6007c312817f02f2114414184650e8a126c24c82d5082a23d406d806702c2059419f825712ca0b8c0778709054a159c33f85fe81ff224c3f689c30ab901be44987ed080a1ed43b184670a6203bc38485f90861019e05b804f12361d9202cc619003e208c4d08333108623dc46988fd119a2314308807d00e61894018818102f2114411485cb05c60fe420288f9004608ec4bd8383093200f40338111022a09ac150804f124e00040308059137a095a011c07d030205e4228849b093e119401e8066803f00c40c0817908a2081c037801f05fa008c41e8823066609dc64b807f00e601f44938a6f049e013c07f8611118a23344238843026903fe1c2865f00d6002c541889d052e0b245a8866705fa081c41183331a0e335c4fc86ed103a23bc5218111023200842978b4d023e16a41728a67070e0e5c07f83c90832316447e8d330daa23dc60f81f10426302c61988b90d0a30ac2588c4113521a2c0658a611266323c6368c7881ff081c47082d3082a0dea023c91b08561322011c06f040e00c40c0817908a205cc17e8277192e01cc03e8927009e008c30c8611118a23345208a550666210c09a4023809e011c12782fd00460b0c1064023840e27e408188ef0dda047c07f80230b1631640fa82070a5e20b440e41f594de0e1432f806b00162a0c44e829705922d44333820713f229445a685a914ce0e1c1cb82e51a0e189466b882d14820e3c1e1820f11ee307c40e8333108a302c3078111117200f41098c2b186619f462084b113521a2c0658269082a0fe424a849f08261fec3ca84a109461e340fa42698446238437a8d3314c224cc6478c6d18f104d6088803d026a25ec24f8229894208a209ac499026a08a6251882b11121d2a106c20d11f907d648488890e6907a61998962806300c40f488fd056e0ae449341e980fe23ec01880810d9a234c0f4859b11e507a61e2888511e5054e42389fe820b277c2d788f0820321f444d85ec8083149c423881a806300c447b807f0f5606040bf804081471e1c1fb40a187fe172a02cc8ef0e42014641d84db0a01011641987028063177447c817f13ce00c447b404180820112018c03111e500fe1858329060100c601f86250b3600c446985dd11f206042288173010201cc2e582e307f20ffc028818102fe01140204051847a20c449380510002075453581e3130a1e3c169825912ca178447383c3076e23bc08282230e821b4c265881d04d208ac3568338808b0fc426e8458807f18942cd803111a617740bf8451106623bc03985cb05c601643128451006205fc2ee88f900e6172c1fc82e3010206040b9883d1066028c477859b11a605e41e183b701fe040426e80a1024608f44188927130a00040ea8a6b04b2088c1148045007e28443e7405988e21e3c0208051810223e411e8831124e26142b9404380b2014408d4031905a00c2020c9ed11e900c60f4808102a6129c25288d30bba23e40c0817f02f223ec2f78927047a07541568a6b03c6229c018807511e500c63a085c110420ccc422875f11e6166c31289af08f6261423f8485008200c4021862b02ca1e3c05b82750f9607d4415475f8da600cc47a45ef93da23d20f4c15302fe14bc29688f311f6114c1118001124e27b447a415391de23d4314851d11a6177447c818102fe11441f8808309ba14ac0a9859b11e5054e30e847f0902121436b89270002075411c82ad03c6131c47d8407114e07a42f787cb02a61062224c3f908911d4618588b706011cb61e08534886312843a484308bbb23cc11b88f50e5a177447d8635124e00041fe80730882088a39fc0ef0b9d177603985dc88b31b5c47a43e987d211622eec8ef0bba23ca396c8fd11e6116c47d472b899627ba394cb0914de22744fa415b82b605bc2b846b38d3e27ca118c6b30461000e17680028e4f307c615867d18b212c447b8c0b18261d4443a8c271902320c48889a90eb626c4391cc610286291228dc589114e27320dac73b0c6210144bf81b4888f23bc1e087fc800723c447a800313be08a2193c08f09fa146a0d5c1ab064e111a38fc6e3117e23e203cc07911ed1c0e34f870286a323f42c48351027a23d208dc119123a046a381c51d11ae2072370c51d01ca01ea2f4c13f0b360eb2056c5e900060b9202dc05b015a) (ReplayFast.packedGroup 6 0x8fe1478a1a846f19f460f8c2a844b0e142c74219816a09da109c6710fb203fa0edc6df121507065888a46830323f411d834e82ff04f42664179914e1b8c43c41738782254a0b2c8fd027a09a20acc01f11f50556040807f0da9047e04788f30c4a272c1fc84d907e504661018164821b101423c40f38a560282078c2d70c5d02ee05b82d90f95022e34f8866810f20bc210406f8d3e2812030c499093a0b541da405b8e1208ac33889ce808f02ac08f811a806f02bc36b80f1023100c61d9874a803f23dc0bf801f006223d401b88fd075a05e40c0804702fe007c01888f5006e09a4109845100fa0dea023c32f11ea00840ef8a8f011609cc1378224806f23d4018801f02fe234c01b86130a5a14bc20c88a7008d00de01b807511e500de47b88d3091600c4039807d11ea02d4109801f030205fc0bc845104ee00f402d803711ee0cbc469800503be2a3429585310a16229c30686050116021c2fa80470b960b8437c82e30682096201bc0370b3623ca02dc179030223d401880b511ee09dc01e88d300fa084c0bf805b0c1a00dc002852b092e0b54548820d11e5016e479859b135d00de1978021041a23ca010c8f5016a00843758a91006e016a023c5c50cb621e2018c8f300c20d44018823b047e02a2018c8f5003e26240238073042600c4228806f045614ac05040a98c4223f2037c0bf0e950186023807306a200c447a801f08a2185430588d311fa08ec479898911e61d2c19889a2808f01f4039835111ea084c00f818102fe05e422880bb094608dc47e834904760d9c1b688f3069618941ae80610c2a235c30c8611079614c447b803d0e9e03bc1e3847708e20fe43c7806f047600040ff82230506011c0ac821880df249c057806f023620e44ba81650705018603e835102fe007c11b88f311fa08ec47a834906ce0db41a5835d07361bb431284a3017601cc109818102f2114447b80610c1e14c401e80ef08ee0fe41698001124e02bc03788390a51018647b817f003e23cc31288f5030202a449386d709ba070447b80a9124e093c1a8817f003e08dc479862511fa08ec1a588f506920d9c1b6835d0736060436b84dd06c20fe4228803100c201f43768179015e046c0398a6f070a197c035800b113a2a0c14b82c916a2199c4548b5902aa266c1c38397161231b469981730a0a339c66b87d312ea03cc57a804f1252043447b829d0476325c1c1895d0406341c39341c191de20bc08440a980c201f41a8817f003e08dc47988fd047623d41a4836706da0d2c1ae839b0dda00c44c4862508a201cc0b980a9030205e400081ff03b601f42518451082a11241fc849d03820e4a0edc6db098e07fc000835d11e6189411d82231236134c0ac81db016e0af4535891d02360b8c36985d9044e098412e41db808e0ccc19485d4838311944ec406186a205fc00f823711e623f411d88f506920d9c1b6834b06ba0e6c4d786ed0c4a16242518073030205e4228803d01de123424883c708ee0fe403089270002088c48d804703b60ccc2ea4061849e02bc111883900c207041f2439b8c4a01f425180bb00e623d4109818102f2114430686130b32165c1e5853111ee00f43a780ef078e11c4111878f0002249c057811b107201844ba829d141908de11b859b11e508de469839b046e01cc228883f11e50e6e10688f2846f23dc054803106a21144469823710be1bdc37a88f30c4a1b6c03a82d30de21e3c4538309030205e4245838312460e6c4de811b016e246c1f78418873700c437b86f506a2217c31284a300e611441d7807308a203bc1e389650832093c269839a875f189441683bd098e0ebc50443ef8d460eca1d7c67712c90e6e0eb8926846f229c42988f282e702ec0b9886f09460d242c488f3046e18942f283fd0b9e1c1437e83af09c213a21a8c8f90f0e0d4447c840511e50d461a883938176084c228807300fa26fc30284a3125614c21a8c8f904260f44018801f02fe0e4c47c80bf07de14e41cd88830dce0d444f743ef91f21f645194393845623e420086750f0e11ac2ad86e70735028631280a083cf079c2d5437b8c8a0f2c47a88f907b61a541e88392867318a419c433f8e5a23ba19cc51d13f50cc605f80bb0e950c2e3ed87ca8427084c47a4277865e044213ac52f120509ae47783c10a6509a647e836f0691084e05e80b9003e00c43ed882d042600c441680bd01720b3c479421391fa23cc514871511f208ec4c4412f905a04bc1fc89d0839b0734535420f824e15f447741f58796155c2a987090f990436086822309fa1b2a0edc03d016e154c41c41bd8aae154c3e6401f803e23ca0aaca830e5205545284173894602e430686070e7e14c20b2c207148105861b6813586620b7a097c5cb0d62128c25081da825704ac4ba8907025e0bea081c9d10a9901be01e83330aae0442030c81b00820ccc088401f80c2007c309861500de140c4e540ff8f6a261c3d8406f80de007c03086130c2a036c416881c80df025c2634061803e166c47e82c7058a249a02cc69f105a2072027cb4106ed007e00f879908920fbc46b804f0a5a14bc48689031389013e46b869f00fe0204286882d1039007e040807f003e143447e8885114e1b2200fc82d003d008e41e8734803f11440bf8031003e01cc02c86ed00fe020410686d500c218942e583f907fe))))) (q (q (q (ReplayFast.packedGroup 6 0x162270c69b0dde23820d0c0d9034112663bd844511f6002c46b83970d3e29fc06c849889a300f42a28127022d124e05c80bd0e69124609e818c891b2d642fc448187c6216c51f447585621d421c2c66d07090dce1b9822a88e723f44698542800f001c233434f937a25d41b3834e88e307c40ac84c087ab056c0a4822a831b069c00f818c8767166c46a87a4870f28fc1c343978b2e14b453f41678406059a082cb610209002e306800a870b14ec3db437d84060df21bac23b06be1b3a0ecc67703b216aa1adca4509c10c7633a8a94861314e439a400b8c22002a16ec203036d088607f85390441030e3988a70814320b410986250c2e11c405085b308e6030c11580ff09960eca131c273028d002e307800a846b1dec34f8498809f23f41af8632801710dc31288fb003e098c47e88f70016080c20683290aaa06b401e80e3107210a41f884810dd223d44b486610bc603d407b85cb0142185c49882eb0b5e0b8c1eb850d0e9608d40ae858e8017189447d801f04c623f447b8c6d0aaa2c24005863d08ea2c442b782dd0cce06b401e84931302227424086e911ea2d6428583f10fa6032433086270bbe2d0453785ff0b9616541c38405072e0c7462c84b1009e081c416881c809f18942e5840518b229bc47e889d1a0e307c47b8b09081a0e142f08af5009e29d427185d518f20ccc347834d05ca05a42c1879d18c20e9402c8c9684c710b446988f711f6155431288a708b623e4323863b13021204248848d08a6106c4508309003e1df4139828f0c2e1cdc2f0839b01860d6c11183d509960dd4115858704c619fc203874d09a118660fb8706870f2d645b08619070d044e05781128c1729d42714105939204142d245cf9826173a077c0fd01de14da2fcca3f0bf103ee07d860a8c8303f407785328c7b124c541462f87fa0a22315c4cb0455189e05a832f02210fc647784db07e11886101815684c71b4441488430fbe098a2e7c4c70b9d18665a08a3c867f23bc26d833e821b03ec077810c8a0f136c283461781f62a02305c0ef08ed181e05c80bd018210c2302c159170517fe5418a6f0bfe10dc44e87d30ade28fc5a583e30b2a2d0c57a8725161117fe537889d052d138e446887309c517e65b085a48423076410845f58a5a20722d9c6250b650456143828d044e241c1908114821b1894086445186be0d4a0d0c22312061a04388416391ea0d9c0b1419f88a209ea04ec00f0dba0272053c19f014e0682118c58d19de08c22f7c027087e23ba2eeca1f0eb6050a1dac53907690b8619282e089731e1c25c43af86260eba2e6c5cd0991173e27185cd983e309a2e3c8f311f2101444383bd076e05da175c20306520baa2e2c12d143d16be1588300867f23bc41d833e870b103454041af870a291c49089450449060e03e81af030516965a0847b16b228f22c7c539110a0d3a29dc7db0e120f44201853a8b0316040a4822b0e12285a2c5c67111c5015e01d81af00ad15ce54185728afb10641f54573913a16522b7ca4710b603121cfca3d10b60e7a2b3c333065220822a6c83b0f4514ee47c88930c2d0d86171869083cb06bc1b041cf839e079436345218a7623ba285c46b1151111e3188446818b03145238921128a281a280c4e511f113c61f18a3f0fa62bca272c6751126274c22142d98cca0b62196c40108d6199c454832c80631a8c01841f58aaa07d214bc475052d138e62189a889c3310c4db44c998861a1a11bc929046d131e4948c2c896722e411b438796f20e1a23dcb790f110b7616e8b5080170b74005406b80d62d3a235c06b16a11006035800a873f0e7c32043e3873e2d321c2c3850b490e561c2865e818b03142d24377907611ea037c8d700dd013e1ca804e81a3165c20040b381a202ca193c39506ed044e4238112823f11ac47c409b8136047a0f4c84703d1031e4478626813f1bc438f409181220c9a031c0c700c5025e04b809e85330f8c47e425d85320972033c8cd00cd117634e845c893f025c263449d813213921bdc0b906f5126e206816c89331e64481876e88f7136c384867511261eda23cc69b0dde238220ac78711de020c1e0841485b3199c16c432d94920cb216cc2d9065911d6062865e820b0bb400b899f020902c637188fa80c702c403143198f0e0edc348414791de051c041817304550a9e4b788ee82270c641998113127a07a20dbc7410b9904d60db82a702690dce265822284ff0a3413f42df86e60b7a235c89313c5027e04f84190c791166449866286830d0447e4431910a0b3c115899d0fed10861de810708d9051e1e08146868f0f2422f40138026003411e8346882b18942028a02880314844d743f78cee07544fb43f393ee27421f7c83f059d0f963ea8262878f229c51543b5910a187a1d9c66b04450ebe0fd8300807f07cc071803e875b00ec21440b38f5202cc104439b906e11d21c9c8ef012e023c41d83b90bd5062631b862303110d262c488a706910dee06089a486c300ec41c435191e618c42b742fb91de20bc17d4111947204421a0c2bb04d10c7660f88f7046e1a1451188b884eb235c3cc869f00b22714296827485b322a452442d78192011a164c82d0cd613c215ec69d11c109de457807a84e71e3c3be426f8a4e211c41242618f0e19d438b88e70ec608aa10ec21d05c909760ca831d06f1) (ReplayFast.packedGroup 6 0x30c47b406591f20a3c477862309b60e4c41d88fb00ca23e4477862309b60e4c41d88f50d061eb433589cb00dd019647e80ef039222141d98897049e145c1f686f9037a1ebc08482710f7e13e420788f701fa101a024c8fb03420b6c03288f5036601a407882c5058e1aa4286805500920bf447b82a30076022452640f1858619d4449806911f60b9c07888f7036e20b43d6845d09a60ff42fd897705120b4c160803085cf080c47b42db858623bc01388f6858723ec47c81a101e308ec07888f685831d2420182e7023e1b9c13942a58bde080c32682c507b10a4647783bf0ee1088611087b2821f043c299427f9612296c2c98b6d16de07d450f86010a1104d61b6813484fb23f411d8450847f0b8c11f427182122402133c1090b01044e4638112833b0c440ce41158d7220fa082c395162204542ca84810209098e44987ed0e121c4a12fc6730ab5096e2cc89d084a7235c02c4161886e02f40b04245869a0ccc2ea423f8b9612a404a41f596de0dec5b641bd91f20a3c25e825b037907261e388fc837b12f453e86c4834323f42cd823e829f23bc26d8893021204fc2c04115952e06ba089c779018d04464998d330b7d0436421882707c903f6232886c80db22ac0368a7081f70d9c1aa40f3912619d43b187730dbe1d5c3b4884080df23bc31184db029201ba078c20309f503663d781dd0d8101be477851d105e136c33c8a9a80830fe42af4007886e001c00c88fb08b6010409f85970b3223d43c3845d05120434169824b00de19d444984e5139e0d043dd855e80df1e1c1b784050556279c4e68a6907b60f3c04183d2808323ec47a800700de1392003c8fb11ea10dc47c823b00320dbc037859b08c204fc30f85390bd20b0c160848f0b32165c005804113a2290447b88450186001a020c23b003201bc2cd813f091e0b6c2cc8597016a00f446b86a713f2010447781a7022101be21b80190476189409e801f00de069c00c80b506de002c01e8397067229fc47780d90a960394088890301e20b6c1a485f106a901be06d83b5105a01bc3be88f681b70aac1ba404591fa229c4da4019886e23d447b804501b623ec00c802711de116c38588fc808b006447b88fb08b623f4022870b01b7189400c88fb08b623f409e8787021a11042f2862f0e2e120c23e84cb145208ac1e8867f0c5a25c4373851a808b006447d8787021a23bc39d804511de20cc24e80830032116c47e8787080a23741b1862f082a0dac06d81c90dce0a42077c8fd08320f1a050c4ef0b4902663bd8272811f0b8c52b404f82261eaa00cc01911f6023c47a88f911f6013c00c408f91fa221445386f70899013e47b804f011e1f6c2cc88f7009e06f421e84490229023e21e83f90b3218941f8882d0e16084c2d980fb0141013e04c808f0b3211cc11d8625003e0fe4126844908a62374139804f082608143f940a1829e0a92037c78f051e185c077401991f6068447b80f304060ca447c843704c623d409f823b003201bc47d800b007a0fc441680cd0426019c07e82c5058e030c00380a10a7216dc44788890b1e129c252852b09420d0c114858906da0d9c41a825302a61c3c4218677044e1f4412f8a92834323f42cd8885114e1b2207ec06707e2033411d820307060ca421b88f50b3604fc005803d05e20d2c13e8007137a1e142d38117048a07d2079c82d04c6165c4e881a0814318942e585b9000f20b410984930a56189407980a1038e172c39a878d0f061ebc2d880fd000d098e47c823b003223dc03788fb04c6099c21b8203058a0b1c4fe80c3105a0454109815301e607d2133c267086e045611d8625007a007c46e877d04e6185c47a83f10c4a0324416823b027a069c24880ef031e163c1b683670229099e2a585570856157a131c23b086e20b4312801f11ba09cc30b80ef131223d2077c213082e0ffc39a401991f6098c00c82b1105a03bc2cb89d1034103be00c88f7056203bc47a426391fa166c44288a70d91068630a86131039006647c81a111f223dc03788fb003203bc47a423f91a608320d0c13f0b36279a00cc00b0c4a00620b0c0bf01e5006621b8819003e058447e88d300320b4c30e4161840610dc0b3847111ba103430b814681df23ec005826311f223ec03780ef0016189401e823b034214b4265826712ae07fc10286dd086e26bc28d88d311ba007c06481a702d61df4139849102c20d9c39b8617031e08fa133c52d047600f421b813d0c3a237400f80c9034e146c46984bb04f609cc248816b0542091430b818f06ce08fa0d0c8f911f601bc077835f0476002c01e89d104ce255c0ff82050dba10dc28d88dd003e03240d3877d04fe1244143818f02c20682133c9d111f20d7c11d88fb00de03bc005803d086e0e0c09e88dd003e03240d3851b097609ec24882a1051a063c0d0426391fa234c00c82d3135d08fe11581150cfe137a0d0c1a111f6019c31280c911f210b446980750c3a0e3c48782d304e213ac04b8a5704ce19dc47441a182d60d9c08a855301d6155c262822281df1894477849d106614744e880ef103a234c47a88fd06be08ec1a982b7057223dc11f81f1086e23740d0423f847610dc11f84710343007c131406f91f623e424c813f0b36165c47a88fd034212243bd844511ae0fc406384e100de2114421870b045202820d0c8d70342)) (q (ReplayFast.packedGroup 6 0xe942c1800680c310dc52085290b920fe4098873c8017207428185c1040e272c5ac8159034e0b5c0648491140212ec04c89af067e2d840688195031e31b41608465054220fc063800b070e0b940b484b30c8612c460985cf0d12309c3cd8933072205ac21b836f016a065c114806082d70e941298c6119ae29141b2816a83d302bc0f44035836614b431285cb05c60fe41698529000207a405785e70ad600d20c0c36f065e08ec0d3815907ce060404f877d050e26f2140c09908dd00d63d585cb07f2088c0008209050200d43c783c307350d961b3823286c714bc351881c85f319442b4414f94ca053a118cc6d023d06b62828ce713ca33fc3458915019606b417c407191f202c403841b798c231d40a783a10722193c0db823086ab29244ea811309660a9a089cc0b0b9e044c088435384060e0c1a7c30706f90be63e18cdb05f10d360ac809886870b1416382fd124e103217ccce70a0a0be219fca6f15060b041cf433b840612ea0bfc8d102fd0ce606481f1007202043f2431b80021582132c8ef0c5210dc47381468253302c60f88f71902320c48882650eb604a2051c69d01450c5e158803e845b01ac07e402b845a00aa188cc0b18260b42178c20305cf01f415184ba85bf103c22b42db894a13da168c2d110a10b560dc865085a3227409642c393a20dc20dcca6f037100ae015802683732a0c0dc42c194de15ca118c399046104a609481430b890a9e47585cd045e21c2129cce704a50a964468110833f1e6c49983910c9e194c63a8915033d06e644e8364833f33740cf850503710a7648a81bc852f2454527850503dd06f666d819f052e06f42828cfe837306b40dc42978a0a0672148c4a10b950a3e03f808111550a260fd84c082ff325c107404598da047c63a814f041d001600288f5034e1e9c022409f85420b7a039c9050cda1b6a022c04502fe23f4442800500e60f3447b88fb114e027c2f6400392661e6c6408c83122209943aa812900050a1637b86f513a21e2a122c13900f5062647e86f111a202a2022c04501ca038c0bf88fd11a223bc419869f10390116022869d02fe23f4351898b11f6062444386e3114e17b20c4c20700e6038406e879311f1011647b88fb02fe23f414286e3110e23bc41980e501c6207c03980e11282037444883eb08ba211442180451182262c09f82450772062430485b50a690a1603980e101ba23e411e828f0efa23da13eca4f072207ba122c8ef0e861d1c1ef82448007000c324423593ca341c11a41c1838206ba139cd070b2109c667f857683270d7c531417f84e200140c9817f11e909c603988f5027a23bc370813d034e23bc0c4833e82273204488811284cf2414477425393ca14141294179910e262c0bc410f90221f22085c10b021d095e605885118c231d40a7893307221a5c073838b01a6164467f8a4f122a215c64189110bba193a129c697046906e607981b88383216c0e040c5818a216c02641138b9e304c08f8c2701961a5c073838b01a6164467f89e512661e6c0898c8318ea1d6c39141118d121e6c0658110846b039c67f8235071507be35281ee848b23bc28784d507d20a9a0dec0f3037908d62c880d2844303bc1c5415d99b605720dcc37f19fe06e2108c6890f36083e06589330d2e27940f7c0f319fe06f61c581b98b2203ba0dbcc8b095d06b62c68698833f1634678419d91da1a620aec8ed19e1053e63d8c90823f31e4346411398f2324207ec4010ccd03ce69886ba81e334c432e40ef9a622262073cd330d75034e699889881a311a412240c38aba088204ec43904690036006889e812325b42e340898afa23f2043c6310a0d01c625c88f880df1914068406d84721862034c60b11ed01960d783e2800b23ec0d080050e1623d2026c297148d012e4238527104101264138843104500be3b18840804f0c6c1084005800a23bc28e8253004e001447b88ef0a3a25f441784db11f600bc4668048805f207404380d3009623bc41781a10a3a188c26d8109029e116c449802f04ce165c4e583c90709012e2ae84590f7210242bd402f805e29c2024c8ef105e068428e862309b604240a7845b112614844f4845d072619d41bb854d13961d2420181ef0fae17440dc85750ed2047c45f802f80e201b2013c8fb034223e446e88f6800f2144630400591f6068447d8027000a001c47b8675112620b43d684d30bde0ff416282c707ae1cc401785fb054900be01784fd01e500be5388273058227444a44007856223f42cd88a2800b23ec0d0806911ee0ca410188f9051e009c02488f511f6001c16282c70476030c398859d050a01941d9829d054200bc066843f033a143436e834f00960c5c16a84970a8e12540d6811b00660574002858f105a124c295402f809223e4147806911ee080c11d8065004e0b14163873111f616740618007065223d4477862309b6044c23c883b01220cec4e5804d01ce00e4012802f0ffa14cc2f58117041e1bcc1fa8088809b23bc286804d049a191c467872e809b23bc26d8623058a23e428686dd049a013418b872104420b5448987d50fae01ba044c291045501be255849680d3009c47d82b103410196227819e804f23ec0d088f50e1623bc032802711ed019647d81a111f223bc47a806504fa12f447d83b3110a0a3c26d823b06be095c27f82d1013a) (q (ReplayFast.packedGroup 6 0xf041ee88ef0782127441980a3044501d608180fb000e23cc03a88fb022208ec28d88fb08ba11043128787080a112c0b0872b0af504463c3840502da041e22e84410c4a1e1c202844b02c218ac2bd4075820e080c03a4107888223ec1e484cb08ba1b9416989cb0be62a1c421884511f618943c38405086e112c0b089af0bca295c115847f090a19fc1f04103800e23cc07d84410c4a23ec33a88930f0e1014416845d084203fc18e86e514f503ee00388f301f606d447740fb91f6001c47980fb11ea101422e8179086a0c64266402f8cea20b41f98787112619d4416875908be00ba07dc00711e623d447d80cd0a020a3c3b081a6819b19d44498787080a20b422e82130f5a1e8426985d3077a0edc1a3874a818f23cc0da88ee80eb035c18688b70b5d01be33a88930f0e1014416806f0f5a1d8c26983d113a21c644a883b7079101be1de81070735018e4838307018d001e47a800700c601bc47c88fb11e601d4045841b00f9031e146819506f101f606b81a3035608ec3cb807f01021434068835280df23cc47c800711ea018c11d8381091220b403782130116033c06681ab13ae1e5c0d1807f01022124286836711f60d4c030897880df1bb4037825b04dd018e031807d083623ea03ec007040623e411d838311f6001c47a80cf00c623e411d88f308a6031c44281ab00fa20b40b0815901320fba03ec797112a01fc040850d05d6034449f88ef00fa0142068c35901f5031e194823b11e612dc158816706da0d9c477849d13a2069c07182eb0fc6031c44a805d00be00f408d8511015e088c0008a78818f0d341324063800e23d406788f9091208ec1c088f3105a084c02d877b1176031c0b088fb003208ac24f84cb0139016e11d8489019e016c47988fb0476080c1c180e3019e1224068809900c605640d140d181c6069c0d58381105a084c41f80c702c200640c6873504561c2424f8195031e163c4c484cb01fe0d9c335890f044600e4539405b91e620b410988ef012a014431884db06860d2c4c482930926016c17940cf887610dc3cb40c78f2e225403f80810c6e253439b8308812b23bc01a8050811f23bc17980508117111c47740638476080c1c1878f068628b41a58359069d001e00388fa80b70fe453b405587f2107a029c9d107f22002019c22b07fe104a003c8f300aa22144168007011e01544798453012a31640038b83181629bc1ca88f300aa23d40318b09038211ac07e842501ca060c541889d058213c42d48a49096612c420d8c9708a6069c0c5863711f2014c673898d08762214216882d1a0e1f4c16b8b410142304c2e7823100b62d0407281a7031606540d287d303062a0c4c6808100fe2c2447c823b1706316431a86cd0d2612b453c87ab06da08cc00081cd070631b4179890712ea2bd41908033183e04b448882ed0f3a287c5ac81b680b7335c3038213015a024c29585cb07fe016c41f878316b20cfc045869d0d461abc504409591de127414282bd05e5023e281805113e61754351898b08a6274426982af0f7223d43db80c9099a19c4357807b0c6e0f5421d883e8117341c62c8c0b10ce0e3c4228c1f0aa2309c4f08a4518c2287c0a78651126606b2031c52308a6040a029c0db0476221441680e5131a069c197807f0102018c0c5809f0daa114c20d805302060d741ac887b00ce23bc03ec2670cd60bca033c23b12ea03b41c181410f55018e12789f7124e19dc2134059855a018c493405591e6019c02888f5000e297c44e8a831706341c62c88f9181629bc1ca87d30192069c062807b168211ac454807f01020a3c16c8b4b1492012c66b84b30962141402c85d701a2325c584804705820b9405085cf00a9014602888ee80cf001c47a81a701ca20b447c88f30476062c4c6863708760a3c0458c59000e2e0c6058a6f072a03940c18a83113a031423580fd084a23d44c6843b11f201fc040804b11e60a3c416821300c22c2416084f10b52292425984b10476069c0c5863700fa325c66b8d070fa60b5c5a08b59091a0cfc60985cf00cd022e477849d09b600d4097826b0f1e1e343c18867071e211411485cb05c60ffc06187d7090e1c2203ec43b105a1dec34f826d1176022c39b838f0e961c2442289871112223c04780c280cf08c42828c591816032c1298933029e31842d189e103ea02b402a40618a9615240a9853080ab339c636811080971b5413440358782200416483f905e5001e47d88f3000e23e402588f3006a001a025c82d0a061acc4f983630c4a23d40d3882d0ace122c44283f10b36007c11d845300ea032424882230b920e0c0ca84d3055e0a842b880b702c6176201ac52f0a5a166c44288d8800f23e411d88f30c4a001c477849d07821474419881d0d3a274445983f9003e0a02005c055047e15aa003cc0b14de0e545a0822d00d620b40258b09038222a433d8b4b183e0d8c47a87d311f208ec6838c5911e6227421b827500ce325c0058275192e10dc44e8c0b14de0e545a0822d00d620b40258b09038222a433d88f50fa623e411d8d0718b223cc28e8af5044a0e1c25984b1000e20b4025818111f1001e00c8007019e09d421b882d06c623e411d82a3007606cc01a84a900fa02545008055023207a43d5400795060c9c60985cf046205640d382d70c26183c04c883f16b2018435082e502d2) (ReplayFast.packedGroup 6 0x28fc2d4867b16b20e1c02784b313aa304c27182a7184e08c40248c970c4a0fe407d83a3108629143e88c61074a320c2cc871d0e79012611189d10d0201241858a5702be0b8c043825916822bd42c1825680b71f6c41684d909961edc335809b0445014e08388fa8017179c0054033802e001c46b8032809f29bc1ca8b0903820b0444e8a8309e22d843218b41067d00ce47988fb005e005c02788f711e600bc01988fb0a02181c02d88f4809f14040a9823b09b218941da87af105a06c442785710136165c4e589d10a4900ce00b8437105a005c00388cd118a00bc47988fb0a0208ec26c80bd017218943ed84cb0e961ec444483b50cd6006424f822307f21ac40248a56805f005c00388d3002e00cc017848911f20ac416e88f6806723dc0178203000e1ffc00b88f30c4a10dc0b08159081a239c109822a805f23dc00b815911e600bc00b800711a623d411d8033032e00640b08041139a0d9c1b6858913ce0ae447d88cd118a235c31280990efa239c115867f0266013c00580530c8a087c16d875c80a704cc33f80190b12233446282270c2203240d3875d0236129427b80ba80170a8c0d9803b0016259a027c62511ce23bc24e8053028d010600b861b000d00ce47b88f3000e005c47a802f086e23ec11d88cd118a235c02088f3000e005c017843704760ed446688c5132618940b0803302b20262020c82d042618940b0852b0456172c41f82e307f21e3c3c18099105a084c1f88019093e0104298863b08ce03fc061866b0f2101060d9892d00ee013c08c4033905a239c420822b0e2a201c0ee87eb0fe2134c0208a56805f005c00388fb11e600bc00b861b000d00be46288cd11f210143c38625137e0f442f2852b02660e744f5867f0cde13dc44586d10c71005e0178007002e21ac42e88f300e203244798007002e217443588f5005e00cc431807d01b608ec03d84cd0c6a020403f89270c6e056c36687e902fa1f2c47b87ab03c501f601780b911e6001c00b88f510d2024405884cc80e323bc31883c109aa20cc22a857080cf039429e4033817a02e426c882d13760362017c007005e23cc019881700a100ce47b802f11ea001c479801700e2234403e402f91ee00bc05180e511e6005c00388fb00ce218c43480c701c2037447c835f048223bc41983c10c62127422989d10066026421d892703aa044c092403391de20cc318854f0065028e00b8007005e23bc47988f5036a23e411d88fb00ce0d7c24e845313a220cc1e0863110c621a403d843b010201fc08986cd0a56172c4b283ff03aa07641158a7909e6042a033c453021900be47b80c911ea001c00b88d111e6218c017806701d623ec2298869013d019e0d1807b034e133431a81030222020403f8195048229e43d586cd0d2607541c186d903c603441b68975120e243c08d83150642085405b833d05de1f2a017c8f7019223cc003801710d223ec229802f01d60af40338130813f0af4165813080cf114c40988e1059500be63688f3000e005c43488fb11ea23444d58453005e31640388cd7113a2a0c64b8d071706302c53783951612028c3e9807b034e133406282c1010201fc16b8b4108d6024c05682d9115202845248c130b9e12cc26385cd0f3624cc0aa8195034e0cbc04f806682ab06b40a6cc7518c2291460f8c26826316841114067847602d436a811b01a2019a097c8ef0f5e20ec2054113839e070c274410d91de1b14335808e812323e43c38405087625fc0c2809108d902561ff829080cb1c54115867103cd005e0328017000e23cc40b805080cb005c032816711ed019600b800711e623ec28088f50682019421c88bb0219019600b88f700ca01f447a406591e6140447d4033878218c40b9803280c331642e7401b8aca021a00bc8f500c223bc41983c111e618c424e88f7018e23e411d801713ce0a3c4e682b70dc2026432a858902ea093433489d10d8620040dd81bf0a9e0534274401791e6018447a88f7018e23e463688fb18b22e0c6058a6f072a2bcc0d7846b01fa10944778c1f1a0e335c0458051012a2c24072877b0262060c64b8ce71506141444e80650b52292425989d50962044c2c2801700361f844cf8162812b02544794061800e23cc03087670192110c47a812f051e1072097c8f511e6001c030882d0ef61db43b58739025e043641682130ece110c11d80c91196230c3b6877b00f6133413686370e6e1d2c384822b130e256444480ff01861624171846f14ae1adc086815f03d901860aa88f500c20a3c3b081a680c323d452f8c97025e14144168ce71a0e001c4798cd7042623ec0668c5918da018452f889d1506307c47b8b83181629bc1ca8b0901461f4c06282c1168211ac45482d901420d520b1c21d01260a92030c1530a56211c064807b099a10ec31b80610b9629541ff83f90456274441f83cb09da1e343c181f90c7e119c3e6415591e6140447d412f91e604bc064813111e905061db839a826309a40aa841c825f140447d40d985ee0362058c63711f210143c380b1110e0c640bb411181b623e42028787016206d447784cd0c6e02442094103834e23e420287870162221c0da83ab11de14ac52984cc80e323e42028070800f001c47b40fb886e295a051ca6f072a2c240e08b41169501d65a084ee800f001c47980fb088218943c3807511de)))) (q (q (ReplayFast.packedGroup 6 0xca4038882d000e002407588f5016a04e40418187011a000403b808a801323f44798885000e014447c8071001223d2048c9470fde1ea2046c13b0272251c21787a88013080c1548329128e21ec004813902761fbc06f8121129e08f40f0808b06a60e0c33b808d06d2273c17482e080a323cc02888fd110a001c09f8817078a23ea018cb09113a0cfa003c8fb11e6001c0d0803080eb318c0a78933072201d2018c03111e5022e11c820080eb0be403a40618d46144202dcc7519ae018402d8129122901f6630814f18ea24cc1c88075052e04a417c405b829e016a03dc933072201d652781ee8063001c47e88fb083600c202cc84708c60b0a020c33309a100c600388fb11fa01bc018403d9826309c47e8295029231642e782310a12010452289df18c227840a78a1f12660be413e403191ee2e0c5378395161207042358071030622741608a8309e216a452488f5034e062c31b807b0876001c47e88fb08a601fc04085010062141464b8c6d008a023c3e982d70c4201640268b411a0e339c01e8c1f009d00f660583951612070423580fd084a12cc60984c70b9a341c3e988fd110a0f1405484b50b3e31645ac8c1f13a20a142e789f310ce2bd411882d10d4209fc63082e50ca2193c0a78a590079013e6058a6f072a070423580fd084a22741608a8309e216a452484b31826131c2e68ce7168223f4022809508a620b461380750b3e262c4e88b59076e0cfc48b8c590b9e08c402081f513c2168c630814f18ea24cc1c8829703de24445278143009d01d647e88c919ce011404a8453085a221460588a318b2173c118804109b2056c3ed85710f9a17f42fb8809108620ac3bf81410f3d013e50f82f8808314240568a450081011637a82bc808331843cd8c75126600f61c88296806f0ab40594031800e23f4018841b11f500c600388fd11f601bc47b8b83181629bc1ca88f500822a0c44e80c508d603f42128b09058213c42d48a49096601c403d80810876069c0c5800711fa00f447d850100620d24282860719ce114c4428cd7066214ac08680cd009e3164258804504060df4194803701ee31b41a2823d022e01944ed821b005a072c2f681c703ad01166058a6f11ea010444e8b0905822a0c00388fd007a23ec229810d0fa601346098b83072a031423580fd084a13c42d48a490966033462c84b10b9e181c03881a7031618dc03d843b012a14242828ce7192e335c68380450e1a3182037c45301d6027c37a806f0831014e22980eb00a500f647b803d0116001c47e88f511f6114c2808031110a01f406b882d01d6024403a8082812301f447a87968107020411e8927000201dc100407d807a001c47e88fb08a603ac029407787ee088a029c0530d3a2744037c2cb0b41016e49981bc807b23dc47d803111ea010400388fd170629bc1ca8a83113a03142358b09058213c42d48a4900b601bc01e8b5880eb093c30184dd1099016e44281a700e201ec44a85ad0c6e016c19280f701da0c041fd820a80b723bc02d83c109aa04ba038c0e501920142018c00711fa181c018406f800e181c47e404d809a28fc5c185a50b0a2bcc3e9807480cb069c64b8b830fa60b5c5a080a1015a173c108406199ae318c0a78c75126606f4024c9150b760be2018c8f7000e23f447a88fb08a6012417e82f5006203ac04f86f508320b2c4c58a5c8063001c47e804108a6016c44e8a83192e221466b8b83181629bc1ca8b09112a1e5c0d380c50fa6033c3fc82c10c6e0b5c235806f1682339c2788095015a316445482d9014214144538c6d1492304c2e784b3098e1734118879b041e00b405482bd0bda205c018898a80b72214477810d0c6219e41fc843314ed012600388fb11fa114c024805b0d3a274416585a080b7001c47e88fb08a601240758053813e29542918418809f001c47e810d110a069c26687610c6e10ec019404991ee2e0c53783951612070423588f50082227454182c109e216a452488fb16b200f2020c9ab03520394028403d94de0e5458481c1034e20b400388fd110a2e0c54182c1113a114c278810d16c21f4c06484cd0ec20b5c2d28637168210ec019802f002f012447e8453110a00cc017896d192e335c6058a6f072a2c240e0846b01fa10942598c13098e1734049806f18b2223411880cb015a043444e8d070946172c027866b0d6a31b40208017016a086408d803d1509010662c87d31612341c47e888518160f143c585b115ea2dbc2c98a5b0b460102027c0ad0fa62c2447e8cd7181629bc3628af5183e09fc1888c6305f219440a783a10379012604a80648083318c0cf4033905a1cdc47388df0456274426981dc805f20b435783f2802f20b447e88851816002c109879b04c20182005ccd711fa339c282817e800f001c00b88d7002e23cc00380330016234c4f388f9005e23ec0608106801700bc0058033002e001c47982ab11f6211c27387cd0336264c42380190c8a158a005c033005e23cc00b80070016030446989e700a623e2005c017006623cc15c82b711f61894280823b11ee23d4020800b11e6001c00b802f00660ac415588c5119a006424f88fb0a0208ec28d88f70082016c44488d318da1f6c27a8c59183e0b3404187d30996264c6738d0712be29bc1ca8b09038211ac07e8c97017202f426181f50c4a302c54182c1113a) (ReplayFast.packedGroup 6 0x20b40388213083a062c0c1843b00fe18dc541889d012a033462c804911ee08bc63680150096006c58482c1020a339c60f8b8314de0e54062832d0a16292411b8c9711f62d6404d8b41000501265c18a6f072a23d409e807103062a0c44e80c50a16292419688fb019a31640d3818b0c6e107403f843b000e026c145823b013e325c5ac88ef15ea1f4c1c6848d168208dc47b822f03e231b449183830092001c04d825d11ea04f447d81a7065e02d402586d500a602ea024cce70116339c0038c6d045e307c5c18a6f072a2a0c44e80c50a16292457a838d11de1f4c2468a75065a08dc04a882d0426141466b8c9711f62d6400380530c0e22142188b09001214ac41f8a370b961afc02485bd0139022e60f80028037144c00d4015800e1b1408a84308007141466b8a7500d201ec00a80cb146e000c04540bb81a2176204ecb6f00a901de03b809c8173229c3718077071102ce3bd88bb060501662298058816318c42298561126a088a054c8fd027a08ec147827a8147026c003828b03e2004c09e823b06be014c49240a189420b7a04fc1fd12950276449817080e7224c318807302e210cc03b409b8a0223ea049ccd70a0a024a041ca4f0d4a14140414093833a0574041c08301260882045ccd70a0a026a03ec8ef105e144c4ca40778c62283a00aca35013a053c00a404986b6016c0a7893313ca024c03b8c7501961a5c03e838b011633ec02487c4810b20b4042409d98da01da00ac0cb0029026e34b8234802b1a5c00a408586c61a7c2fa809c802b0214499838b13ca024c0694011802200540e9409999fe03c2049ccff04e5023660a84c68117341c51d40859a0e039a041cd0701e501f6683865880f723ac08f40778992047a03ac4b1023d0196475868880b729146314055866e23da025c04b11f901460c988fc805f0aec017404f81ae0eba026c10111f9011e0fb81fd068900f621d8007034e0ce43998761027e1ea414a831a806f024413b400f86720d12006c1f100260a2c01b800f01aa0204014800d0976085c013401380fe004a016c8ef0c6200b201ac1d1011500ce37c86f1048500be0f98246805b147c48f400b8c620f043bd8054800f001c47b400991de1f4c584889d15062bd45c18a6f168204b2003c00711ea0024479813d11fa23ec3718887027e229c2f640098012001c09e88f48013002447981a111f500260038009027a23d2004c8fd001223ec47980530015005e022808e8017002c47d88fd11e6114c47e8045011d002e3e980c91706302c53783951612070423580fd084a002c47e80091a0e316447c88f3000e04fc282882d110a23ec016820d192e23d44a381390276011c5a087ab11520b9c5248a83058212cc44e804d0962304c2e782310066339c45385ed0df2005c3c789c118da00bc26c87db0f6e307c35a8c27009e30d4522863115ea01f2017cd07015a024c3cd807b029a245200bc00711f2002c09f88f3001223ec01688f50066339c62c8b83181629bc1ca8b09038211ac07e8425168222a452484b3096204e409d87ab05ce0b0444e87d3150601342e782311826325c47e8885105a14146838b590062005c0fa84d913c22144630814f00f60be40dc8af5078218c41a88035033214fa00bc007027e23cc00488fb005a23e447a813902761eac1738b4116b200c447e800b006601146738c591706302c53783951612070423580fd084a22a452484b309620b0444e87d3150601342298947192e221441685051a0e00f40038b41006231645c18c0b14de0e5458481c108d603f421288a9149212cc25888f9058222743e98a83009a173c1188c130276251c28280c90012341c479843b010220fc01b8ce7005e278400b885100e900f6399866918da134c60f803c80670ab4048402f96da05a40a581230235005e4798c0b13c206e400b8af50c62025200bcc0b0a120212005c8fd11e6001c09f800b11de043431883f90afd002e47d800b11fa01bc479400b800e002c10281ff0f5223d2005c00911e6001c09f88fb041a2e0c6058a6f072a2c240e0846b01fa10943e980c900a2325c47e8885105a335c6838c5911f20b9c54182c1113a28fc2d48a49096612c447a8947009a2d0402385cf0462032c00b843b030e1ccc4068c6d015a1e6c499800b053a0cbc1f38c7501f2318457a8310802f014464b8cd718b22e0c6058a6f072a2c240e0846b01fa10943e988f905ce0b0451f85a9149212cc258889d150623d402685cf0462032c60980c9000e251c0238b4111fa23cc47d84530012341c5ac8033005e31b400b863115ea164c4288c6100b5005e5a088fd11e622144168007027e203400b403399ae032c5a088fd11e6114c44e8a83110a20b46058a6f107e00cc3188af50b262144630814f1266019405e80bf015a23c416a829c806720b44798007027e20340194065859e23f2028c8f3000e04fc01688fa80130024003813d11e9002600488fb11e6001c09f802d91fa2344106400991e600240d088fa801323ec02888fd0012141462c8a6f072a2d041168c0b17061094035820311f20b9c44e8a83018a22a452484b309622d2c4798071105a2214003813f114e01bc2f68b09058223d41018947027600b40ab8081007224c40c380f5085100b647e802d19ce335c2498c6d00c9002647d88fd11e6080c47c845300a2)) (q (ReplayFast.packedGroup 6 0x230446488d3049214d429b8277099e04fc11185ed009a1a0404b84eb0b86003420981eb090d002600188f711f6000402288f3001206241784009800223cc47d8189183e2d045ac8a6f150622740628775001e000447e88f3110a23d400188fb0342005c018847b001223bc01683c1038a146440b80888013141466b8c9711ee01140038c6d045e29bc541889d018a0e545a0806b001e0b64342801118b222a4524806900ea032c00181f30026002c6738697034e038c00088fd11e6221447d833905ae11a4172879b1266279404c838b01de09c467d87c5122a31d451a8a370012162c00a843b048a0ea2005c1a7000623dc19480e3000e07cc02280350122037c43d80370016225438d805f0ff20a6c02180a5061e029a00bc00111e623ec03788fc801f000447e804511e623ec00180071706181401981c88017000c0038035057e037a000c001000e000c47b83168003002c479800311ea000417f82c7058a23bc41784db14f21474405400b91ea002c00e88f3087222ea005c00100060bfc16382c5057623dc00e88f311f6001c0078339003214340b0882d08f2127c126821306e50006003800311ee07cc02288f311f623d409e8349003e038c194829b034e0c04477830f107a18c426d8001007604d4005803b0006001c14d88ef065207cc42380210a26094417d856d0a8204743e480ab002d002e1d681e500ae02dc48c800b0036094403c83a7053e2a4c087812b04760342000c8f3000e000c47b829b11de18c400e8439012a23cc001800711ee0a6c47788f511f6011409e8349003e07cc00e80e308721e640128329060220f426d8001004608ec4c4401b91fe08ac4088248801723bc1dd8770800323bc31881a70006038c00d84a302120fe4005851d0dc20bcc08d8081000202bc1a2402591f60284010c8fb131e01f200fc8fb008a23d409e8349000e000c47b801d11e60594017832311de20bc51287dd003e23cc0038003005e23bc51287c109b618c44428411077624041ff855902a204da00fc0e3034e2a3c0ef8020803b23d40038045000623dc11d81fb07060a2c491802511f60a2400f801d010201fc2868283087623cc09e80d1004e000c286898908ca23ec48286790cee00a4050807c805304f4001850d000e07ec071832905d6069c44a830500ba017c10d811b015e24ea013c23b000e000c0fd831301ae0c7c01540158c62025400a4025808a001c0018289010201fc28688ef009e23dc194401191f6009447981890006038c4798011004a10e43bb895b000e000c0fd802700ed004647d80250dbe001c001877703f623bc06b8027087223cc202802911ea04f400888ef0006001c040807f0a1a22dc0274011830a12fc0084029887223ec3cc800310061ffc0ed40278006001c23a4025808a001c00181fb002623cc20288fb004a18c401388fd114e1b8c229893900520f04209870509d613a411183350496176c023803c805323cc012802711fa24e4014404780da03a2014c887153e101447d84d706ae14ac0584027804a0114003800303f6004c14584c10476011c21d80810506143423288f70052009c0228025008e001c00181fb0982004c040850d051608ec141846511e618c420288930af209e403989050dfe0ec2014c8f3000e000c26d863103f6101447d88a7110e02e42ac816f033206c432b832b0782019c180402780a205ec3a84025808a23cc47d88ef11ee033400180d7000e07ec009828b0ea2176c0148081004e009410b833a808f000c0038313008a07ec00984c10102143447b82ea808b23ec28088f28083000c00383390c4100f600180070bb61d4200dc3bb003500ae09e842301a2018a00dc4a308ed005e1d38a92800723cc001801711ae021447d401791f6000c0d088fb0006001c00f8017051608ec3be88f6802f000c47c8441000623ec00b88f90792132c003801f0dce269c00d864b1331006e21b88f9080a179400d852a802f001c00b81f111ed005e47d8003003e005a00dc8f91126097a00bc8f9080a126c0834011937e098a006c14504a9002e477810b0c820eec0c84003800623ec47a809b0022002c20d8189001a11e40474011800623ec20d88f50312026c477800d819210e445d813d0ef6069c003828b0476062c20e8637051e0254059882d0e12261c07f80c30d7a0d82001c09b000e0a2c001851511ed000e47d800311fa003447a805908a623dc0d38071008a005c1798087024e046c05b83ed0446157c0208060801b001c47b88f5013623bc008800d19ce31b414581f1005608bc5c18a6f072a2a0c44e80c5065a142c5248af5071a1f4c24682371682000c47e8c9711f6069c5ac80531612002416b808d05ca019460f8a3706b61e6c49983910106245463a8a3500b6316402a84050f0e00f43a981688023000c66b8c9711f6033462c8b8314de0e54541889d018a142c5248af5071a23bc3e9848d11fa014c004808d000e23d447b822f111a0cb411b8c6d00f6032c30381a705ae02b43cd89330126245463a8a35183e28da001c09b11f623d4001801b013608ec47a813d000623ec003828b013e069c064825d08461d8431a807f0412011c349801105060d9c1b688f701460e0c10d890e8037001c14588f703e202a422980168007001c04d828b0476027c47a813d11f6069c5ac8b8314de) (q (ReplayFast.packedGroup 1 0x23ec00088fd11e6000c229800703e6004c47a88a701c600fc0208329034e0acc15a85db11de249c12580390c620f0419d803308ca0a6440a88170ffe) (ReplayFast.packedGroup 0 0x11e6001400088f311f6062402288f70012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40000600000400000a000000004000000084000000810800000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40000600000400000a000000004000000084000000810800000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40000600000400000a000000004000000084000000810800000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [47, 52, 59, 86, 91, 122, 157, 159, 182, 205, 206, 226, 229, 231, 235] 0x8a40000600000400000a000000004000000084000000810800000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

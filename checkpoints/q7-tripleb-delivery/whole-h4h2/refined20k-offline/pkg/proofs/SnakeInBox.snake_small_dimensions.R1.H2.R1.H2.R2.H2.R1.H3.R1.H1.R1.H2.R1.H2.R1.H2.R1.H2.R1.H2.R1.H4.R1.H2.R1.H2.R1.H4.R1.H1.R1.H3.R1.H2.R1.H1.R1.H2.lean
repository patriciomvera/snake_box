import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c32863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1e635469853)) (.fork (leaf 0x1021c437869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d633c6584b)) (.fork (leaf 0xd219c32849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3783f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e22c456891) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ca1b434865) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xee19c2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb215422815) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c45782f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b452825) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d44c839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x202304588a1)) (.fork (leaf 0xe61ac31843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722644a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xea1cc32855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x4f01e)) (.fork (leaf 0x1da2f45682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a23344684d)) (.fork (leaf 0xda1ac3184b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844e891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d2394628a5)) (.fork (leaf 0x11e23445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a232463889)) (.fork (leaf 0xee1bc33863) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f81f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61cc3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc2782f) (leaf 0x128820))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1622a452889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe619431843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61dc39863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e470881)) (.fork (leaf 0x1622b4558a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x18624c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xba16c2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce33c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ce2bc53827) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1622bc568ab)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1762744d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x12d82a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1662ac51883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x104a07) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c457831) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a472869)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac32863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235469855)) (.fork (leaf 0x1e61dc3a873) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21c434867) (leaf 0x123816))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1e6394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea1942a845)) (.fork (leaf 0x10e1b1) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x1021e43a869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a632c61883)) (.fork (leaf 0xea1a432863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x6d05a)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61b43584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15626c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c31827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3bc738af)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c237c6789f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1181f7)) (.fork (leaf 0x1d22c454889) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c31823) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1422644b889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5)) (.fork (leaf 0x17a2b45582d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d21e434865) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844f891) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd219c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4b81f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15229c52889) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1762ac4d83b) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc2b837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5582f) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744888d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822e45a839) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcf597242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021f42e83d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1aa2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c436831) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214427811) (leaf 0x110a1f)) (.fork (leaf 0x1762bc5588b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a23346588d)) (.fork (leaf 0x1d21a433865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d6394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x1e22c456831) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19e324638c3)) (.fork (leaf 0xd219422825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b435865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a631461883)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b22844c889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d432855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x5702e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x14227448821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0x13623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1be27c4d88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1101f7)) (.fork (leaf 0x1d22a452889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822f45d89d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045f8b1)) (.fork (leaf 0xe61ac33863) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x117197) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c470881)) (.fork (leaf 0x15a2ac5288d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a23346284d)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x13224444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62d459893) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1111a7) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12223c46889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1cc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578ab) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e3346588b)) (.fork (leaf 0x398370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x116a2b)) (.fork (leaf 0x1021f43a83d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239464869)) (.fork (leaf 0x13a2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1d239c728e3)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc70881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21e434867) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x18622c41803) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xde19c27847)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43282d) (leaf 0x12781e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea1b432863) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2744d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3184b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15629451883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce19c23827) (leaf 0x121812))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c64869)) (.fork (leaf 0x1a625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2ec5689d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045c8b1)) (.fork (leaf 0xe619c31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b22644b889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7)) (.fork (leaf 0x15a2944682d) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19226444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1151c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4781f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1722a453889) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334648c5)) (.fork (leaf 0xea1b434865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12620c09803)) (.fork (leaf 0x17e2c45788f) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c63867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d454839) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21a433865) (leaf 0x122894))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456891) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c32863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021c437831) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10ea1b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a2334658c5)) (.fork (leaf 0xd219c32829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f63d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b448831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca33462845)) (.fork (leaf 0xea1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x10213d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12222408809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b435865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a839) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d632c5586b)) (.fork (leaf 0x1722844c889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c63857)) (.fork (leaf 0xf21d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x5602c)) (.fork (leaf 0x1da2b44682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da374668c5)) (.fork (leaf 0x1d61b435863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844e891) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x19623445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x20238440861)) (.fork (leaf 0x1722d452895) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b232463889)) (.fork (leaf 0xde19c31847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac678af)) (.fork (leaf 0x1be27c4d897) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10d1f7)) (.fork (leaf 0x1722a452889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1da394668c5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x118a2f)) (.fork (leaf 0xe619431823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61dc39833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e460881)) (.fork (leaf 0x1622b45582d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1822844f899) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e639c718c3)) (.fork (leaf 0x18628c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc758af)) (.fork (leaf 0x14227c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4780f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0xea19431825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee35c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc558a7) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744688b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021f43d875) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a472869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1378be))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xd619431843) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61ec3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433849) (leaf 0x123896))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c4e891) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e6394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xbe15c27847)) (.fork (leaf 0x1121b1) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43a839) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c634c61883)) (.fork (leaf 0xd219431845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc33857) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x72064)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19626c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d81f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1f61ec3583b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22e454889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x13625c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1a233c668cb)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023045e8b1)) (.fork (leaf 0x1c61ac33863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1722644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x85)) (.fork (leaf 0x1da2c45682d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844e899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x15226444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xba16c2a853)) (.fork (leaf 0x1722d4598a5) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x10d1c7)) (.fork (leaf 0xde1a433847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1f62ec5583b) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19431825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61ac3182b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d63346588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x122814))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b454831) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762b45588b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63b47586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635c69853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc214426849) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0x2022043f879) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xba15426845)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10f1a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62f45d83b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a631c61883)) (.fork (leaf 0x103163) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c69857)) (.fork (leaf 0x1ea1d432855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x5a034)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da3346288d)) (.fork (leaf 0xda1ac2582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e821) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ca31452865)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a232462889)) (.fork (leaf 0x1ce19c31847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x112a23)) (.fork (leaf 0x1722c454889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1be35c678c7)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045f8a1)) (.fork (leaf 0xd619c31843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d638c658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238460881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15224444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce33c63847)) (.fork (leaf 0xee1a433863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2844f897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc35867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1161a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xca18c22825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xee1cc33837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5588f) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec35863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744888d) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822e45a899) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e3346584b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xced96242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e27c4781f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43683d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x16a2644a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1da3ac728e3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61d439833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023f460881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433849) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d639c718c3)) (.fork (leaf 0x14624c41803) (leaf 0x132834))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee19c2b847)) (.fork (leaf 0x1762d459893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e42c839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21b42682d) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a324628c3)) (.fork (leaf 0xda19431845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x17627c4e89b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc2b837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15629c51883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x102a03) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc54831) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c54869)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1de3ac678cb)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023045c8a1)) (.fork (leaf 0xe619c31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d439855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x87)) (.fork (leaf 0x1da2b45282d) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1922a444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2cc52895) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1a433847) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c72869)) (.fork (leaf 0x16224446889) (leaf 0x115623444))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354648c5)) (.fork (leaf 0xda1a432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17a2744d81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x14620c11803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de344678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d239c53867)) (.fork (leaf 0x19a2744680d) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45a899) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d633c6588b)) (.fork (leaf 0xf21a433865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3785f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1e635469893)) (.fork (leaf 0x10416f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb0d5a2b2)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21cc514450585761542281c25704591406595844d08aa022424082a489ff2c9409384e7033113f6093846e89e71e4c5618aa889e3044c27244eb855a1adc37c86b289cb0e441c682a4833b067459244dd964e237446f87ab0f662af455c8b390f6e13663da84be89af23445f488d4899b2b0c562835a898b264c4ca829e89871e4c5ee829f13262ac225fc8e111b60a9a25dc4030a310cae49d84ba86530ca41958278897724fc15344b5812e07aa072c0e301ca0a92255c8f711f60a7a192c327064a09e2254c1f516de07c2253c319062a09e2252cb2905820dca24fcfdd1fd90d3e1a78e18892f0d3c70b447b869e3852233c34f1c2511861a78e10858f0b1c697445f858e34b2223c2c71a5510fe1638d2888730b1c69342fd85fa348221ac2fd1a3d10ae17e8d1c88530bf468d442785fa3462196c32d1a0510961968d0088370cb467f440f865a33f21fec32d19f50fee0058cf286670ccc65143f5866632821f5c333193d0f761998c9c85cf0b9c64142ff85fe31ca1e8c2ff18e10c161828c6485b70c1463142cb98aa0b2c16d8c46879f0b2c62143c5965a2b6c1d0c85513910e66590809d07ea03521bbc90116520fa41da437387920eda1b8c32104f10dae06c8b2086d338c442b8e32869f38340008e0e8333066459243479642035401580da8673265c4cc829e866f31ec63e83358c122c9a196ccf7055a33e217ecd151a2e04a60948b2485f734145b48d0685bb34c469982d982ba2c92163cd2305623492162cce319c22d8c65c400b994e002c198833319ba0b146498ca31966002c19982e719ba0b1466f8cc5198e32e46578ca1066a3242162cccf199a32245af8c8a80170cdc19c8333194a0cc464b832d190e0bfc63c82fd058e0b6416e82fb058a002c7f58fe91811002e0058c16858b0b1461242fb85f630ba16ec2dd18790b6616c8c4c858f0b1c62e42fd85fa31aa19ccca7196d0cde199833105ce33246658cb9194e32cc6518c95066b320c63d8b5918f90b2e1658c31055230ca165c2cb18690cce64c82af19350cc6173832d19090b9e198833305ce0b6c1658c5718b231446228c47188230d409c8c3286670c14633433185fe31d2196c32d060a0bf4634432d85fe31da182cc5f0006318217fcc6d055631ba17ec2c705ce316a163c2d9058e312a16cc2dd05b230ea16ec2fb05ba30b217dc2fb05fa3fa47f38c0685fb002c60a42fb858a308a173c2c705b63122163c2d9058e30e216cc2dd05b230aa16ec2dd05ce3f9c7f28c0485cf002c60942dd858a308216dc2c7059630da163c2d9058e30a216cc2d905b63f947f18c0285b7002c60842d9858a307a165c2c7184e0b2c16c8fe11fbe2ffa16cc00b18190b2e1628c1a858f0b1c1658fe31fc23002165c00b181d0b1e60e82c5963a3062005cb19181500260048baf00150af60048bad00150aee0048bab00150ade0048ba900150ace0048ba30015001e0048b85001500160028b49000d0ac60028b47000d0abe0028b45000d000e0028b43000d00060008b4100050ab60008b3f00050aae0008b3d00050aa60008b3b00050a9e58f8b1b16690a9658e8b1916650a7e58d8b1f166109e658c8b1d165d09de0058b17001109d60058b15001109ce0058b13001109c60058b11001109be0058b0d001109b6584800a84d32bbc005426795da002a132caeb0015098e539800a84c321b4003425390d6001a126c869000d0916433800684872194003424190c6001a11dc85f000d08e641380028467207c00542179032002a106c6eb000d0826373800683d31b9400341e58dc6001a0e7c6df000d073636e800683971b6c00341c98db2001a0e3c6b100050716357800283871ab400141c18d56000a0dfc623000d06e63108006834b187c00341978c36001a0cac5f1000506462f78002831f17b4001418b8bd2000a0bcc5e1000d05de2ee800682df176c00341658bae001a0b1c5d5000d057e2d4800282a3169c001413b8b4a000a09cc5a1000504de003859f000904d6003859d000904ce003859b000904c60038599000904be0038597000904b60038595000904ae00185930001046600185910001045e001858f0001043e001858d0001042e001858b0001042600185890001041e0048587001504162be8008820715dc00441018aea002207fc54f001103c62a6800881a7152c00440d187fa0022067c2b300090336158800481930abc00240c3855a0012060c2ab000902ee154800481670a9c00240b1854a0012057c277000102b613a8000815709cc00040a984de0002053c26d000102961318008814704ec00240a182720012045c1370009022609a8004810f04cc002407d8262001203dc12f000901e6083800080eb0414000407382060002038c0b3000901be058800480db02bc002406b815a0012034c0ab0009019e054800480cb029c0024063814a0012030c0a30009014e0508004809f01ec000404b80f2000201dc075000900de0388004806b01b4002403180d60012016c069000900ae033800480530194002402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9ee000827a8bcf000c2f34723856625da390c44d16551c7e156810c87ff0acc1ff471d855601fa017c2a9005d067e0cf8b24856b001415a471b88aa2caa225c44b165511462288b2a889f113c595445388a62caa283c471165911e623c8b2c88ef11dc59642b7856e141a0cdc19b164901de00180768d670ab4359426b800e09aa38ac9af16551c464d88b2a8e1726cc5954709857a2c1a383c00916151c163d58b268d0b26a459540d781ae2c8206ac0d516411a063408b208d070aac2f9467f8d0a2c8233dc67b164119f63418b208b0b19f459044878cfe2c8220dc0090b09011e0128029008d0fae243848b166d0c1620d83eb19d60b146708ce319da1a446678cd3197a329c18243eb87d61c141f58ca7060a32fc65483dd0d2a0cdc1e882db0d620f3c61f8b4d18811c1665c8cbd194e0c122f4ced10bd23b4a381cb2d0a822cb409383fa8e031fa4303864a8def2c9408d81a703451bd6590825b00ae03522a4c5491655103620682788abb00242ae858481b7036c59046f3945a2fb451246b18d62314a2cec59d1f611bc62ce8fae87d70fac66c4337866e31fa34ac69519191bbe04e825b03d51bb67c68a5d1f1d0c0674183011d091bae76889411da51ba61a382a48dcf2ca425383cd07791b9600282a48dc737cc12a8df08dc3371c6d18daa8dbf3a0c4718e84876b0ed459444e994da13a459646dd824e11da36dc28b06b51b6619485188daf150404a81ea8ba307cc0f5847700c6187202fc05f0ba22c8236aca3d0ce11b4e27286d1861a0f241b14677897e19dc15341a183422c92367cabd15722ce2366c30d07751b265958ac505161132363c3bb17220ed2143cb2b050e120422846c58a8207aa360c6f90dfe0a7a31ec1df03ba09e22d6c70d0e1e0a7a239c47316590fee27b863c86630aa42d6432d965611fc2b942fd90e628ec45c42fb964e1ecc5e687ae85cf1ae43d540df96420dac5ae80de858f0e3c1c58b3680170bec36082c705fa0bfc689832d0016329c1738caf07f60b14660400b87f60b141988cc519b6002c67a46c185ba34f217dcd511a9e1b0417d8d408d830bfc687843508be109616e8d3a85ff109436083eb19b60bfc1988cc68d8333c41f58cd7199a333c6778ce316ca33821f5c2ff1986329c182c2cb19550bfe16582e719610b2e1f586c10d8a0bfc18286b105951b1619b8c808d831a5464746b18d622c8462785d118a11ac6627805f18a11abe6ff80071c011ab671f80051c811aae72688771c9d1aa63548b211e1a0fe478546a99e1625cc78646a79f0629147c2459d8b3a3eb43128faa8b3b167459543f59f9a0af47e743339faa00247eb433185ce32d419986950662324a173c3f50d4e0cdc17346a78d2a32421b4ce3306d22cb41518e308d432cac20085008d372c9c56086bf0f551a6608e81a703411a5e59281ab00a2067234acc89013e322a349cce119c61a9434f82a68d0f39f47488e931d063a1473b8b971cdd011e2df8b19008d19e615782a48cef20ec45c467380020afc140827a8ce328b45f78a268cdf1ec4593466b8d7e1ec2249cf6309263d92334c62d0b6216b2333c8ff0bfa17ca332c62b0c5a0a7a331c873147628aa330c603055623fc30585a48cbf2c9c56187ac8cb30c2c3db857e86171eec3df84be86130c2c18482a483ff07cc0f58095054a07fc0fc8b368caf025415246559b6e36e43e18b268c872a9c5f88aae86e30c741b8464195b62634553463f86fa02ec1c1463d854211ba313c985130e0a7a312cad1164d188e34582a68c4304940f5461f90fa21fc14f405f80be2c9230ec48109060a92210c423084209e207fc973164103c600280ff01e20ad230dc5210812146230cc9ab1655185e7b189df1ec918564a88955054d184e08985728c132cac241811308a118165968297090217d623c8b6d08e517c66db82071b7117be35386a9167117b63c0877d167117ae7d985471f6917a64a58947054d17965b5819e8b2b29642ca45a7965a212c2d389e113ce2ce22f1c587154d17864c8898f053d177e43c88b08bbb12fc45945db9ada360a2ecc68d0d1e16a22ebcbb90d09037606e8b208bab06fc0dc86448933126459b45d3964a068c5b6819c8b9f27345f489d08b9b3e5c15b8f98844b2dfc1124589849e16222e4ced107263b4a2e3cf631eca27b44f782a681b32c845ad80d887732ca41dc8b9b0769170e7538eb88b833c641598f1a8b5f3edc2d745bb96520c7c1da45b7920e16022ccc5991f8116be2cc8fbe8b532b5c5698b38851b0a342d445ab95f62b5c4068b0a8b53210c59545a7965a272c5fd89ce8b4b18ac2f945a392c60ede1db8b288b430d7c5c483608b3f3d8c2428f648b3b3eac2938fac8b3722c45f588ae8b333eec15d8fbc8b2f2c940d1819d16da29945968595948621cc2c54593948621cc37e8a288b231e643cb829e8b0f24142c3458f95f22c2a2c6cb9d076d162e580898d145d15362a68b28878b2cb44c683c48b130754111458792060a7a0d1c1a31649160e0df81e5054d16061da8b288aff237446f8b388afb191c5e286448af3215c596457787722ca22bacad515b22ce22b9c4511712114a2b8cb2912c60c5c1db45519b6e07f46dc454f919e2fac466454d92c6152e18683bc8a93210455f89aa8a672cb426283c488eb11d45c784768a27) (ReplayFast.packedGroup 6 0x19ba412c6890c02192a277cb2b100e202a0dfc4d7037d13a627484ef1199208e5288a33145d07be0f78b6b03e1076e0ed81d90f611a1635e89f70d0920860ea8624903f294440eca35145d20062908800903705fc5b3818490330a241c68362902f16cc1984815813e027433d45cf8b9e2cb22dac5b50661204e203840504f106fe59681270a821c0c46a88d1054613e42374197832e06fc34048118c061a24325480f854e12fc42588d690172cac3858711107a1af4153424d8e22093430c480992fa25fc14f41b78fce1bf43ef41b1836206dc272480793b62774153480395822aa20fac1f316c207d22f2cb250bca0672400c52715511036205840c8ff71f843eb80850b4109fe13f827a8ff300e40a1802e8fe3044c0c147e383b6076413c47e1834e06ac27247db82421c7a20ec41f083a09e20bdc17b16e205f23ebc1a703560a923e9c3e907811f4637e8a430ce11f3e20987cb8a4214623e3c8a51156186236dc52715822cac25383c90db518961278235028208ba2fac5f51659149e312852716551efe02081ab03011b5637e86d48f6f2afc4c18aa88f6718d434147b185a20b4c13c47af9312262c14f47ad93121eae42787348f53172476f47a59e7a3d623d0cf3d1ea5111e7968f01088d1e7e76b8eea8f3b3ab4763479b9d5a3b023afce891d3d0da61b48e728eab397c73946ab9cbe39e21e8c3d10d551abe35786aa8ea736f46e847519b7a375a371c56f1b4d1b0e6c98da68d63364c6d644398872360a16ec2dd1abd1ab66a28d5e8d4f0b746ac46959a8a3562334c6690eaa3aba334c4610ea63a82230c40f0dc63a2a207c3690d5a39d21b4c36907a2103c2308e2286d30da473043d18b9a0f443a88de88b9b16943618dd28b4b16743588dbe8b3b15bc3538da88adf15bc34a8d948adf10e43348d848873109c21c8d6e884f0b742138d5a85bb0ff416e8d4680ff0aac04181d300fd127e48285fb05561e5430885a4809315bc02442cb85961d7a19bc2cb19a60cdc2e68ce887fb0b2c1fe849f19a913c6278859c8eb713c43ad47578eae1d6a3cbcf611ee51e2e7af8f728f133d847b847879ebe3dc23c2cf351e951e0679a8f488eff3bdc233477d9d9e3b923bdcecd1dc91de67678ee28eef3b3477147759d4e3aea3b9ce7f1d291dc67408e948edf3a0474b476d887e39aa1a7cddd069d1dae6ef834e8ed336cc6e447679b6a372a3b2cd8b1b3d1d8e6c68da08017002c6bd4761801635e23afccd307f90b2e3af82cb19591d7e6548cbe86673f14199445f9f860cca21acfc51f9110967e18fc885ff0bfc6b143cf85fe3582005c2ff00163592182c3cf1a910bfe3af842508be10d418282ff1a211d7e1e78d4c8ebb0f3c6a543339f8e0cca2cccfb90b3116767d4859c8eb73e9c2ce46f19f4a1bc23accfa30de113c67c084f08eaf3dfc27844979efa125a354cf7b092d11ee7bb847a88cf3c24233444d9e0e11322e0cf050b821aa478945c18b823c823aace9d0ea73a1c371ce710d5b0da472e443f9c5a10fa215ce29085510a671284288d573884207436988c21aac3568e1f06d238d2356c6ad1c851aae3558e50869f37bc1a743f99bda0fe21eecdeb07b91abe6f383d088c31d4423086af1bca1b8c6fa46af8d5e380a3a8cdcf0d8736ec358cda50d4f364434acd810cd335ac21ccd57084f0b746a143fd99ce0cda16ec5cd05ba10e42138d0919ca0ff216ec2dd1a691736668849f995232ea16dcc4105b50fd661f82da8667127c19983f51fa50cce1998fda893f127c2e683f51fa117361998fd889e313c47ca86a71f1513c62e68f9e892f125c7c986a71f11125e2e68f9c88f711ec7c886a71f0d11ee2e68f9a88cf119c3548f1688cf1704792444d889a1aa478a444d8b823c8a223c4470d523c42223c5c11e3d10fe21f844706d238f2223c6ad1c9510fe3558e58885710ac21f83691c7510fe3568e4888571aac72b4429885210ac1b48e3888571ab472344298d563952207c40f08520da471b44298d5a3912207c6ab1ca50d3e1a7840f0dc637f2207c6af1c150fe624b83f90dc637ea1fcc6af1c110f7623d83dd0dc637e21eec6af1c0d0f4623383d10dc637da1e8c6af1c090f3e1e78447060a343421543cf85ba34e219bc337087e10a42078d0a866f0b7469b42db87ba1a5419b83d105b60f3c358423b8d862c9a057c97307f22c82056c4bf054e22dc11d88d2815302b459580a9015e0d8c278844c8bf31b0430f829f0b9619a2086c2ad02ae048408645f3855617e42f9474f96520c8c1f486c6857b0af45798b0688ab2ca41e486cc87e3290c28943bb95822cac562828b08a903fe1dd83f101fd1d36156840702220432364cac10d91199e155862b0ccd1d2e56d8add0c422cb20b0c1d104a215a40b0822e8e930aa433447478556026c03f46139656120c30947458566253c4bb458f8556020c189807e801300242c7474392e616ea2d5c0090b551d061c18b8f07091cfe1c38b5d07011cf63248bbf0c9d04f61588483023a069c089813c81b3036406e45738ae62caa05ac2af016911be2378b2c8e771ebc59347398f5a2c9a39bc7b3164d1cd6000882c8e6726b4595472f93a62cb2396c9cd16591cae002886e8e532724596472793a22cb22bdc2bd0af50efe1df8b28877b0ef4594472587762ca2314c2af0c51))) (q (q (ReplayFast.packedGroup 6 0x22061ac8b9906b521a6594854b172a1b32433c95912c22ce21fac86707ea254a433cb2b07ea3d743cb8a0310cd1bb61fa89cf10d23a4c7528e8d11010c163768d55164a350449983051aba35c2478c3f511e11dfe1fa88668ebb273c3bf444790d2273c223447b87ea11ea2e0c9cf0b811abe376875c8b4b23bc357442991de10a216dc6ed05b616946eb442b91de10aa3b6c8ef0ed90f3e37683ce94db1bb418242dd85b61bb416e42ff8dda0bfa334c2db11de1bb43348ec0881f1bb447782db081d0f4616d88ef0dda0f421b4c2db0dda23bc1b446e38dda0b6c371459d8dda0b6c2ce446185b61bb447784611d3d1a9e16d86ed0d4d173637682db0b9929ae16d86ed0b4a374221cc6ed05b610e2213c6ed05b6109a1fec6ed05b60ff2162c6ed05b60b122b7c6ed05b615bc6d6476580161d923b1c00b0ec51d5e1fa875689e30fd4278475b87ea1d6a24bc3f5092d1aa61fa86a88f0b21a43c2478190d21e02226c9cf0899119e4e78ef908cd29a64348f3094cb21a47994a638c6218cc14f44e392c21c2212fc53d09c60fbc12f855b08352986318863306712976092871e94b709e41b8829d06f905660aa815904f1295614583c9061a0d6a529cb2d149b049c0f94a338dc2363c6cb47bd946628e459c45798f821ef415342a3854615e2488c8511221291e47e88ff053d29062738123033128de0cd8b7703450e7e18684e50b410e5e1cb839f166d287e15f82c304f11b3659483cd0d9928761e685a08d8f1b1c5944a1999c61a4467043379d52172419b4a118a82049c0f645cf900e25ec2e74a07965215a42524a0592f6201c388422b849e08aa501cf6d1ede185c7a78f5693f70b6c37684391aa927e6592824f13ef049c0d049f38f22075c127822c86030c0473b8e5b1cc5152e59483cd0a9527c61fa8f5d12a21e5c3ad86a913d716643ac85af0cf5279e5968a590e5221444f2c9e113c716b451249e190e221d414f49d99486220a4ebc56d0aca190a4eac873145516364ef8491165915de2c6857693a70f94186837c93a328ec5174761815e0ee2005c6ed0ec2002c6a9893280170f3c00548699e4e266c79446ed9a0a1bb46828d0702291bb6595823b1a0d0fd63768b2d10d22c9216dc2db0b7e0fd24e7cefd12c63bea33dcfcb066506565508a950e51063e0ca818f0cf50fee1fd8b2c939b27dc4fa82a689f313e42738a289397056c0ae8a268fe3069c3f849c9926e206415246858d0a2caa4e3c4f909ce28ba4e1c297071a1cfa4e0c2a107ca0e1a4dfc039005d224e4498b28937b2cac153880b107a098445c49bb866a181c1b049b38d1616e442189b1977a19224d7c68d0d1e2ce24d6c3350c0e1682019c033009a00ba4d5c3e5015e12fc467880e93532cac593812f02661af4405820d0cdd269627384c08feb290c2de857d11661fd42bf49159656245451d884d12b526863fb85bd0af9267e42a89d4932b2c9409388d511ae017c27c81988fe71fcc3fe857e857b28fc15e497f850625fa4c5c8b3048a22c24c4cb2500b62c9427b812702b206624c0c7ff044e05020f2c70503ca1cea4bfc29b04f525de01e802e92eb214414f497396520b341f283b492cf171459282571641222625f8889054d25962378477052e028415248819d463adc764888092b712fc153883d1171255629b85189137093c44d400995b200224a9cf5d0f2e219c4a8cf6d1ede167c4a7cf4d1ead252e16182bf121506f66b381bd1ad111d6596811d090611d24a4c7b11ee9251e6aa8694928b11f42918504928714942bd43379d620b2e7628eda858b0b2c16283368893112423b494195822c9a49ec0850fad24ee0a0893092733d8c4fb8f64926f02141c885a09267359c0d78d6887473b441d18ed292630a943eb803f103524a62a2853711c924967a08f5692472c84490c09d01a9247e2a1853511c9246e4cb89108c2b3b4430a8ed28013297c00449179486289a48acb2b1306210451d8856922320d439a452b89f22c9223fcb2d0a5611fc239490f859e0b2413c490b83a2074c13c49098492089a483c8d117ce234a480c5c511a123d611a8141044d23c65968f4f0b3e1e1c7ad8f6d10cd23be70d828d1c39151656d8545165923ae141827888fb11fc23e48e99b6e1ef46dc45499656260c51d86bd0a9123965568bfd1555233e05783e909ae171459048818efa1ea43bf8ef30f02113444048c5918a2cb217ec84105f9231e359829e918b0a742fa41e983d219ba460c8c11641230e0dd82b69183095c06a48bd9d6a22be7648ede91470fb459048a184ae226e0ad82229133016c3fc4849897e0a9c42488d691270f341db4889907a22d2441c6c1144d22063c38f3310ce3d14437cf5b1ed921b642a8a5911ad21ae1d482a490d33e3427c8f8e90cf1d5c35485990eb210942d7845e88fb11f459b485d90ba2cb2432c2cf059218f2431cb290e4a2e4c1db48618bfe1a0a42fc4bf054e20f417e485d88fa137c23b485b8bf61a0a42ccb29079a1c9242bc61903d21c2a114c22316e608a233fc67f1786121a426ca3b108f2104422c8b102f222e2421c5b90d16193241fcb2b147625e427748338b7a292c45848318c221a0a416c95d0b7a20b2417c68b0b0520b630387f70c8d20ae377882902521ca2414c541024e1bba413cb2104a203520dcc7050372) (ReplayFast.packedGroup 6 0x2e2c2d243f997160fe23b5cb8b0ed50d3e5c5834e881f2e2c207436997160da2230cb8b08c12f8659083e9061a02743a0834709c92f7e595852108061c6a545cb2b17a209e40888a8a97b32f745584ab5956a26ba5ebc2a509ca0a141b04bd58d7a188a24cc1d109312f46595827902222f425e9c541012a0e025e8cb2b102618742b94bcf861e2f2e147827a9787263452c8a2e97830e0c1c080af0546235a079c3e301e6038235bcb270c0e1ada5dfc24f04452eee02b802e927b0d8c1af828512792ede28d851f16dd2ed628f857a976302745854baf870e01941be45438a6a150c55743c187920c341e0496789ae259c4074bad958623e455548c1964201744604aeb8c5e1fa43ef458d95d616341524bab8af22c9a3c1cd670f0635a2476ce8311da3a125d4cdc31b1e1b0a5d1cf371e812e7e7b48f6b0c2e3ce43d04b9d964e17fc3ca870480f709440f8807b03d50226044871a972f1ffc3824aef965a049c577460d82ba16222f9c60d0be52e4e3c98795053d2e461918aa6971f149c2908aae971b2c94127815b09fd1d1604e83e906f91a7634e87449717378c3ff8de085ff0bfc6aa8d5c970f3a6c1918e988a5714ac5c2ca5916592e0e5938ac10e092df63198816918f1ebc4634b79964e1e445618607022a1fa43824b778ac20c5c44941c78512112a0c8c191038e0a7a284c5270a122aba067c983165502c605880bb06c1030e06780c306c12dd6148827a96e72cb429b84fc8e672cac3998be30e2118de5928145033118d631a8637053d2dbe0d681a9166d2dae057858096d328bc5ea8a2496cb2c841f4834687f72cb41fd84f705422e9428346b7964e2b0c3fb87930d6d2d8e6a086ad1ae235cc4998d530d292d7e11a8225844a089a1dfcb2905720efa5aec62f0fbd0c8e1918b288e93043c3a443bf87920efa419c837106506ee30186890c9906ce0d981bb09c91d263608748910728f444147678ece368c6d74b4796562b0430c4b3b964e2b040dc41a58c9206943234a658022005c1b8829907ca0df2477c6350c6e0ce23c2cccd194e0b123c0c87b11be29442e589068dd32c841b883e90c7e1ba22e8c5d11659119e23387848853119c3c043dd87ba10a21e7c3cf1ae90bfe17f8d768f0b29943c245c194ca3d1a21fc5c11dae3bc2215c42b11de10fc7364a69885639a2529c42b1ccd17062e08a68889b3bd422647ff8ffe2c9a4b2c965165929060978b3a8b9f173c59646db95861b6a4bfc2c9062a25fa4a9c95d168d0e861d08b2c9283149c4a040758ada254a039c07500e5151656d854514a52446438891082af055c52049818fd226025adc7e90ffe0534113491b90f2246a467c3e5119d121e31788050d1a121a410c56510411eb648187ac8f671e3c2ff87b2946f1e4459346dd965a14dc36e49bf80ae26fa339ca371649182e0e983210e8d00264b5800888e3101418e829d0ce5033659680b3019a11c22fbc78f0c1617dc3d946ad8d5e1ab25accb210122036a4e0c30d13812d5e56d8ab09317290c4c54b53908228ec4584b51882e106413c4b4f8f222aa25a6c27b04f12d1e3038b46969316e445b4b4790822b3c48c46b78d6e1c125a2cb270c0e2d0e3fb869a96833bcc2264b3f933213ca59dcb3b16552cf64c18abf15612cee40386bd0e652cd635c86b293af26344eb4b3392ae1c8a566c25109511c265668708966307544aa4b2f8f961f3c208827881fb03f45954b23908220ca06ecb2101b62d4406e475d8eba1e024dfc143137d2c7e30b8b2c963b109c21c85db1266354a58dcedb163329a477785c081df338c67080ef14322c8233dcb2b1e6e3d047ae87970eae166433d85af0eb2280e50186a895932b243844b178b3e171c596479f9d062e5c74244478f3e111a58acb3709c206b40ce4b138c2e3d5c79c8f408acf159c5944b118e1a26445124b0f90e629145174b0d830a2d3c0c14b0b9642094406d43a194b20e820a4c149029a09e207ec6bf147a186207cc47d01f203f430e40c981920a92584cdab1b8100c601885d28d331a645924b078be2154459b4b0588de030423b4a0596562b045024621862214e430d45b18b620cc224cc5410c41124e7b18f6509261262581cdb70af236e2580c23502fd2a362628a8c95f7026438e49419586250257aca651e892bc65c3835e95df2cb4273846e95db2cb4273847695d7123c4ef8b2c95d30a245724ae787062e2c1c04ae586c62d5c1ae4ae385120a924a0cae3051625045954ae387ae0d8a570c09d07052b763f486070c8d2b463c88ac315652a5e54b8b24873b000c1ce82a4958f2b0c382485390a61cd2562c051146d2ade5608ab295472c940cf8b5103412a7e5218a30953b28ec4de407380e6043254bc0511527096c0cc4a9192f62a3656d8ab2950725ec5414a8b806e00d40c047eb822a06021b5c7e70fd605fa11dc36b00c2035208ac11504762caa543ca79068e18fc1524a8395b6161c5594a7f8dbe3a3253ec5370a8e2aba53dc841147622e44268253054d29e659080e30126036a53bc09d06f9188e344862294eb2b04266828b1655021e0be808702fd039e07380e9166d29ce187829d04fd29c606782a48b1f026c2c74a6f9e9e1e1c3ab859911e23d6c7b686a90eb216bc580867a939f00f437dc14d02f916d631b86fb0b9616d24a9c5650f6d)) (q (ReplayFast.packedGroup 6 0x33ae118822e995b32b45944ce999621d4a123ce831d0a23b41234ce78ffe15f20bbc1770c8d0dfe151837e998b35045928d551266331253fca7f18cd270673b8cd08bfb25742fe891917422702672cb6f1035337e57f852b130621cc4e846278c4e32f266ec30d058e1d0261cc0431871336e18682c7070d090e130824299b303ec07c4cd79dbe1d745a08af514dd273e26989ce99ab37641fc4cd3965215b4603c3e906e21b1a064cf630b1a3d9201dc03b01912fde6b88c62945b28a45fb8a24819f291426980cf14590df61b88c06864f0c9c1be4cd19d1a319a665cac30f2a2aa2664c04316010e6612d8398998f2c8449880e50c69331634a85da9987011402188b099833ac47624cbf81820a9265eca2b17b628ba65dca3b12f2325c5ed8a2a992321cc6484cb782421bba65acc951ec932ce2ed8d988adf2c846668a190add32c62ed86c2995f0c342728656995b0fa43634cab8de216ba654ce651ced329e18683bc994b3a346338eb0994721046024ca192ee09e264ecebd1d6e327232bc38707060a4c32b4c9f9baa0f72538c387175e29c2371ccb91642333450c86e2993b3b243be87a90eba2d043c38af51eb6326e7b686a913d5326604e86f485330a6413d4c9792f227422e6c5cd0b4921be04c80d48eff21bc3bf4c9589361274152466392f2198a649c5b9116532464bc8c9114b22f6c4e84c9194b2198a2bbc5771651323e7b18c471ec932367598ec50b923b6a5e5cbcb04f1322e11e817e8c6b024c06e43318c6a0a7c2e58330953f263457f8a9e9913263c4884a9f8dfa2a7a63fc841147631fa642cc8516551ace35a86cb0d65321e0ec87da86170c2c26c4c85959e20fa308c6110f65320e595884114762b3c30c4c81931a2bfc56d8ad098ff1af44da4c7d8eaa1d7a63dc83510a52d3e5618b4e98f3187c62a4c779b6e08146dc4a9f90e62a7a5acc2a90bf1114638d84510a4e2d6263ac7b9167120e604f886082ef05dc325419383260352173cacf05cd1eae41c87aa98e7125c4f54c71840a0a924b7ca3b10e628c2383c96f0e0d31be15787d6873b3b4476983a3073a1852121c243171531b62a38537156124861f4892098d7257459386070afa16e40f288a3185e20ec5c582411231129618684a498d3181c4ae89b30fe6236c4514ba3931a181c4ae89111745316662c82a69853027c3334ba3972616cc2be8b250ffe27ca5cfcc690ebd259e25f89669717234c5dc88d6970f172c40b424791ce0a9a113c231048e089a484c231121123c62e484468eb32cb47a68f57173d17ae3ac85ae88c3118459443699852329c65c8b21199a28641b443f58bd617041fa88f117452c766148ca7163919ee2f5867a94df17ac53749f18bd627c2376cb870bd61bb24fdcc29194e27ea3bfc5eb0efd1d7e5c3875e85b7329c61482da8eeb2e1c3ba45c3970e170a16ecca705b919a65c38ca718522e2c33443d19852329c1e84c69994e30a41b446e3994e30a4371459d994e30a42ce46a7994e1a9a2e6cca718521732535cca7185229aa21ccca7185210e2162cca70589176e61485da8adf30a4653856e8ecb30a43b2400b9852002c6c58da08b3317ac2cc45af8bd616ba633cb871d4531966148d8898c730a46c34c61970e3a9262fc09103d931762d68a3098b725742df864698b3212c4078bb911a5175e2eb868098af12fc4834c5592da172c4664c538b72179a32cc8550e5d136632c84d90afd314631786230ca1313e29387048e3f044438f4c4d807a2eea5acc1150e09092e12580eb16b111861f485ba881f30a45c38ca7081e1d7c3b1846093d717ac3ad89ea9897266c4c689a5165931264858624988f163415789cc988b29140bf4c438b1a141a577c54115dd310635c8b468ea31d441ee4c3f948a289a61ecac1169d30ee02f81989873134c0be4c379476260c5134c35822205f2619c29d070100ae01580370ba50fce1f9841a9863049c0fa493b930627423cfc2351476291459587f112751d8e3cf8e6e8e9730a46c487628dc336c4370405996420fb4128882700b209e4485874a985f2c9c46d88e1097e1804451cc2b0c9d06ce57f898d155d06c60d881b3058d193e3258bb30c9d1e8e594862f11460ee20f4c20d03d1160e3d187010c8e05dc2c14c2d828e2c92615c7050b061cea3edc1110fb530a66be81d71afd28ce6d18daf1465309e07a80d6984b0fa45904c238ada15945584c2195ea3d6a60fc7530b4901fe04d831300fd30763cd844696c3212c4694385870a2d841c34c1b8516112a60ccdb7040236e260bc141046a27ca60ac2510451304e128814f046a158c1174b9596520ef45ca87249823044c0c04c0f8c3e241a606c5390ddd109e6538b21199a286421343fd994e0ff25d4cd991b562ea2605ca531cf5302643c887b053d301e13c837d81360df2602cb2b14761c2a1fec3fd058a28646674c038b222efa359c70d0d65054e0a9814b06511bee01c86fa97ff2cac15282890a0129de2a08a7695c72b8c2728bff054930061c880930e812ffe30e82b497eb02bc4684bef87ba37046ea430f861e09e2045c08b05490dfe1bf837c9733184c5f5437f97320dfa5eccbd9154d2fb619b8b1897d713944e1838301260a925f4cb2b0226120c2254be782221c825f2c35b00d60d8a092c1250e990f765c583dc8b4b) (ReplayFast.packedGroup 6 0xda618f85651959099e19c81ba844f266c20181ba83c7074c52d4105832215040828b2516520ecc0c88b2509ee39bc36f8d4114da0bfc3a58c651b1e366c3b38dcd069e0c146318d970dc237641fc842b0ee62c9c3788b29020a05045af8cb907fa33143588873049e13d449984df1aaa2b0c4da895d0c0e3e8475e852b1eea286477381e307d20f6c666859d1b8637541ee8a691cf63a446308775045208944c081d7046e15f44728c6b03ca1cec5838da30b7216cc315861504ce0da41e883390eee1d7c7328aa91cee2be4746824118ce2e2c75b8c8d138a3b2458c83ae83c721cc5938b25165205045af824f158626d44ae86070a8208a411282271302075c11b857d11ca31ac39d85b30c56099c19c81e319b50ece590809d07d2305437a8b62875f1ea45a083f483c72aa41518af909b22e2a082c1910a822c945948b670a562c9c3788191164a2ca42b68ad11656155c27b8e6f0dbe350453682ff0e9631946c78d9b0ece37341a7830518c6365c3708dd907f210ac3b9824f0282137c6aa81050a823e847ba8ee70ade075c0e981d1041e33dc4cd898d0c0a3d3c0f183af07d20f6c3c28b07198a1ac46e08dd51b461d4a1d7c98d16562c942a0899b0c0a21cc2958a5b05520ce45088661075e0ecc013874116b6174a1d7cb2b0a82181427b84df020a00cc58e82a308b62e2c12288e3097e034c15882a503f601c40368b370e820ebc1ff456f94322c9c594856d15a2350453682ff0e9631946c78d9b0ece37341a786e11bb20fe42158773049e05044998fa11eea08b411a8cb91b4620a42b786e3199a370c5358dd50b4a0f747328a690d0e39dc6308e8d0eea319c2f08f4f131a2e8a5b3cb21013a0fa437a882916c7074c0e88a5a8ea70f743618a690ea639ec2d28e911cca318473b877519a217825adc0710fad078e592809503c61f5c09e881b0ba600a41524b1d861a0ef419f838695a32cfc4c189d119963022555cb251aaa24cc2074a7b96520c344dbc3c907790fd623383f4936b2bcc51f87fd09c5229e11a81410c0a24c23f9ca1f12ed1cfe14b873e8fb7188c332864c8e371ddc7648cd68de32ca42b28b250282162207acce301ea3382376c98313a116be278847b0b321bc421a85af066517865958f390b3e3272227c3db166d0916595871b16ce113a0c8cb27165a09140c8898d037506460c88b2910422c9228ec2a3056212fc46944f389a21474279457b84ae08ba279c3d3047e15ea1dfc13f0fb50916596898d164e2ca40c88245046a08940a08b24848b33dc60b8b2483230644596852b048a1f7431987d90c62130a122cb2d131a2c9c0c8895d0fd2181c3238b290a5606ec18f824516420fa44398cbd114e14e404e83bf0705130e2f086f2877f2b0c5d08918848b2c9c596895d0e022c9c3f4895d15862bfc56882bd0bb228d44398cbc83772bfc5a74191965a26340dd8b2716522cb429581910376350453682ff0e9631946c78d9b0ece32e41fe8b6318c6365c370876b1b9a37641fc842b164e181c4ae8b291e9a2cb475e852b1eea2e8c26181d7158607545bf81d303a23e845558aa91b462b4c56b8af31b5621cc53d8e6f0dbe322412287730cca09045c589b71eca0efc79c86ed0b7215f44c08b24898714ac5938b2d174608a41278b2483232c841f487f307d215b42b28cf70de6332c279815f0322302426188350e6a02742a3837e8fe71fcc0eb8ac303aa027455588270a8e0c3467c47f3982a2c82376cee7160637046ea83dd14d239ec7488c610eea1bb473b8e631cb6287c1e4857684832c9c26c87f30e7506ee596898d164e2ca463f8ee71a8229b417f874b18ca363c6cd876719720ff45b18c631b2e1b843b58dcd1bb20fe42158b2712ba2ca47a68b2d1d7a14ac7ba89b31746368c6d58cfb03ae07545bf81d303a23e845618aab15522b4c56b854710e6090409a81bb0cc22c0c2d98dc1061a37541ee8a6914f639bc36f8c8918d239ec3b9829f17163a4415189b718c21d147b28775163a1b0c3a985a51cca39dc4da86ec84832c9c5618d8f19720ff45b18c631b2e36ac5d1895d13663b9c6a08a6d05fe1d2c6328d9b0ece1b843b58dd907f210ac3038ebd1eea171c1208f3916b60f9448783b896b739bc63586df048a1dcc5818dc11baa0f745348e7b1d2231843ba86ed1cee398c7328e5b0b4a1d4c3618b1d16b6334a67dc52b16522c9c5968ba30452093c5924c7f96420fa463f81d719ee2b0c04e81d5104e2aac2a3830d19f131fe5908b27165a14ac63f8c1499f30fa43a285810156009c4854cf78ada15945618aa898ff2c841f486070ada15943798ccb09e630b46048ac30b16308c51f8a3504a202745698ad7045a2c2c3ff85ef0c9d29ee1f2890f077126d679c83bf9476210435c89b484832b0c4ae8953100e0c3463f82a7135629ec1208253077e2e2a432c3e510ca16ea5d1c56d0aca1bcc6168ac317462aa267ac9af0c9d0e661cc8b2099d333a42d246799ec63d942e3849d093619e20c2c81b030a045430c4243965a212c121872e848b212c5c58253048a2462638c20118e12c7665c8d411642333450c8b1c990f04fc6434cf387d20ef2678c3e915c133be04e825b01a9326e24d871a93e336dc6dc8b03040a080437247979eb627c43cb8f411e72185c64d4c8b8352322a676c5c11eb5)))) (q (q (ReplayFast.packedGroup 6 0x6d203ec0a300fa07b2686c11b0ddd342e2a3809d0c7d342625c84b71a0f2ca41e6830d076d34164398a5919fd340e1c180af119934060d580550bc930464858bbe8fdf13943f08c10857b1fbc55d82bc99ff21544b688cc98772c945b5824f1876233267ecb2d102617d24a1c4d1128533ee2ab855f166d33e618b8b9099af21cc52284c91785334e5938ac10e71332e128890b04511e8e59482cd0f4515d62ba8ab2998f25742de8644993b2afc64e46c5824e1b1264ec7af1551022604487209563095464e454595522ac40eb8544998b02640f545918b222aa214cc31d053132de2e1877687e72dbc0d0425d84ba0fca591c95d16452d763c88ac318fd161633e8bc90b09166e4ae85bd0b352bb63f68b5c89832cb40938aec896b056c2b484c0836b06d4152448d84b612d2244c48d09122cda65ac25b09fd32ae0ec810c814301f40508aa2993b04a40cc453192662fda1f9c53107e5322629b812703d5293629b8a4c96132c2464f49478d5a251c45e41919d7a32343d48b19089a0642643cb2100ba0e62467c8e1119d31764398a3b12f23172488c993122131fe5568bfb15512a1e590825b013a0fa45434c799b820fe2261c5ad09851d2e57f899713321d2a564ca531591110e57a8e7b088531d602f854e90732c8412b883898d716e4345864895bb18cc56e4c6591fe23f42d68c64878f0f1c1ed8b9498d315fc5c54c678b721922632caa115361bca00dc01b003200744984c639d221dd2376c8730dd923c633488f098c322b45174c5f90361fac5cb42c98ad22ca214cc2c90531077e0ef8228989b39bc36f8c7c982b2ca43d88460982725742d9859a980720e413c4bcf86e22bea5e0c4a70ea92ea61f48b9495c30ac425f443581321d02199c435066515ee31e857a884310845934875863e2b8232cc87110ea19625d1cda305b52e863f482fa970f0a8c42a874496ef12fc62c4ae187d22b825b6cafb0f612d9e25f880f0b8a135a5b1cc8d08991f963f2864a96b7053c5af4b4b94d239ea221ce910885108630387e903c90c962118421064a2bea49fcce30bde3382301c603127e2462570c53915c1196614f88090d72186219fc53903b232da197c32f067e0e0a22fcb2d15b61962212c42508bd2c763f58704960f026c1c143278a720c9a56ec95d0b662b72577c9b306551eae4c287aa8af708d40a0857a95a30b1434a4ac99cf62a7e74888f291db0c5c3aac3c9076d13c604b871c88f73d0c7ab8f6f0d5213c4212847b08bd08ae0a0822a87ff33441ff88ed0eaa2c0c60f447b995611ec7b48f6b0b3e3cdc3d04a6b9cb624f2520c84f0b4926467658ede92ff014430e495f87d2255e04e80dc927b1aac36f8cd090cb081462f45bb96520f942dd43d787ae24f23c6cb2917022192359c9910f1a1aca3b5c8750c5a2e1a215c76b08550d3e1a7842a8edb1dac3b64599869e1db221ac599086910962cc84248eeb31843ba491b98c23ada479cc611d690f3e1e78c6485ff0bfc63243f99bb60fe245ecd7318c521be0eb8c0290c32b9c5e047098e122ca21eec3dd165120e64378b20894b129459447fd94b22a7a3d5c8f70f551ece0ea8c128f3f2bbc596478596ee2ca23a4c1090e911dfe0998a408ebf10040a284c913490b5643b82d486d30da459444138826321a279c55309e51a764ab869c84fb09f45e745b5880a25fa03cc8750b6901ce03c807282af055c59245a591fa246a243c48716410d161a285a48ea7126c3eb474b8b5a30245144709862e0f3443146f191e61c8a06ac90710da017c05780d48d0f0b0c343419396420fa404e81930dea1f8a173c2e7164d064e59083e91642096c04e819318191b8e4af8ac88d6329ac2d2468782863132315ccb51ec507ce0f5806303e5189e6e087508497092c59045ff9b462ea21eec31706e50b6e16d83dc8bfb2cac51d88410c31178642a8c788bb7054414f45af9b6e36e432a8c748b071e1c3bf425392ba28fc129456f8bb61ac21a2cd8f14d5094e3fe8708844f2e4c5d641058aca04120c8caf51e823d6c7ab8f6d1ed21aa42d7410583aa3052073cb29061a0644082825319be2cac59381bb131a26644cb899b0f222b0c48f8aff044e2ca42958b2509be13d430288730ade0a8c22d824501ce13dc4398b270a562e2c2c185ff068a1fa40f240e796420fa45908b2b046a050412b8cc714f2182409e879f09a2034c51480e70b5a1f6441c80dc8b3b086410f81ea8b0721cc2d68331113a13e22b7c191164a094c0828cdf1656089c2b78191020a094c66f8b2516da089c59381bb131a266c59587911586247c2fa8483114e086410f86d68adf2c9c0dd898d164e1e44561891f133617d424188a70c4a2dfc04a8bd300e22842221cc61117a2d02165c2cb089910f621e844309b3060c5a5818087eb1ffc40d4305860a318a129cb2907ea13640c8810516560c7c129853503aa1f2a26cc56516510ffe7478c6687eb337c08243458f6617dc04f84bf068a2f021e8c685097d0ece51d870d0e1e302431342538a56266c2018b2b147621cc65e4227965204140c88b270a56181c3f4895d04a62ca418f8b270322041466f8b2b044e15942908b3084a706ec5618791123e2984382873b0c8e160c2d9830d10760ce448c88610bfa2e84129809f10e62f021d7c24f05f607b410381fd166d) (q (ReplayFast.packedGroup 6 0x35a232cc6591655071e0e38b2a85b710e416d43318b5a0cc221cc4391a25315621c8d2c826304bc0984c158ac630525e7c00d179d178608485e090f7042443d4c539a762caa61dcadb1a15306e65a8b2494bb3404592497d9a422c924b0c97d1a6d0af64b082bc878f0f1c59440cf8996033a47bc8f718f5107e47c8c8083b3107c0ec8a5c97e72abc5f98aa887b308fc1ec45858b0a2c8244cc2cf1131244647e8910936b2af44da461191f6184207fc96301fd0e8e1d18ed0889f113c66d48ed9652158416088ec8bc7043c0958adb0bc52ffe00e801901452ef644f8e5a974b2c940a089f896d709540f546c98a4e1b245d28c1a8fcb1a343f2481d949e20725adcc99164113f62958a59165a150427e495792ae2c82579c7d709b12aee590825b108925be52c896e956b2cb42a086049503296462e4a7d964a01440d1803701c124ae29f852f16dd21ae2728384908b2c8404e8b648bb7260c61e45d5965625ec56084ee8b6f0ac42f4450f95762ad2045c1a11a7e022a20bc56916b50eae7ba83ab16520b342b4841689d33d347a187591eae3dbc639441796520f942db43ab964a2ca45f983231eea21cc43583ab0ad2093c28784e9171a017c2ea88451332176c7ba815b0ad2228402b890b044a105c4d281708bb71d7c0d78b2716561e4c51d8ac10d72093438885db1352083434245db964e2c8431189810bb521167ba83230756240c4828b29164a21cc5f9886b049e143c2ea856909d2056c14f82a9108a22844858225082e26940b848459206241414f8f7510e62c843b58a1512563152342cbbd19a5179e47085e68bb72c9c5608b3b1a3e12fc62945d59eea056c2b482d105a63042274cf75164a0eac0ad8b290ad213a416882d3182113a65938f7506462ca42b483b71eea0c8c5f98b2d131a0e8452c845f039e21cc594856916d621b425f860112062414592886b10aa056c61d84e90ab613b4127850f1abe0aec2ea8a9915e62be454082408bab25bc59585231929156e0e285da8a1f3dd4592815b0ad206840d184b309ce017c5b58b2d10aa13a21d5cbf31aa223e4482832312062c9c1d5450d80be13fa1d5c7910b5a2bfc592886b10e62ca47ba81451aa61754273824f07563dd4592814509fe017c27385ad15fe21ac2ad8527130625bc2848aaf14b2143428781f31609156e5958b8f10f60ce21d5c3ab130628ec4b78ac114b22abc53e8d31082a255436e81db160a0194029875f055e0d7c1ae8963051a211434289bc87573dd4592814509fe017c0d381ab10e62ca459584c908022ffc15783ab14b2241c25f86b310f60a7a1d5cb2503563dd459584c9034e10045ff81a90a821004273847700ca014c2d0847d0ab61d7c1d5841a8bab2c942d6886b165a263452c83a108be215452c8f75164a05144398b29049e17541e68d588bab1fa40e78f7515fe21cc4c68a591462215459281450f222ca46b08a630382358c4398f75096612c42d1876110da227425f86010baa1cda6b1c63700be241c2a784bf12d6180426e4d6194b221cc7ba85691aae21b44838b6b00be12cc0cc4d5f87960f0c5b7405380d2014c0f6406580e201940f6447d87960f0c23e4c959656215452c8b2503563dd40a2887310da233425f805f055e06643eb8c95095e356e14482449ab32e5405788cd00be066425984b1076d355e44e84bf112e06926a9cf75164a051443588731aa63dd4592814509ce27e26a9cb2d10aa093c0d081a3096612c402f8b6b09d121ae7ba8129024e0f1450783a0838f32540e382a487473b4c1d1886a8c1f2c8431182a70c1e19f2449cb290ad2224a6a8cf750646281a6a7c79115822aba6a6c61d08a1352e2d1885e9a9301540ce4cd9964a095c34b40f981f2336407b861c9a8f017c46a435b879a020c1ad4d4582d215ca42fc4bf10e6324c42f4b7d976622d243dc87b0b5a2df22f0ca590bc12d262718b489a872ca41f683bc9a7f0684016819897f32fe45144ab19562066e5b8819a9a7b0e441af403b97ca00ec1b14b4386c20cd45a18b2697832f045944d3b8d7e2b0438849178dfa245a3bececb0efa1d743c38757066617ac3548f6d1eb62bd45a088bf8b923b7a05dcb2107d20c7c128874510ea02741a380bb00f701ec15248bb917e22ea69cc7bf054934de41b88529a6b0a8c42a83809a670f54292828b06c534c62b08b289a5f1bac7544d2d9a26327a55bc791156d34ae19a835a81af00d401480d6958f2b1c5934d29964a1f5c152811d1545349e3eb81a09a4b017c4664d238d7e2d1a578c06915e10f5e3f083d69a43069c08d81a097cf2f9c5954d1f837207a415343d987b2250a5fccbf9144d346e3ff82350c8d01ae0358053070501be037806107050fce592814107e52bc60388af11a35347600f8019012613941c14d1b80e201a41ae4d19815e1c9268bc54107110cc630f83309a2b0f941508bae9947328c5954d1387fa1abc6ae8bf70bfd1e7e596829d082e1e7a688c29d14ed06d635481b48f1f16f452587308d071e3c3414b05964a068458287d68c0725743014d0f835600fc0c244439eda294c2218f5a989b22743244b49935e19224f5cb2107d21ec404c80dc8c6b23845a44131826216e462840e39642038c31a46b19b461ac21f7c3ef07be2dba0dece5b189906d657f89ea8147359c6b48b25037a) (ReplayFast.packedGroup 6 0x68264dc5d50d12325226dc5c509b529360938d3f149a3224031811c808301040d5817e9933049c64481eb0a8e2a9a64ac7e9178932066408b2482df05bc46b4c8189ee066263dcb270f2219ba61fc96d10d92f360d789f88947266c2518c3e8e2b017c29581988e171c2c5e6871495bf1afc3984a579b1e2e8a33fc67f16411c1e56f880d14ae1c1a586cb6f161930f630f8bb2984f0f946574c2592ba26d42ec87008a13151c2844c0d811607d2576c6fd15d922462698890979f30643728b0291231fc43f084e50082206a262c4c5053e214439a889117152f16300864e96af2c840288c2696ab2c940d5881b0052174a25dc52109752d16387876a9063266419c858710612cce4fd8b27093e0ce24fdc5270a422fca4a3c521062214e428c4751964a06ac6a446c385161b4214cc283053117fe186881885b7131447340a393f6363c36183fd128e17fc593875105b631dc581800501452c8e2d98b529597049c2e841cd851a0a2c38541c98392073254eca9d16552aa608982a495332cac1448c9a94cf021469e4a5b854a1f5c01f8b0094932f8c45941cd839a19ba1ebc3d702fd26fe0908c0c92af047c23b43ff9cee33441ff8e84901331dc4044263919a098c46a494d8a82296a48ecb250fc21f6247bc61d0b1a301229ac0af172911e659682a50c0a0a5c5958479157e260c2c68ca2897714d425d48c194b22cb4592829d09f922de04d86c48f970c5c3e54883916e23f447f898310e6220c54c8b44916f22dc5908b4511fa23fc5c98793055217e2416c82d0fee181c5e28cc6916f0b24594832307d232b42c0887716452026581800318320a923eec98f11ed1f6659281a116aa068a030c06100da07b2314c9830c5117a62f480030745040659483e914f5034e5938ac30c0e1cea052c0a501a6040459b47d5929a2cca3e2c297071a0e0208ec08b023a0a923d7c3cd073d1c7e595828909021142374c311155118ee47e8c9c89c72c9c17d830b159629242714639964202645b246338f5e18a65608bf2811b0204046871c8c37184c51145ef85a626fa2b1c2c10969060e5b78182892b292c5ab43f787ee1572194c33505f505865f188b6821b043459687dd02c2087c0ea81d103a62c9c59487b10ebe2cac194898318790ca610f83230c5e12545904161821a2cb43178829164104363ea87c502c2158c0ea8b290bde21dc16982c1021a0ca430d86310c661f643ee880912dd186e59585390c350f7e1ef83c3172904363188633164e0ab4211810d0826298c08a8b2b106e202456081b90efe1c1425f86390c7622da2f7c1610ac618bc2308b2089b7238426b420b96520b342dd4161931a05843178b2082c330941278b29029e082c117816103a61ec41f483b8841718bc1088231046e3094593820b16521f543e287dd07d202744608b5b12ae209c02f85ef013a18bc59483e916b6093c4228211046208dc1058b2b0faa1f740a780010bc62144186836707861c7c03d8c7b02521ba40098bcf067a0e0c29f852f1abe2cdc26d81a08bdf298c156837106ce160443b8b6d066a0cf464a83c717e6239c55e8ab9124e247449684d7119a237c53385ef061613743148c80992b0ab41f48b5b06e22db44ab80d1013a093c422871f00f60cf41c183c70a7e14bc63d8b370252136c1f94c818d6a12fa63dca590e510ade05982b680f7151c61d8d1d00f51c7e59584c90a8210045cc46e984f2103438f420b8416309463d8323029e093c11784950c5e2c82105cc7b064625ec59487d50fba082c1088b270c5e2b045908aaf17e6151c3778d0d07d202740398b0b16b601bc3744c7b92f61f7461e8b26892b2ca40e881d30f620fa42c04207892a081c2824187834e044c0c34c258ad22ca2285c5270a162aba480c8e112012f76616852b14b92f2e592814304b6015c37b445f965a296422f4bb3931a29645124109821e04244f1c98d14b2278a5cbc46903312d5e6918b2a91cf2b6c5ab8bdd154d0ffe66883ff11ce3a0a5c4cb190b923b6a5bec41b0c0212fa3d5c87d0f552d36595840314472cac152861d1ab52856616881b0fc22c924fbc06f0549245e57f8339122d25c64cb83390b9621ea222ca670889230e59584c90c2521a64be84e48b5717ec327444592e216aa21ecb2509ce27da20dcb7d11710f1e151885507090d9e3178c2517290d061f3841a806700cc1868b28806700cc37e8b25185a13240c58b2906822ca418683cd126e00cc37e84c9185a2c94293852317121494593879106ce2ca41f38b9486cf0f1c5b784d9022a044c1cf82a5066a020c5cb8bca86830f344e442398a72195a0c5c113034e1362019cb29079a0c3437e84c91416288c6168b250356006c26c8d09022200cc37e8c2d09922c940d58b29061a0f34593801b047a08fc01f8a1b142a288c5ed8527087a1e444008c5f066a062c2d085ad047221a405783e507ce235c16388e309b6230a019cbb300660f9c5ca4033822208f411f8b29061a132416384db088a020c1a087b110d200cc1b38b4c97670f3450e836301060a0c3d88881806609e2222c3cd14aa220414684451186238c45c8bb311692f2e264818302fe10cc08880390f622f2a639ca47169d31762c38640934b05144d247ed8b7a1fb432842f5815e0bd42a74b7b9a62186a1e7c3cf1ace0bfc5368d4116f6))) (q (q (ReplayFast.packedGroup 6 0x23ec2f945558bae2c82137c6a304dd039629580e486430c8457d43d587aa15522bdcafd0e0d128e43c87dc88f3042c2f043fb821e21ea17ac52b05e90dde0978d0083bf0c146aa83cf03bd0d465238cf6866315b4594432795fe176a156c3e919dd07f63b381fc850f33541a741fd94f20d3a0f7c99b13060a1a0efcd9d1465052e43f814a83bb0b14357418795fe260c36a414b8b961d220a1c12707f5041663b8bff0f062f3a037c4d3030d011659280451642052c0378d31020a2ca41f4832306ee2e5416882d3164e15ec31e8add148e0ab41a88b6c820b077c45081dd182901be0228b291642041459288fd11fe2a6c0a18a9b11fa23fc037887313c501be5508a9b11fa23fc2d68671147601ba0a1c541165a21cc4f1406f965a2cac2018045029623e45948b2107d20c8c632852b08ea07bc14e814300de11e20f7cb2d1656100c23a8b2107d22ebc23c81410d2d050e59083e90d2e014409f81431805052e0228251164101160a58045165a100c59586ef11fa23fc2d68aa11536105451d867082972c9412780450dde07540a0896709461b72022c6ef03fa2a8454d88f911fe23f419181ef148e2c9c3878c3d066234c4105870f187a187c698870f14b228c452285cb15ba25bc44e8235008a2cac5c584d7054602bc193814b186a2e12251c52b18c907be59388ff15362a94377811b11fa16b429c86b303fa2a845948bf103de2ca44108b2483df181c4ae89b50aca1fa457581310fca1c0443981d5104a316c4068b2502823014347862304ee034c59c80050f8607bc4a3809509461f5c58e46ef9652159459281410b111b9652c8c968247048c3a646b792ba16cc68d45f9964e181c56341fd91fe23f435b8a47055217e435b8a47164207f459481050f662b7459341fd96522c840828aa115361f4207cc1fd01f209aa2c7ce6f1cee29fa2a9c31f1661152e43e885282a72c9412a81291561052e594814b02a62e1208dc11b0c5e2c82041cb29063e1e140ed80828a0b2ca42a983cb0e4911a607780f50dca1a4a1ccc3371631058625f816112b50d9e1c68ae8864b2ca41f486cc82372c941928d31013a14e408d8b2908c20c7c1f4850510ee0b040ed8b950dde07bc4df896316da0cd45bd8a37069a2cac5938519178e2e5c56084690e0a07a43e0899d12b50c965928a5915fe263429c811b16520fa4282882b10e62c443178a6316b600043f14193964201741cc411b95b618bc5908b2910ea18c45478bfb0a8e152c1928a5910e628944f18001164a1f84616811b03262a8a192cb29063e18bc5908d3106ce118419e833b05a6076c19285188a972b6c3178b21165221d427282511089023e59483e50a96163c48740818102023c18c81d30e39259e592824f03aa056c689419b964a13dc093883d04b601740cd43379d7a0cda2eacb2b158225ec2ea82a717c61dfa0b7c16f119906962de81a4919724cc59246219a621882255c4ab0c05024e57e8af7061501be590809300de03721b9cb2516de05145514013802600342538372907b2c9402e84f7152520e65b98c0881071ec404187468c6b257431a472b949622221d3c83d07261caa0abc877059a2c9425f84d700be0e9c4658b6716420fa40ab88390f610e9e43b82cd097e296446b415790ee0b3425f84d700be259c0ab43a5874e0e945b74483815e0ef208fcb2d023e120c23941259216049413c464d93621932689cb25165a139c36e46f18eb6125c2f5856b884a15ac1994277949e28d451840db96420fa406d4275803e00641e4839e84e313941528815070d09be13a827104de09dc43386f09a0304dc5d5466b964e1fdc3354a2d8a56139c51644f1921613c2675c19b033101c6038806906c12d664cb8b5891630a344584b59867226645ac4c4b828a312c2648983165533162a38cc4863b0fa418e85808a0705042814c41930619c253cca3319a925fe59281411a01177e51d88370bbd258643c896092d31a3c4b4867c85f3258c43140e580be0be42a740df9642120424180e507d2037c53c897e8493092467541f19366326a031c09500c607c25dacd0116491f6e2d987da919323245e14b7398822caa2dbc5b707451b765928b2d0dba2dcc0608a4c8ee3368c6d54555846e155426a8bb48edf1dbc3b887631cf51a561fe86949763049c6404ba987d22ca24adc4bf1926256a549cb25024e2a4a4edcb2b107a276c3854a498c6a23842dc8a48970b2ca43d883b4969b35745fb470b8e162caa4efc2c715c9259669f89650341205614b8b848ab30084011801d165614845a6422b83aa08aa282c31f170d09762ac825c89132cdc28289df09122cb2226c387070202bc40a41919d7a3aa47588ecb117e10a419b844d15ea1e240c8498b97522ca21bbc56906ed1eee59083e917611ed62de898a841b2cac35e820d0f761ed43de8710938339bc36f89c080c7018c038838287c30f841c583849a172bfc6854d0d8b5a302461b486b861a21aa685c5ad18792e863038650972f2c9c3c88ba08e5b188c64a446588ca2e5a234c99b025211a43964abf96562afc6514c05965625e440382a7107a3012684c5470a722aba680c11b034e1f6266dc0050046007418683c9050a2f5c3698b27066a149c3f481e50c46193a663c09503d62c9c2a385391a9d32d64398b66995f04540bd4c9d835e) (ReplayFast.packedGroup 6 0x21841518851051a026c2d6827b04a616aa171caff12f209540ce852b09621f3437942538ff209e20edc7e919760ecc2ea888b0ca1054e05c814104aa017c596812709fe337c0cc413995822a0a098cb2900be209a05cc7cd165202e43ea8b2b02fa2bfc2b481db131a2964379407796520f9418683cd126e0a9401f8076818b2964439898d04aa1bdc27f84b102a6067439481ab0a8e2b4c6138c6880671bf466b8873131a051c4da830d0fd200cc1e68937103e1f944ac88dd0e460e4c4dc89ad017a02fc0bd8931022a313c40c40b98faa19b433a865b17922014406817d15fe2ca43f4805f0c0e094c4ae84610e0204c43f681390b7e224c05c8b290aca05f205ccb5d14a6295c4c68b7911fa1c3411a856902f6130c5228a4f17f21f94442869c80ef1f5c1528931033a031405c807705c60ef2449c255165a049c43f852b09ce25ba033c01900ce0e7a3eacb2900be209a0a1cb2d0a82050a34eca570d3a1f5435982a6882311742294277824e13dc43f417d82fa095402f87cd13062bfc51d8671027e224a0becb2b0f9a26d457f84110b9621cc0be8bc90cb619d4402880d1652076c4c68a59176609dc4a388fb0cf61f9464a85ab11ba32d45c586b312e9076e12a805f15fe050437b865b17920c3459681270a822e342e9871503561bcc4cd89710c0a16ac0ed82a4904f2c841f4809d104d104612a8b2900be2c841f489228533104414c44e3828e05145d9417d8fd2181c45f8a5b101a2f2432d895d08c2193c3f681390b7e05f430388411476257443984e3012622e20becb2b02fa2084594417d95fe2de44c68a57028208d40be8873148a132445a40938fd2024c17d44e3894a3242049c09309c5296e02f8b2916420fa404e8826917f095402f8b2d117e19b4093887f0a56139c4b7c87315fe199c4b887cd144922fe02f825516522c841f4892291272cb427f81448efb1c1c4b7467b96520c3444946518bf61942230c95d08c118ce53583999f423aa47588ecb117e1df45a08f3908ce19ec31983989127224c312807f03a21ec252bca4716b91d56594830d0ea9294e47f8b5c949b363c658480f93fe203a3e9c2c107921f4a0b2ca591621058e0b2816308c11a7e34f8c948f1f1afc3c74a3782ca319a50ac6bd0e6527864bd8d4e911b02fc44685a0937f0254102806101692236645823f058d17564468c60826f04dc2ea446d8e6e31ec19a8a7488d711ac236887e91e72c940a087e10ba50d763f4835d1376149c39d42c590ee296451240a3999e0b146c78d971b562c9c59080a30c4e03d44f848718a562da4073485394b2214a3d6c8710f59144e522851290a723cc59640458c86011455947719b1e365c3b8477590a63d02180ca9f06021dd24c9cdab0da9248614582e086370c6c594435d86c62b941ae833512c61fa4323438989ca0c341c448ed8992062a45ac70d144d16ae3f485aa90fb06ac02a80768db308d406345dd87860f2c6af8b3709c20672230c7e917410cfe34f86010c890cee4908b2083b70f3449b41a58f621d7a05dcb270f2217e2031c1d5164202ec12883e900c5020e04188fb165504660d285dc8107020c5908b29164a34c408c812b062e27843d688750a720fa419f8461172a2d6c0ed89bf06761b62041c8b511da046c43e8423081228ec0418c9b164d21f647d8a3b10fa20dc593885113261cd454488ed023622d45928619022a326c655808291db34c44768b24916b296445a48ed82b6162245ac87d10a220dc47088d302c623b451d88b4939313944dd49bf88461454288851716522db41f487b100962e5419e8382861f0c4c18749b9943a2ca212cc53f04b120be39d8705105e193a4d8c279094e2dd23d6c8370f59267675e8c8c8e9b318c3b1874c905720ac594498f8d2a33a24b7ca9f0eea1d8e3b18e7692d32c844148a5916590d1e590809d068d255e5948947859a0f942b483b8810f16fc043491b8a720c7c1c148fb83aa1882479c52b164a096c093805110fd22f64dc8c42914318ac076849287fb0ff445e8d550d29088e12b822290ff33ac59246d59b1e1b5243dccb10c4d1b5636a8da319610dae1b58b1c902b134c62f40c3902a141a058c0c30162141a43cc5690b290d661ae8b9b06b1214e58c85e91db51e5e5908ccd14321a9a33dc5c10f2e19ea149c3e5003a0a4c435482b87ca0ae453d47e58d9e16a455747dd996224ca3e1c1ab034e309a39fc30d13910e6e3eb873f072b1f5c1ca839b16dd1ece14283a505691e163578a328f071a54658414382862cb2162c2c5117a355456847659966232a0fec76503f90a1e35686af0ece28cc14340218042336a03dcadb00f50b765658b2c83bb077416e47759d2623ca3b7ce9312351d3674987748e933a4448d471d94d21dba383ca691cf91bbe529876e87f3370c1fc46d59b86327a1e7c3cf1b351b261e78d9c80170f3c00542ff85fe366a357c2ff1b391ab617f800a87fb0ff435646a387fa1aba162c2c50d5918f65268b248c77050452d44398872295a2a9c6fd1429047608e8b24829315942a9412582920492278c00d09e101f6596807d12ad17ce3648b2a8bc310e45d1454b931e152a25dc96916410c7618e8b288027004c594425d89f609721fbc3110975096612c83f6892b125459545db823218ea09fc97912dd048e09f81228baf)) (q (ReplayFast.packedGroup 6 0x2ca40198299177217143f487910ad20b34737830d140e396c7738aff0fbe282c59687fd1a8229b435683050d5e1d9c75e8d551266057436f85c91d523d3433d8cb9193607a451986950eda1dcc09f85c318161ddc54f8ec91dbe2d04233878700ce363c7378e5b14323af459687fd1a822bfc3f4879110e6296436f85c91d523d345d48ccd0bc2398c73b8cd1066e2c642e08f5b1eda13a437884471ed21e6c7ab81bd1e823ce40cb8da3135623a42e6406787721c9416882d3097212cc1e183cb12160efc2f287b10fc224ac5834033876604e43f4879115fe1f7c0a88b291d5217247d0870d165a1ff44998d55060a0c0475e8a59131a2c3c6488b2b05d62ee47738067136a21cc40e844505f2110c1e6830d126e39bc2e28f391eea057436f8f4d00be093c37b82cf0066084c2af8557061a2ea41ed83ad036a24dc03b863a806718ec019838d06ce0a2413983c71376149c18842cf8fd20ecc09c879115fe1f7c1278b2d0ffa057402f86f700ce39bc0a88b2914b226345878c9116560bac77385c517723ce47ba8d4114da0c14357830d06023af46aa89330dbe3e842e48ea91e9a363c51982cf1a8229b43578a3314321ab43b3830d126617247548ba907b60f9c6668ad1027e10ac3b985c30eee1d7425e83cd126e08d431d83d900ed12f665c85e116962a7c7648edf16822bd40f48582859f2164392845512c6396c4128cb511d2368c1674443965a1ff46a08a6d0d5e32e434a8cb30dc239bc6488f39131a29644398cbd1eea2bfc36f8f4d0fd232542d58cb513ca23a442888d7177a225c6d182ce859b0f9416643118482235a17cc68f0d1a1f920dacd4114da1abc4998ccd15a232cc3708a190d5a1d9c2e48ea9197204fc21587730b861ddc3ae81e90f0e06d47b68f5b15ea2d0476f8ec9153e2d2c6c785e080ef006c1b387af0a4602f4672406782721fa41d9879115fe1f7c0a88b2d0ffa2ca46488b2b05d620ac72d83e51dce171450c8f391eea350453686ad060a1abc3b383011d7a3554499815d1f4217247548f4d00be093c37b829300ee32e434a8cb30dc21db4177854d077220942ab82130b8e019c666813f0dde170c3bb875d0f0e06d47b68f5b15ea2d0476f8ec908720312177c2ed05de297443542eb80be0a62166c2cd07710b3e00587690eda1dcc2e187770eba32e463586950b8e32cc3c38dab036a31e4221406785260f943f4865d00ce19241e185bf103624ac3e141e99ec63d9417585c680cf0c343f4805f0cba0274070864f00ce26b415280350aa504e6596811b0f222cb44c681e90b8a2ca409c8b2b15822cac59687e9104228ec32d41978c02065c17d41e99652017c14c4195999a2b440c8c56f0da904e609c81d50c4104e609c8565165104e609c8e6f165a324459585211e721fa40ea88731eea1b7c18885c91d523d3402f898d15fe1ff45e1824f176635041828d5502ba2ca44998a6d0d5e002c3128d8f038e1d9c65c83931466365c75e86951cb61db42b78773027e170c6058777153e0a6450c8bb90b8a3b9c0ca81290346368c34a89331962396c3f081ab10ea19e44f88ccd0c4e173473181bd127a06420cacb2d088a21cc57f881f136a1e4452c87e9032a17ec2d58cf50d12176455c8b6703d21c9a0cac873165a2bfc0b28109178629644f284c510a2065214ccb2107d212f209cc1390aca2ca209ccb2d19222cac02f879116520b3c09c82990b750bae4f689ef0e590b3e31882ab0bf60f943f481d50a7212f44c682cf07ca0c443e7890f0b010b3e5958a3b158220844ed882e85330504167829907ca14e420987c306fa0bac2f2413982720f941888b2d00be1b343c685bb10c614141e182cf062226340a0887307ca1fa42998539049e12f412e8aff136a08c4597857b103a2c5430582bb05f104e609c8b2a85f30cd467a423b8c8221cc482823a826f04bc09b4139862e2cb409c87a305f104e659683b30fd204e217cc97914761fa438482f9146e2b0432dc9db114618042774139823604e457f870d0fbd04e657f8d0d021e04e2328caff0c510e4e45683928c6f04d439643ef80be04a4339423b95fe26342f189e2838f2cac2908873165a296442a805f03aa0504127882115b626341f7872908c232f43978129148a355c0d186f710da2e2c0d58169015e08ec0e3453383aa0fba25ecb2104b6248a05ccda301711186596885514b21cbc0e783a087f324cc65941b9839206e415343ef849e08ba09fccb3027d04166d5810487671f24039439391560f241458d2b0c8d0b6e59682db0a6607142c343018e1a3172049c7e90616024c33786010d7a12fa171c3170a422cc200bc017002a287c5e042c5851a0a2c20d427f99a21dba13dc95911ba22ca08cc963079a046212ac6fd14862bfc514425387de1c920edcbe50c3505f616082c482cf05b40b385d282a70afc13f413f9b4636ac52683f882632d2c180410597de041436a40c59cc61df205cccb3132501ce12a805f165205f457f80b9026220344028bc90cb628ec0a0830d02a601cc594856502f901ce31489e1136a151c5698073136a0c345e48805101a0954062897915fe14ac25881db0de5031643f819d02421f8452c8c9110e615fc25e84b7018a2184151809b04fe3282039c2e30fc204fc52c8c9110e615fc25e84b7096218dc06280730836) (ReplayFast.packedGroup 6 0x299a1bac7910fd20dd41c88941010a26b44df873a86eb051c6648b2b13060e444a0808500861fa4387870d0f222bfc0d68365051a21cc46689fd0c3204540bd89bf1422034c0528af086bb2bfc127814716522cb41ae84d3148a133c26a8b2b13060c7c43989c686cb0d941b08bb718e5063e19387cd031d0c7e5968541024e068469f869903521f5c14b8507063e21aa1aec7910432093c0a38b29165a1504093802106ba010c127814716520f241868b2d0a82049c1a584f509be0d5455a899b04322ca41868b2d0792051c02181270a822bfc127834b09ea137c1aa870f0e1a337c2ac8c73046a01021aecb2b1582260c66f820d965618bc3f483c9061a2cb40d08d3f0d321f843eb806b000a0a5c3e282850a0e113404f89bb11ee2294454880d09762104628820d06b90d560c587d7126206045bc888c86971204693431f89160f9c22742ad87b60fac28342199642027412d8b2d024e2bfc594830d07d21d043f08219165621cc61b8cdf028e068212ec87314590866594830d165a2c8404e83e90e821f842a0874515fe07e4413805110e630dc10c8ba4845f3e847738184843314ac2318513173107e6186809d07d21d043f085410e8a096c09381470ba6068402884f509be118c22d806b022604f40fc82c70a4a134466f84528427242c41441ff80ae242a0fac3fb122d07a64878880836b0c6c374419793320ce430f85b0830b2cb4595859f1e7239bc7ba818480830c343c8814109a6010449b825d0a1214620c2c71d169613bc2e1871a82770dd428340e7988a061203fce651cee29fa037c235008601ba039c6df173d00863c88aff00be06d40398aeb00660574010824f176100860da8b2915fe1e440398aeb0c5e0574019805f0042263422289b510e6324440f824f0a821bdc2e9846b03560c34479806b17a60e04152809f0ab20be42aa40219cde06d45948d5500162bfc3c8807315da0c14364876712662bac0ae8d410066017c7ba8ebd00fe32e434a8cb30dc2039c75485c90042396c36f876d1dce1dcc2e1877703d22cac79c859f0eba04fc6058a9f1d923b7c5a08af514de3e842b282ac80d70c341f48bea804300840da807f0fd21e440398aff15d6057409d803300be25dc0cb899b13060ce4539806a832f2bfc0da879100e62bb40738b2915d605740fa8aff036a1e44039805f15d61fa4317815d0066093c2e981ab024e039c47986f70a822ee44bb8b29061a171456081ff032d07d60fa8b2a832f0f241868bd7054a0cd400289c303ca065a0ffccc717a60a7448541f587922bfc02082130aed00860da8b2900fe039c2e48ea91aaa2bfc3c8807315da0c1436489331a8232e434a8cb30dc239bc005876715d60574019805f1d7a008472d86df0eda3b9c3b985c30eee07a45958f390eba00cc2cf8f75027e302c54f8ec91dbe2d0457a8a6f1f421594156402180662bfc0da862f049e1e440398aeb02ba017c093819909ea174c0d681ab00fe039c4798b29129615040108237042611541ed81ff03ea0a1405286d080d72cac15581248043252c1868021045e1f5c1d880950705010614584d3061a18bc3f487910042224402087f1135a34cc2d086d1054a149c29185090e0a01ac08a83e707b62c32073c0330fd21e4457f8073027618bc5948aeb0e1a291c10c86070c9e194c33382ad04cd01fe0da8b2901ce0f34186879100e62bfc576823515d60574019805f049e07a403f85d316561fec55a8367102610cc21686fa81cf1e4403981b515fe1fa45948aeb0e1a04ec0198a47063e00cc3c887e915fe01cc09d81b515d61c345238ac3123e2bb4594815d00be21dc4ae824f024e20840f486f703322d3c59580e71336280414683550696229c66180610db10c7e10c83cd0aed08663c882190aca087c1338c290d890a4e14982a4847306a40d683e5063e13cc11c425d80860f5a11cc25d04720e5c1ca45298ff6206a28cc4d3031624c461c84330c09120659682970902141a287c405118114160ba857286ef36e41bb8db6836b2ca402f81b489df1b7c54f44e98f22194225ece5b14d61aac3b744b3963206f44ce4443933a2c621fbcea90b9230721eccaff18810eb627a887e866f1dfc25f84ef14b2282462c43118a52146209dc15102761f7a175c4030f950b8e4e6880a849b1ccc1268d1e859f017c295887e855b00cc594805f03862cac0a081e884e71a34347850f0ae909ae31a883514c5065e0cb82a6838f1e44594805f038e18bc14c41c78fd20ecc0e38b2b0066017c57f87df02ba07a6093824f171a337c0cc41c7806607541fb41c388060b8a019c05f006618bc14c8b2882c72b6c5d64139958623e448c4033827200cc2b48b28806700cc3038b2d07661fa40b187911586071c2e58aff0fbe295c0e18704838f2ca402f829882c704e4019895d02c62cb402f81d5165218943f481d512ba0a644088621190906d61568b20827300cc596887302ca04e42b28b28827307543128033165a29644398b29036a04e459687e9165232440e341b58a720c7c4c68cbd0f222b0c57f8045146a30940314165931a2bfc0b2810918e504e60ea862500662cb452c8873131a32f43c88ac315fe011451a8c25190d01de0fd826a806700cc594862f00be0a62033c2c10ea900ce09c87911f422cb41d987e900be2bfc3ef81510602))))) (q (q (q (ReplayFast.packedGroup 6 0x663c88aff165a049c2a0821910e600643f386fd030e290c3e882551656093c27c899b11de143c23b8475036e2ca40528d3f12ca0b74272809500a6087c50889bf068207ec23e80d3073d00664398219165a150409380210f222bfc59489b50282093c186809310e62ca4186824f0f221fa40a089b5165a15040938021003a006400f82af012a0e445e9806b0e820a8c05783e705ea121c466826311aa068452f88dd097e15fc36782bb017e079200ecaff043218bc12783051aaa1fa40a08021006221cc5948a19126635045968541024e0d2c2958cdf003a32e405d801d165a049c2a082190fd20504317824f069614ac6a08a6d060a1abc6aa8021006221cc5948a19126607e46668ee715a232cc370813f0046266c4b88ab50b561a2406782190fd20504317824f165a00840188a19165200740fc8ccd1dce0c144998d4114da1abc6aa8ad119661b8465c813f0046266c55a87d70ba625c415581270a820d2c66f84df09ea2d54014804d020608c4089829d0249044e23f844e819f1874152851d08e502ee34a81df02f213e4289813f0fae02ec2e98051199a3b9c014409396562b044c18a3b19be1bb40d08d3f0d32297c3f0806b019e02545e98741054602bc04988d4819f2cac59682710fae02bc00282970f8a141c04f848f0b0a2f5438840bf9abe26b2011ccb9165a049c2a0834b19be14ac4398aff161e28bc014861d0176008c14b838d051204ec15a40bb8a5615043eb82a50ba60ac408986131aae0604202840708c6234401280af06f900a62e48ebd1a8229b435683050d5e1d9c72d89331aaa2b4465986e10eda2cb40d585d300521fac6c780bb0bc23aa40c28fa10a42100c0a4401d965a049c2a08aff0f2208643f48141049e0d2c26f84f50a5600c44398b29061a00841e6801d09a22914587874b133617ec55a80cf061a1e440018b55017e08f41638a1d1586257421086610ced033e15282b1027a047c63882a30e76234c54285f7097d00760c580cf003a00fc1aa40cf854a1874272829705120ad4067838682f32cb42a0812709022ad4295899b0de504ee43580cf91c62fd205ac8131189010621d8448806308645968541024e1e4457f80310fce1bf40c38b2b049e2bac5948471014a01041c88053137e034c13a404180622bfc37e8b29030e2cac020852b07e1029610e815901362daa020c24f165a15040938481181a34fc045894b043e1874508813b078100c610c8b2d0a82049c3c88aff16520c341e48031008202541c88bd3053a1fa4575824f16d6014c4df82111216034c236803d04ea0454595817b148a0f62020cb2d0a82008405281ab034e1f5c03580b50081029657f824f02822cb44fc8179165a27e429580cf09be13d42e987e907920c340938791051608040528231046e0b1c1ae417984ba2caa05ac7d716e22cb42a0812706ea1202052c17f034214ac06740418a8200740118297071a0834057886a80631e4457f87e9049e051c387870d16520f241868b2d0a82049c0108031012a0e445e98741054602bc1f383db045e01042698a45099e13545958ac1014a093c03081a903ee2dbc0e68203016a0d4c24440a58342271c30f85fb075d0106010803107222ca41868b2d17a60a8c04a8741015e08bc2a08019003e01ac10c81270f221fa4127829d028e1c3c386804116562b040c7802104322ca4386870f028e00c41c8830d165a2f4c15180950e8202bc1178041040a15040938aff07b60f9c1e481ad03ee0b7c5958ac1045e0e4404a82af0c5e1fa412781470a82049c1468873119a26544fe81cd10ae2d1c13081150c460a9c0bd817900a62844052873d06bd063e0d0852b119a187c15585fb17060dac08a803d031e076413c41f7849e014c1b24041965a049c127830d072202543a08bd305460b84145830d165a0e4404a874107b60f9c57f824f07921504093836500d207dc10881d518e60102170c2f5034108be5068a17119900c657f824f028e2ca4596803109a6291426784d516560c7c4c18873138d08365958ac10fd20f241868791000a1f14142809f137616143458c2a806300c459587910042086459481471582260c66f824f165a1504093820c8063081465c87910fd2093c0a3870f16522cb42a0812708e20d2c1ba85d30402060401881110226266c19c8ab505560a94026827884032cb426f84f505160f241868029007a187411789ad05c20a5c23182a508a204f410082fa85c32cb42a08381013633f2117c28b07162244272813d040202940698be906522952018cb2d024e15040a3879115fe093c1a5828b16520f241868021045e02bc170803106b90b8629582e110ee234444f89c6845f0c146aa8d410d2a24cc53686af19661b845968b2903f204fc66681270a82051c3c88219049e0d2c50c83c9061a0eec6a08a6d060a1abc4998d550d2a32cc37086ad0ece10ac2958b2d08e20a2c2e4854115fe3af43f787e10f7e174c5bc81111b1e0134754837d0bc2116c3768bdf045d0eee4d68385052e118c22d87d7077620521aec9ad06b90dd61868b2d0a821f5c0c68ab50f8a101c04d87f310250d760c0881516f2149c1b140318fde1f8401842058f221fa41278b2907920c345968541024e0084021835d012a0e445e980850e820a8c05783e707b60dd42678061016a031c10280a501a6) (q (ReplayFast.packedGroup 6 0x4ae003817f16422ca40c383e9021a1eec0c9829916b6017c624818f165205fc0bb8031000e1a7c18681370042258c095418f90ee0ee20c3cb2905a20c720c2c4db01a6326c09b880e82572924095895a82ff001c2b48b2882f326bc3264177800e05e40bb867a82f3001c2b48b2882ef2ca4003810d00622b043c880070fd20c340bb8179061a001c47d803115821e444ab85690ebe21cc01981b3057a2b4c56b817f0b0105de59684e70a8213042208177096905e6186800700622b043c887e902ef0b0416882d3121621dc1df87b10e8e0cd40f28b83185e268c4d3841a819f336403540318062001c08640898ad21d7c1698c48806300c40038b2b16522cb4093854109ce1e7c2b4824f02b61d7c1698b0501020492018c007165215a433d803116520c3400387e90ad21e445908abb053200841f4805707720222018c0d31656001c4ab8177088a2ca418688fb0fd21e4452c88730062001c59485691656255c4398a5902ee111418687e9157a2ae4067817f07720b4c168890b077e1ec43a38335067a33d41e388df11a5033e5948569004214d40bc4031819e258c635803103ca0cd43058185000e2ca42b4895710e61e443d88581036626d4569817e819f2ca42b4887314b215dc29a82d305a2033c4858335077e182c3d8418583a20efa0bfc0af07d205e6243857f037d0226168890b07d20c3459584c9077e09e45b68081066a0d2419e834d08a2022465f838482ef093c003815b020a00ca0b2c4ed04b1052629d855c82771c7c152412b93fe00c2090c4c70ac5047e2a084c1024e139c0828965037e0abc44b888f07a1037e590825b01bd045e1868a868017002c3b38d8f079d044e72d8e6f0dbe2b22085c2350035042673189c0820b017c27f410391c62e2a033c067165103ee3518d5d0a621a9c1fc810481eb237c3f240dd999e0d1206bcbef0d4e03d404789f081a718bc0998636815b3af405640cf905e0794617884b11b102fe0d583950cad02ee21b842f15e502b63d480931d9102a675e85c90eed024e3a487630edd023e67186a519c101464ae826b02ed0126587818a808f368c7378ebd017232c473183ff1cee1dbc76487a8808b2c8404e83e90de900fe6db8db906ee1f045bb4031897e2d84153402980ae11aa010c3e90e49007602885d2803339bc5a584ee800f2bfc00e800714b2042c08b812b0985001e4c68791000e00645618d08803300c400e80471652006457f87e90f220504317824f061a11144c680070a8e34242a0852f0a7214fc5608abd15722cac439881f05f233d42d5833513ce04a43ec891d1abe1682003c031003a011c594801902820f94317824f176a0bbc18680210f86309c3ec805514ba04a4093804509f60bcc04f809d070a12ec1c7803f000e1774014403f936a2bfc439898d103e18bc2228a590b4e2ce42d4872713ce27a431185aa806300744c68aff0fa22bfc023824f00321e440a0801d131a2ca401880490fb20484010803f03ce023a01fcbb516520c341f28aff184e015452e803f008a13ec27082e905e6027c04e887d070a1a4407d82c70b0a08fc62288c880930f3418687c30356069c2848a670525011e0c98018808b274c3e182f3033900c600c801d15fe093c594803102822ed40228c91003901165958cd716f2136443981ab04720592018ca59131a2bfc4398b68803b00643c88aff165a050c38184f70542049c2a08b2b1336141c56081b50282093c640875112fa0bdc538401995fe00644c687d10282006400e8c91165500a62418486803b21cc01487e9003229644c680210f222bfc5e18b1100620074222862f103e28fc17c85ab1a16214446988971899007657f801914b22c445e18bb3008a00a43f4898d00422c8412d809d16520fa418681f90126149c05d8b65003a151c023863114c6279c06e885111a61cbc44b889d11c2073c19f80ac808f2bfc00c898d14b22c4401087e900522f0c590809d16520fa4186825b16ca00742a38045176607e404985270176324466b80bd054621441e3886b13ca1fbc37b8bcb0bf616fc02386470092258c16b854d01520b5205ec8d30e5e1ca40e78d56803b2c8400e8d1d0c7e225c44e82a5056212fc19f80dc8177227c1c988d310a2298a049caff00322964594830d00422c841f48bc3131a02743f487911a1200741c18897113a2aec06e84e5067e2b82018caff0032042452c8b11178600a43f4898d0236024c22280bb15722a2401885fb098902ee00c8aff01262ca4222811b021229645888bc3131a00a43f480210f22207c51f80bb152a02f4425885113ca17ec41740bd91a6225c44e8d570c9226bc4f480a50e5d02ee3c88ab3098a17642d540a58aca070a049caff0032093c29c8a59178600a43f480211642027400e8b21013a046c5948897113a355c1f488750c920ac45ab84e4808b21cc00c898d15fe1e44561804515a62b5c5bc8b290c0e335c01487e914b22f0c588810902ca291c08d824f00622c8404e83e910ea1f841a1818110e2035c4344031903e28fc67a402990e600640148c91165500a657f8019178629140c5802916520f3418689370062149c2ff863a80631e4418683cd126e29140c587e9046a18ec00d838d0f5e26b405e8caf0e0900a600c816516522082011ccf31651007e69a8d02803b135c46980af06fd) (ReplayFast.packedGroup 6 0x83c01280c685f31bfc37c8a46847b1de4668875d04790bde2b4856d16d1038e59083e901c508f63c38eb103b2264411e42f58a562592179c30d126d0bc6482890318122762177ce63015202b411c42ed9b462c22135c77704d508f61998b410479090e72d8ebd0212398c16a874d015a07c412142a183b20a82174c1cd06650b8e24f8b5882f728ec4208cc3087610c40bd422b84561594594422b802a08d411542e18f1611ea16fcf750d510b5e1d2881a85ab1b7c3a442cd8dbe318a163cf4f165a3db47b78f631eca24e47ab84910ee909ae3ae826a857b0e9457442bb8b920ade3bc8991048710a4121423f83b208fa150c20d06650a4e3bc8991047109de4998b4c84eb24cc0bb426d8f160862108cf41040607e44a881d9042108f6610823c84d722bc1214263839a109212ec78b03f6167c7a6425996361aa47a0895084933d040fc42479cde1b7c3b940db9cb6036a0efc1f11d8a1d740ef82438f0e2d040ec8c21047f0ccc11ecf6d041908e63ae8b41045f1e1c610821983b23db4108c425041b1aa40e6420b9db610fa102c7a11ed5080e2e08788840317047ae41fb95ea1e220fccaf51eb907de7658ee083e33b243bd41df9d923b820eec6ad0ecd07667d08756839f3e843ad41cd9f4217aa03ec07d1655012e0258b2c82330f2408c41c7962a2c92083c1071289007e573801e83870b8c59541bf8a8e22f20d9cbdb0601003600687f280c7018c594406f828201ba010c0211651005e00b8b28833b0b3459441818fee1e3a0a9cbb1164904de13b8b2482632b042f9410f862a054a085c10f0bb502260988018802b04dc595801501122bfc3fe887309c6042a051cbe5010223aa044c00703022bfc3c880150c8224144c685e3083e04dc59589fb011221cc4f184e311da06fa044c7fd002b04dc5958143033a0604003801511f218445a2826680f306cc1524015802a04dc595819d0112050411a80790035022600a813716562cb457f8b29028208d4044801a802b04dc595887316520f34003819d12da2cb457f8791049e127c5a2814112e22ccc00a80a3034e1cfa03cc8ef000e1e4403c83390bf620c200ac087080200520dfcb29079a1cfc5954089810e06fc3e880158ad2022400a8184837f10044cd87d0833b0604003819d131a1e4457f85e30c82241459483cd15b62e4459088731316278a0dac99b102627ec18c835a8367287c4d8419d96422cb4093809d0a821674192418f91c22352090c40109ce048203bc0f700ed061e52c89d482df05bc12182a6830b13243d889a481770a2405d4181965220820bfca5f10cd05de0ee8bf682cb215c4de41618b861de20adc2f105da0ef20a4c4d3124104de594800709d22082084ce5b021104ae4808848823f25b42a7407d91c20c2c03e860105f503d60dc88c681b7398c4e08eb0818300c475940b78d721ce2050ca9701420a92058caff1a622782051cba50ba614ac02f8a25119a213c2d6408783a2101c1df407b880a204c4858cc480cf2bfc004826d0f9a1bca031c2b9136d012e29b81270fc6322436e863d083a012c05840319aaa2aac1a28db71b720ddc63e87c1048d001e0038063165215a401884b91a0d018e018800700c610045948569094a019c069830d0fd21e445958ac1133628ec4d484b91a95019e018800700c61004595807b0d7e1f9c59087911582266c594856907d20c3403383b9004221dc4b18a4b1492093203dcb29000e00c403184191642095c27383e9029201ec2f780e316a20dc404c874101b60fa42b4815b076a008425083d3016e0e54580407b96420fa40038569021a00c4031841904ae1004595815b061a1f4c1dc802110ee12843d8896313d618e404c869f0e82139419e82b115f60584108808680c72cb43fe8063165a001c59485690cf601ec069813716562b04186810d0146001c25c80308147168c4d98c0480f7018c5958007165215a433d824f061a04345968031164232b40108165013a0fa41e183cb12c62d9406d86f5030e160434f890b10ee12b409b807b149212fc15385cf100e212c09483a706e614bc1c1406395fe001c594856900620434031830d00661fa40518957165a11143c8899b0182001c25c80308183160452c80af07d2121c4da887311a2237407a40a388162e9c59485690cf60c340ad8b21157601140108165013a0fa4485840d07860f2c4b185810642092404684ad066a0cf43238385070616fc297892b166e06040608aa8811f023c05140638062001c69885170c4a001c698803108462ca4105840916562b0459681c70a2e1454288810d0fd2018c0698137097e047c05785350e861ec404d8747067a246a08fc4d710ee15c4635883e8183030415b407d9656201c50a84be8063001c0958b2d09ce00c42658563165100c6003817f0cf62ca4186812b000e093c5948b2d09ce01f4069887302561c0c5968541000e1304127815b006205fc51d8b29158205dc4c182e3149203fc08f407d965a15045908be1013a01f2095c12b02fe1294003412b82562ca40bf8007030a001c0bf8031041625cc1918326830b19ec018897b1582001c086817701a604dc0c28a0913b607c431188870b5619620c2c17701a604dc018897b1582001c086817f030a063c18680fe831f29244ad8be3066d04ae0bf8031164204ac1b4874f064d))) (q (q (ReplayFast.packedGroup 6 0x2cc0ec842514060732074c4710249039e439891481cb2104525859a81c7286420740a79e86080405386170406086206fceb10035031e7b68617058d030e10080bb840608fa053c0a7165901ce7378072816707ec3c586171e9d029e7a782e080432ca41868020810b073c7b482f880ef167c58f406f9e722cac5968f4f0b3e0aea036c259039901861f48454809b03ac3154039813a124c1f18b0b068e03b431540259dce08e200fc77916361d74108401b8b920a4a00ccea9048e006200ac0151652105c594804d041a08ac00d8b2b1582260c60b8bf3012a2abc2a3801502822d7c01c8cf70646157c2ab824f046a08b4012801f0bfa1bb459686b90a5627e41a881ad05520e5c619890a809b00540a08b2900362cac115803916be305c4c18cf7110608345608aaf0a8e105c12782351656260c4398a3b157e24ec4208bc30a5625f46878b2d054a163409380c280871b24519403980862ca4042822b00362cac4c18ac1041a0054127823502822d7c60b822d079a2fcc4018aaf0646151c04a8391062a0e041c1828d014e0ec407e890b00721fe406380e703120182024cc0b0485010e115801b1656260c560820d002a05045948b5f182e105c2ab855f17e6200c55783230a8e093c0a0887314761bb45e1852b12fa2cb409389f91a7e06a43eb8271052e0ab200dc01b1651008e13c830f1865006600c85c304d5006e00a824f046a0504116801b113207441f281d3121e1b9a00dc0230036007c1e682f2803708ac60b8023131a0134773801502822d7c67b8323041a368c5618d0913ae058c66b8a591cde093c11a822d082e3dd46c789331b9a21cc5e18b691a82006c0c5863b1aaa0c1431584e50dbe045c1e781fd14661dcc66a8c97103e28fc0218f391e9a01b400a814116be305c011898d19ee244c4eb8ac30abe155c11a86fb0092045429182070cbd01b6485828f0e8a21ac66688cf15a200fc05c8cb11696307c6318e650b1e01b200fc22b182e263400a814116be275c56b8163041a2b0c684809514b2105c43986f3178628fc67b8323055e244c1c8801f070621840a889ab06160d4435a865e80db024c135404d8046083466b8a59131a00541278235028208b45af855f0aae105c60b83cd10e62f0c5b4801b031618ec3d7873f066a149c29189fb171e207c51f804912160a3c026886b08660f6c0c1404d851e09f41d8886a809308d40a080390df6206c08a8b6f0e0a1ce415982170b51010e14b89c502062b8a011c143004500960d480768047008c5968541024e00541278235028208b40e98b5f0abe155c18683cd004a0254042839107020e0c151829d015e0f6c1d881250ff200e407280c707e601b407b8106804b2cb42a08127002a093c11a8141045a105c106804915860134024830d10e61b7c0118b2d0a8239bc2cf81271e9e00541278235028208b40e984171eea2d7c2af85571b1e08ac60b820d1266373467b88ff11fa243477389d91aaa0c146a08043004a0f3c0fe8d971466396c409817b0ee6335401c8f391816206c121839b032901364cd8997156a0bd43eb804d06420fc2026c01b00de206a024c3cd061a008c5968541002a093c11a8141045a074c20b8b5f041a01244cd8ab501660054106814116be105c1278235045a074c011804913362ad43eb8b2d024e150417a899713060fc42cb87190e2e1b042fd8ab50fae0c345968015049e08d40a0822d03a62d7c2af8557182e1c1439b8527009a2cb42a0812710ba0a0c46280f913bd0136092804d144631c409e40b3803614a4037c61d007223144854049879a0c345968541024e157c2ab824f046a050402483cd061a21cc5968541024e050452189c713f212043fd4049804a204c01c852910360a5c1b381a9035a148c227402585ea01244534023965a08ac60b8141049e008c071896d10e60c341e68937158623e44728ad5126a2b644da860704822652011c8730456305c1068629165a15040938015049e08d40a0822d03a62d7c2af855700de0f344398c17002a05045af820d1486008c5618a4105ba0c844cd8024804700540a08b5f14860f341868873165a15042af8557049e08d41168417182e083415e899b156a1fec2cb8023004e242c46282e301bd01be00d861d00de2b0c47c8bf311ca266c56a893515b20bd446280bb016501be5968141046a006c30e83cd061a1504037899b156a231405d852880df0c3403740bb80720492059cac3079a21cc00a8141046a006c5af855f0aae305c40d8607034e288c4da852306ae09045b780c7171603a4590406f93f6050411a801b057a29140c5861b126202ec574803905ad010e5968141046a006c30e83cd024e074c021894b00de206c0a4893101660c1c5b7852d019a33f40c6897686431c6438b8b9d0d810af60a089c713f627e415e87d6841b0054127833111e906d67ab83331ede083205dc0bb036900760d5801c819f050412b8699019d008e18683cd00460b8c590401d84ae0072178ca43144e2f6437c82f0863f15a43af426b9d7a1724135422f9e9e2cb45958f390b3e08ba18ac08507220d82095c96d02550b365a582cc85df39bc72d8c0b02120bba180c1d70d890be624b81cd0ad50b762b6856919ee0be451340258ad22cb40938541049e21cc52183f109f2230417a81991a7e0b74485805300c2) (ReplayFast.packedGroup 6 0x2c940a0824f0dda0b5c2958b2d13f2150409384810dae1f5a08dcb2502822efa06dc5b502490326189843480932cac59480c90ad228ec2b681b116562c940a0824f01062ca40648569130615b402480db0c521e543c98c0913a214ac4be8dcd19721a8c6aa82770ee224cc1168ee7024e27e438a8d3f035e05cc1d18d410d2a1b544b48b2519721a8c6aa8277165618a40218cd51cb6260c3ca87931812046c75480c50d5e07742cc86ef0b863dd479b81c3165628ec15e818e8387341408487ad1e9e3ac414f82b70b6607dc64741b1857a2cb20c7c7031649036e5958b250282093c5948569130628ec2af85570ada2b04183830d05ae21cc3768b2d0a5613f4093854113f20a8c23b89650e2a06c415780950706070c057818e81932c945df814080932ca415985691eea15b44cd8ee701062cac5608f371b9a396c65c86a3164a355412782770d5e07742cc804917e61e4c3ca8c090f0a24cc0a0811b12763354754852b0dde170c4be80db16520acc2b4856d165628ec192808305660124592899b165215a42b68b2b15822fcc3ca8141049e1e4c604893b0a5625f451d8a2717ba0e8c6e68e5b19721a8c6aa82770d5e07742cc878519aa1bbc08d8ea90b8608b46c789331eea3b9c79b883d024e27e45908ccd020e05cc50c81771a82398c06286b1127a3ac406482b7057a3d3a192c2bd1659036e08987ad05ae27645968f4f1a82049c34a8d3f019202e41d180db056d08f654f823c81933d8c064845703e50126592824f13362ca42b48b2b14763dd42af85570ada0c34183887305ae1bb44e58b2d1e9e14ac093854113f234fc0d8832519e2373472d8cb90d462c946aa82770d5e07742cc86df1cde1dcc7738f37020e1d9417089330dc204fc36a8048864b3d8c064845917a50c1e5928b29049e15a45958a3b0ada05040c582bd165905de0bb8cb31b9a1b54170c93305c10bae58d8d2f04e10b3e18689c8858f093c61842b3964a093c114428f9656320c35c8a4683172c9409385410315067e0cf8a4681070a3c57f8082851f020c2b3828f02822c92147cbbf164904e6303832b027109865958a3b19262a7212fc5bd0fee1ed4159411b965628ec567811a847f0f2c11b8942823725744208b53108e320c651841b0b66098411f40839652046c163828f0236097c5968083164e0c1c59280070f222b04548890515010b1e3108b2a84bf046c6988b270a6e105412f82c7026604bc20a85371a6228ec35e87cb140a259a163c7cb1655097e08d8415164a049c2738d31051e0c1c5938317058e255428f825f082a2c940a28873024e001c3f4862f01a625b4187812b049e0b3c26b8d1284bf2c8412f83df06e5046e593828f060e2c9408d856505d5046e0038b2d15b6046a175cb27060e14dc19282eb16550c9643980070f2230dc3d689830e1e1c342d68a630b0e216c127809f1931046e43980070fd22cb4019811b10aa0af452c898d01790c860de8270862b258c0104307964a159444d830686232cb44c68460861f236c25f862317890c1e592830710e615940528b2d0c1a2eca183c873164a1594595860d186d0be62dc81f685eb1ae43008cd285e718bc67a42e19b1e15ba00ec14100390b2e75e85c905950b5e43986e4847f210456786b90d7a12ac1534165965621044c18a3b107225745958acf108228ec426823f0c06059209cc83b02710a3e1478b28858f146c188428f851e15840ce42bd90e62f0a147cb29051e2c940a085650b110ace15386010af90ab63da8692853b16f44d085df0bf61b02147cb27053a0a3c592429d800e2c92147cb29055a2c9c14e828f03250ab61568873186d0ab659580a5165a263452c86f2851f2cac2098c2d0e1e1c342c389b50f222ca418b87e90c5e127c2d68c09067200043e680a5165a00cc546857b103a2ae44d78cf50cfe0a3c19a84f0853b30b4387870d0b0e1e4451d898315822adc5418547165a13dc0cd812714ba2c8424f824f0b5a1b7431e81f3106e100c14a81bf0e150a3e487864f0bf60a7c00082791a862eec4b185bf0c9909f603b8f3684e31e745c442598b922642125c5c90ef1015602a8b24847f25744c28987053e067e6048b2280ab06ac02a819e846b2c8450c8ccd1972365c13a8b24830f290c0c3422b820e1f7210cca1f1101040e081859f003d085e361836d031907d64398593059e07d2108c799120a2a9a103ca4310e62da44ec82070b4908361e484a70779081e41a88ba803f3ce400f8b2a806b00d440d41f78d1617142f341df90ee16020d4c10917d906562e487790205030e093824f0a6e07ca012c3310049022604480c2831b0f24653406d9e7207c43ae8b2b1d8a077c0fb8b4100d9062e3e187d883131c3c0d940d1879603440e3406396520fb4031418385fe07720bdcea91e722cac15d8f6513de12742f487790eba3ce459589910f3a2d0458d8c2102c73d0409ec78b12a20a82036cc211ec63d943c5849d13de07641ce806d0665030e73188af1cee2d046688cc10185045e049826a81bf3aa406f40e399722c8466680e281871de458d875d0185041e65c879682073ce45958f4d16823084233878b03b210940e686a912a23d042e48b1a81fb01fc75840f98a8e14e432140c39e82030a07bcb2107d203b43dd862b04962282076cb2104a22112075cf410402)) (q (ReplayFast.packedGroup 6 0x4365928083011a2c9c018879115fe04340cd8b2d006626340d88a590de504365928b270106023401884e9165626d43c88aff1642127c127811f131a0ce4596810d07f5047e5f98ab9028619042f1857b124e24b42d686f315d6293c1d989af0b09043602f813681772d040b8846700ee3cdc05d40bd9d663af406288af16c61e6c3ce84670331028e07c832e811b2c94018810d00622bfc0418031164e2c94003808d165a255c01980a315b6263410840a3965a215456d87e910e6263452c83fb05b602f4518408d965215a40188b29164a06cc59581230802028c593818505562c945958aff09ce10040a284c9000e1e4412d8c1b0d2e017c1fd8339063227ec046861a814700c457f895716422c940d98b270062001c0418b29023e21dc16981c70f222c941278145000e127c59584e70802048c0938699020a10f469f8d0507f60ce42e88bf30a8e14f4296850915862e446af80a31445071e596803314b233fa08fcb2503662c9c018895716562ca42b480070ebe2cb4019885514b2047a0dacb290ad20ee20d9c1b300622c9c0038b2481773d0410080bb0166185c0ec8f4f036906ce018808309d22c9a047cccf1b4632e434a8d8f1962023c2f041b187f606ca0d6c54100d506661058168806300c459340c7849609643ae8b4118421e2c06382a082e32d04233816999da09b419880ba82bf344409240399642094401c415b9cb639bc65c86a307fa1abc34a8cb30dc2335460586df03ba16643b981911cc6042412180ad1ec63d945a089ed13de3084349813d0d6212cc7a041398d2a064206fc64d0b7e2c5c33c860103560fd432540d7983e18ca05fc139054d01be4ae8138809332e406b819080632c941278049010600c44c68dcd1cb632e43518d5504ee1abc0ee8599017e39bc36f87731dce0504499822d1b1e28cc6cb8cd51816318c0ad8e5b1cde302c4cb8999131a2ff44c18dcd1972127c33282e3067235043b58695143606447ba8e630212024c0378eb101be3aa20adcb2110522cb2024c083006226345968b25024e01244cd854110ba093c4c18f3917fa373472d8cb90d46355413b86af03ba166405f8e6f0dbe1dcc7738b290362050449985690aae157c1168d8f1eea08c45198d9719aa302c0fb8191020e0fa404e8cdc823705c46a240df8c0e1ada05fcb25006226344cd870280ab05045df40319652037c2b4805510e6020c19880bf164a046c0248141049e08b43ff815b0dbe373472d8cb90d462c946aa82770d5e07742cc8e6f0ee62ca46c78a3319aa302c6318d97049e24cc0a0856910e63dd41988ee7024e02040c88109006204243ff8b2502822ca42b48f7506623b9c0af860712ba23e45208cf70afa16cc5c9415f9d52044c758806f15b6239c66b8d0508f2240c02f8b9308ca174c0cc850b02d21042018c2d5199e057c5928d8f126615a44398331103e26d46e68e5b19723ac47598ea9158623e40e38c231b46350456c8ad5127e00c20afc06f11ce215452c8299124e31d20adcb2d15b6239c15e885514b22ecc1d08903120a0b6c2ad815f017902066aa8b251972056a02ac0df010602fc592811b00920504127822d03262ca43ff8569066207e45928b290462093c4bf81410abe155c09384f7131201543ec81ad02d205c406d80810c3a0a9414a8289074a112c15a8523060633ea0fccb2d11ce240c56d849f10e60e84188896d10aa29645d9855b11b20b6c316830e81e73d3479c8eb10576027424980f31142038206fcb25049e08a2060cb2d1e9e167c06f8a19164a24cc72d8cb90dd620b41498da31a82030205fcdcd1cb632e43518b251aaa09dc35781dd0b3202fc36f8e6f0ee6093c59481b10ad23dd4041833102363ce47738049028224cc1168d8f1b2e28cc66a8c0b18c6081c43c8d410d2a06447318109015202b43ae8b4104d6355459280831972167c0fd81d9066607343548f6d03f23d0422181bd1b4620a45908ccd14320d12135cf4d048630847b18f65027a126c4f68f411012110c0de8da319d1081e72d8e6f19721a8c5928d5504ee1abc5198cd51816365c49981dd0b321b7c3b98873165a07dc093815b0321071e52185bd10e615a4198895d040e1e5416e415b8d2a041c6a08a4302e6271c55140bf964a093c59481b10ad23dd42af855701060cc46e68e5b19721a8c6aa82770d5e07742cc811b1e723b9c024814310f235040a089330d2a08b46c78cb3046228cc0c8813f1cc61bbc383874d017e3d340ad8049165206c42ab855f01062c940a18879017e3d346e68e5b19721a8c6aa82770d5e07742cc8d8f1466350434a8933196604fc37781911cc61c1c3a6824f028208b411887ff032628642b48f750662046c79c8ee70c0e25742be8da30b7232c40368ccd013a01741358b2500ba02742f889f101e6071a135cc1f097a09ac24980f30cf1056e754830d018a09ac24983e10786056a036cf4d1e721a8c5928d5504ee1abc5198695126632cc09f81911cb607742cc86ef1cc61c1c3a68ebd068a24f425e806d1d6609ac5558f631eca27b458140bf964a093c4bf814107ca049c043854113121f641b88d15017d07de5968f4f0b3e090a0e1cb2d1e9e167c13541b1964a093c11441af92da21cc3d68adb08f2296426d829f0256201c365899e831f240c4b0411b9652046c2b483310092) (ReplayFast.packedGroup 6 0x363c35881bd0f36082c35183fd0d5e109c3b286e119aa044c45786df1cde396c0ee85990ee6170c3bb82cb08ce00ac01a8ebd1d5232e45908a19000235046668b25126637346aa8c5502123ac476285c90062363c35881bd0f36082c0e981d10d460ff435784270eca1b8466a8113115e1b7c7378e5b03ba16643b985c30eee0b2c2338ee7011a3d0c00182011e6e01dc02e402b9eea029c773808c80073d0c10080b30f4a020c7b78f4f0c2e00da000c003006a0c341f481df062a172475e8ea90dbe39bc6e68e5b19721a8c0188d8f030616643b985c30eee0bfc59381d7164a355413b8a3319aa044c45780010fee16f435f8a4b15821a6c4198a49167619ac2fd872b04121b0456f400196563ce4592830d07d2077c04e831500622c9c3fb85bd148622cc04285bd062a0c341f481df148622cc4708b25013a00c40e981d116fe2c9c3fb81d71342052c03686010bf60ac458b8b5900021aec37c81cb09d5000614f8ee70b0200043d8890b02b23dd402b823901c23d3401581ac810b257c07686f5067e242c25f82b110d602ac18e406d90e6290c2de8b271166238412f40038b923af401a8ea91b9a32e435180311b1e0bfc6668b2114322c9413a8a3319aa044c45786df1cde396c0c185990ee6170c3bb8d550d4e365c499819102123ac41658ec503a60744186800316560214773806d0f62168a042c035199a32e45908a191aaa1a9c0188d8f164a09d46cb8dcd1266064408480031e722cac4398a430b923af475486a305fe28cc66a8113115e1b7c7378e5b030616643b985c30eee3ac416584671d8a074c0e885bd164e2684459860111c22c5c7738bed003e3d047ba820100b901b67ba810280bb25440d28059929e00da001cb21006a21cc52185c91d7a3aa46e68cb90d4600c46c782ff199a286459282751466335408988af0dbe39bc72d81830b321dcc2e187771d620b2c23381d303a22c9c3fb85bd03ae1afc34d8b3b1b46048c02c89631dce2fb400187b10aed000e7ba80a7011a06f460f8377183222245be8003051a0b3a02ccb270fee00c40eb869b0bf62b0435f814b10e61ed414e8833149203d201bc203010900d6018878d006a0174593803709d22caa01ac03500ba23e45938ac3006e2b74303803103ae2ca420f81bb11ca099c5968a6110620aac34185b5013e016202ecb27006e001c5924037806a2c9c01881d7164a0754561803711f223942a38adb165a06140cd84f7024e0a6c590846f093e10140b2403780622dfc4bf8d8f03aa074c0e880371eea2c940a08dcd006a2c9c0eb8cb9018a2cb44c68b291dce0f946d180d1066221e44eb8cf7032603e46a0832314320b5c0368ccd00ba027461d8a6501c207a44fb406d965a01b40018c2681a300c40e981d11652243c59483e507710316592814109ee15044fc87c3165101364ae88ff033d00de5948569033900d60f08031043e2ca407183ed006207440e9890f033207845c0821b107a2cb443c8b2702c60cc40eb864106460ef4482862916563b9c7548cb90d462c946aa82770d5e077472d8dcd0b32363c5198cd50dde170c4998d971a821a540c880c50496398c2af85571e9a017410782151eea0a6404e80e11b4632c401a80370c5a01342a885f101a1013660f8a6b01e601341cc40378062363c592819901c6078410d883d165a2e0443c89331aaa32e46a08695042a058c1988b2703ae18a459583ed03a2074c487864106460ef46d18cb100ba0a6404e80e10d22258c4828ee71d521a8c13b86af03ba396c6e685991466335437785c31b2e0644062824b1cc63d347ba89b30c9a037c0d885b301ad00d601b803482c70784018821501c6086c4bf81d103a6243c1f68557164a0c3404e83bd0786058c0f3892b0fb1058e53281e9184d038e59480311b1e3aa465c86a3164a355413b86af03ba396c6e685991642286466681070eca1b8466a86ef0b8607845c0833103323dd459381d71266064473180c51dce368c0b1862916563ce40d98b2d1e9a21e46a086b114d63ac415d8f631eca05ec24d80e282c73b9c7548cb90d462c946aa82770d5e077472d8dcd0b322c8450c8ccd020e1d943708cd50dde170c0188d8f12660644062824b1cc607845c08331043608540cc8f751d7a062c0d48b2d1e9a2d0443c8467060e35043588a6b17da02ec6768f3902c5038e4f6880901c5081e5968f4f0b3e0aea0fccb2b0c36187452288b10489072e0e5873083c32ca401881d303a2243c1f283b8838f32e434a86a7055a35020d9c5b5030906c65928db713e207840d587d88333066459441a99d7a172445741998ad206720c2cb7f1312242a09bc98f0379048e6aa8b250455047e0d480ba821b24cc3c1408d9d7a0fda041cf571ede073c2b581cd092e08142e48446806300c45938083000e2c92041cb25164e020c04680310f222bfc086823b165a3b9c3f4811f14c2048c592808300620234593810d1dce047c57f8791132e08ec59685ad093e20a459041238fbe0ecc1fd8339093e20a4590411f9cde1b7c72d8cb90d462c946aa82770d5e0774021876d0ee6368c5938083011a00c42748b2b0f222bfc11d8b2d0b3e3d3c4398f39136a1fa47ba8bf30fa2207c5618ab91a823aa449986950b8604fc65981131b560aec758810900ce24fc21c8ccf05e61e9c6c78db910f5)))) (q (q (ReplayFast.packedGroup 6 0x30604e80bc80373ce45958f4d165a006c1f48a7d0cf101f652c8adb131a26d43d68ac10c52198c04188e515f20714482807d0ab6303a041ca5915b6263456080c511ca0c8c04189dd0392267a041ca3b10e612fc42f80ff10d901b601881d7006a29644c68b2510e62c9c4da8b7f13022cac560862915f2021403e809d01a901260188d8f164a32e43518d5504ee365c6d18dab00d60074593803500023aa46e682ff1466335408986df1cde396c0c185990ee6170c12580b31eea2dfc4c081d71e9e0124097837717de042475882590182167c06b80351d52373465c86a30062363c17f8b251aaa09dc5198cd50226365c6d5837717de042475882591eea21cc36f8e6f1cb6060c2cc87730b86092c4998b2703ae1eb4560898303ca3b9c2fd8171010609c46a08136809300c46c78b2519721a8c6aa82771b2e368c6d5806b003a2c9c01a80011d52373417f8a3319aa044c0598f7510e62dfc4c0893300923d3c75480350dbe39bc72d8cb90d46363c0c185990ee6170c1258b270062075c0968135160616dc5f781091d620964060859f018a3ce47738292809303442cf804900d628ec18a885e8093035c758810917de1b540248db71b72195434a8ccf0f723504095806d14a205fa06bcf391e9e3dd401a8ea90dbe39bc6e68e5b19721a8c6c781830b321dcc2e182ff164a355413b8a3319aa044c773801a81a312fc4398b2700d62cac5608983062a0982062c60110e626d43148a3b16760bec57c89a70616106a060cb2b1e6e18a46478024817b296443984bf02560352059c1d303a21ec41f481b4811b2c940d58ac480ef0abc300813a80d700d47548dcd19721a8c018800100d63dd403b8d8f05fe08d43708cd502261b7c7378e5b030616643b985c316fe3ce45958b211dce21cc4b68a19199a2c9c5928d5512660504083817702123ac40608d05131a2b6c42a8a5900be02345908001006a01ac0188dcd1eea01dc6c78f39164e2cac7378ea90dbe396c65c86a3030616643b985c31dce333417f82350dc233540898d55020e2c9450c893302ee04240608d0500be3ac412c8b4110e625b426d814116fe167c09384650ba621fc0d5845d0b6e007c3ce81bd00ba059c282408d9e9a117c23083a102de006c09482af1ec61d4c0d14077964200040358ee7006a21cc7ba8b27093e28646668ea91b9a1b7c737803103ae396c65c86a30f5a18a44c18b251aaa2be413a8933020e1abc3b281dd0dc2166466a87730226170c125817702123ac412c808d00ee02145968f4f010605c402e8320811b00d47548dcd19721a8c6668b21143201ac5938001093e2c9413a86af1aaa041c3b286e119aa044c12c86df1cde396c0ee85990ee6170c1258ee71682119c01881d70c522be44c18a3b15821eb443989b51eea3cdc0758271037a01742de87f70d7e1b043358c5304f609340c082690bd902164c187ad10e626d424f896d08f221b40d7829f06160bd2041cb25028228ec3608a2b030214ac5e6406b9d5200d436f8e6f1b9a396c65c86a30062363c0c185990ee6170c17f8001164e08d43708cd50226053c0e881d30f622dfc590896d1d5237340eb88731dce01ac5958f390992368c6d58083165a3d34682898d15b6215452c84db007e2c9402f846108be0e840b78bef02520fbc157810910fe06ac3eb8eb1095e19e454c801b0a4e0eac4724083863e2c92035c873136a127c4b686290f5a2b044c18af91442284c3b58901053e1ae459a806b11b60c2c34281b880d725b44368907020a2cb2015cb4102062caa000c02b07d2172475e8ea9006a1b7c7378dcd1cb632e435180011a820ff435781dd0b321dcc2e18777061a00c45928d5512661a546598d8f0dc215bc66a86d5022604244578eb105963b14233806b1656074c041802b0062074c0e883e90f6206d2041cf75045e00a4773819480532c9412b8a770052057a035c5c91d7a00d47548dcd19721a8c0008d4107fa1abc6aa8695164a24cc65986e119aa044c45786df1cde396c0ee85990ee6170c3bb802b1b1e15bc36a81091d620b2c233830d07d200c4041807703a601ac01883e903a607443d881b480d73dd47738bed02d23d3400e815f0a822f2c0354083930628ec0158315006a0c341f481df14922c9c5608001164a350465c8d550d2a24cc6e683fd1966363c2b786d502121a8c35786e119aa095c4c085c91d7a3aa436f8e6f1cb607742cc87730b861ddc01881d713522a7409a860116061cec6d1857903a2074c04e8cb11422307c5968f4d037a0ee430b89490179017659289331aaa2c8450c8ccd1a82373465c8d8f0d6100ae2e48ebd006a3aa46e68cb90d4600046a083fd0d5e2c8450c8ccd084e1d943708cd5022622bc36f8e6f1cb607742cc87730b861ddc59289331aaa31540848eb10596119c7628d8f0d6206f43cd820b00562cac79c8f410402254412e81cf084a07343548f751d7a3aa401a8cb9164228640008d41199a2c944998dcd1aaa31540848eb11d8a17240188d8f0d6206f43cd820b0d460ff435784270eca1b8466a8113115e0b2c0158f391e820804595895103a6074436f8e6f1cb607742cc87730b861ddc23381a51e9a1e2c7ab81cf0ad6073424b82051dce0232015cebd1d5200d465c8b21143200046a08ccd164a24cc6e68d5518aa04247588ec50b92) (q (ReplayFast.packedGroup 6 0x396c65c86a3030616643b98ea90b860bfc593803103ae18a479c8b2b1eea2c946aa82771466365c66a8113040e3ac4084801f093e21cc4da85bd14862d6413d82f1103e2b642d782ec803f35044998138800700041988031042a373401a86df1cde2c9c0eb8e5b19721a8c00186071586363c17f81830b321dcc0128c7f06460b245948ee71eea165400f8029136a21cc4eb8a591a820c1479c8ad315ae2c946aa8a33048224cc34a8cd51816318c02380a9085200ac2a38035170e2714666802280572e2c469805f067500966e680311b1e074c0e8800300020cc459381d7004a3dd4594801f1dce00a479c8b2d006a1b7c7378e5b19721a8c0c185990ee60bfc5938b251aaa012413b882d1466365c6a08cd512661a54605819103ed00a64da8ac30c0e257419880750dda0bf40268a5f061602da012c0010ad22ca200fcb2b108201d451d898318260a3a001c5c91d7a3aa401a86df1cde373472d8cb90d46363c0c185990ee6170c3bb82ff00063dd40008331164a355413b8a331b2e335408988af003e165416b8d4116563ce44998695085206440848eb105963b9c0448bed0b3e3d047a68ced0279008e7a6815a803f00d47548dcd19721a8c6c782ff164a355413b8a3319aa044c36f8e6f1cb6060c2cc87730b86000c7ba80010662008c5928933165a049c7a78ebd0b9200d47548dcd19721a8c0188d8f05fe355413b8a3319aa044c4578d970dbe39bc72d81830b321dcc2e1877703a607440018f7500020cc410d82150dda14ac4fc887f0fc2007c08381911dce047a011cb2b1e723b9c0e1401f8a82027402b8022800700042b48b2880032c940a08001000623e401a8b271586181c01881d7165226d443988e515b22b545bf8241003623e401881d7164e2b0c4728adb165a00d44da8ad90c0e2b54120887312da24d44ca401b925e24d46a382988007006c5928933028200d436f8e6f1b9a396c65c86a31aaa09dc35781dd0b321dcc0188d8f146633546058c631b2e074c0e88b7f164e0004561860712ba075c59489b510e63b9c0018f75003e24241128981046e079439d802b16563ce40168b27006a00044ae801b136a000c561803103ae181c5bf8b251652007c4c0873b00563ce459581e50282089411b809d07d224247ba898d12661b7c7378dcd1cb632e43518d5504ee1abc0ee85990ee6363c5198cd51816318c6cb81d31d7a20b42be8d410b721a5430a81910eee398c08480ad061a0084014832f0786028c7a6853f09260092016cccf008a01240e3890b06e23d340c8831d01560bbc3a2853f007100ae16b82fd15f20c2a00fc0031eea0004593801b1dce2c9449980350dbe39bc6e68e5b19721a8c6aa82770d5e07742cc87731b1e28cc66a8c0b18c6365c75e8b21199a041c416819100ba398c08480a9037a12f40568eb308862d047628467003e2c9c4168d4114323b9c01a8a5910e6363c4ae86df1cde396c65c884d014e00fc6d188f0803f1724015400380622ca40e981d10f62000c1f483b8800700c40e881d3164e000459487b100363b9c5928933006a1b7c7378dcd1cb632e43518d5504ee1abc0ee85990ee6363c5198cd51816318c6cb8ebd164233340838a19105a06446a0805d1cc6042405481bd015a110c5a08467003e396c01a8e6f1b9a32e43518b251aaa09dc35780311b1e28cc66a8c0b1266365c08381911cc6042405686df03ba16643b98c6301520004593801b1dce2d042338b29164220b402e81bd0886350450c8ccd03a2074c3d88a5910e63af44ae8617109a00fc6d188f10cd23d0c00182011e6e3db43af8058803f2cac79c875f1e823d3410089511eae1e2c0e78037084a3d8c7b281cd093627b424b88090eb2368c478401b9e9e2cb45928933028200d436f8e6f1b9a396c65c86a31aaa09dc35781dd0b321dcc0188d8f146633546058c631b2e074c0e88b7f164e0004561895d1652006c4398b25165a049c2a084ff0f62069421e84e7005a312c59580e71946069c42682af188e007a00dcf7500d600d44398b2700021b7c7378dcd1cb632e43518b251aaa09dc35781dd0b321dcc6c78a3319aa302c6318d9712ba039442682fd1a82236c34a8b031dce06447318109015202b400d8443037a307c6d18cb080d72cac79c859f009220b46a08ee70d2a06441774049964201141f4809d1299006e5a084670035007e15282970a0d00060008b28803703ac13e817080033aa401a86df1cde373472d8cb90d4600c46c781830b321dcc2e182ff164a355413b8a3319aa044c6cb8b2716fe01ac4c081410002075c0598f75003600c40358b2516fe0074024801f056215041f4809d07720e2405581ff08d5007e01881d7164e00d4000806b16fe2c944c0804900da020c52c801d10e60504112807d0062075c5938035000201ac5bf8b25130201247548dcd19721a8c6c782ff1aaa09dc5198cd502261b7c7378e5b030616643b985c31b2e02cc6d1806d0106167c773898d1b56049c00e8f7510e626d40a08225126604b409a8601160616dc5f781091d6209645a0801f0f3a06f42a08315013a307c0f68cb10f821a540e380810e7635046678af915721fd203ec4bf017a241c048805f0c3a174c232811a80372cb44c68adb1dce0c441d0812900fa368c6d580c11d5204b409a8b0317de0424758809d0035) (ReplayFast.packedGroup 6 0xa1c02182c710521504093824f0ee633545908ccd03e62864594801b165a075c592882916421e544398a4316b2271c4e589f913e605ca00dcd411266050462a89f3169608dc6318b250282093c59681270a8221cc000830d003628ec4c189c713f2022c3f08297019a0a141c280f107b60f9c1f9402785c21b52012cb2b164a134c00e8d4c8033009401186df1cde373465c86a3164a355413b86af1266363c6cb8a3303fa33543b9802700322ca2013cd410d2a15bc36a8b4b18c62ca400dcdcd19721a8c5928d5504ee1abc59680011b1e28cc66a89331a821a546cb856f0daa2d2c59584d30282167c79c8f4f061a04842388f7500361a1c1f4801d18022f4404c80c9071a22446948237046213d426f8cdc80370174732807f1dce045a00cca430fee00040128b2b09a62cb4592814110e60c34014899b0032181c2fc882d0e3e1c5c59084f904ae0fa434b801a80332cb401280011656134c014899b0c26265c2388a430fee2c940a0828b10e6006427c87170d820aac2fd87050a4e1b4c5f3821880332c945968001165604847ba8dcd19721a8c6aa82770d5e363c5198cd503fa167c79c80231e9e009c773801880532c945968001004a2cac0908f7514861fdc6e68cb90d46355413b86af1b1e28cc66a81fd0b3e3ce401188731e9e271c51387170bf2009c7738018804f2c9465c86a31aaa09dc6cb89331b9a15040c880cf020d0096594802310e6009449d8a5f1306207c61b8f7500020f245968ac10a8628ec59289c702821b7c7378dcd19721a8c6aa82770d5e07747a78933019e041c65986e119aa0d3c123802708e200a4093824f13f2120402087d70dae242c4e7894b041e15da014c001165a0a2c59289830792200c191888316861f845d240279b9a32e43518b251aaa09dc357810719661b8466a8b21143233344c1880315822abc51d8ebd1e6e009c4c18a3b158200042de87f70d7e125462986f90f8e20dc13286651691009e6a0805d18aa399403f8b4b012602b463181f11dce045c05d8f631eca24e45f689f512ba181c420810b051e2dcc3ed40258002260c4018323140d008e41580008037300469440018062000410f803103aa0004593803103ae006c0118025164a00ac56d88730d662bfc1888c5d09c6093c28683fa804b00040118b270062075c0128ea915861082012cb250002008c0138031164e093c5968127026604bc00d84e916562c5c4398f4f043a009459287e90b7a1aec12a86fd148614ac64e8730804f2c9400d800116522cb459384e916561d7c168803109ce049c127887f004e242a011c02303aa00c2011c87300022c9c592803103ae00d43f4801b004600ac56d802901622bfc127802d00662cac2648b25028a29644c683c508be12c425b890713f604a454c84bf18de0682016cb25028a049c27f805f10e634140168b2080572bfc11d4029804629645928035003600040158031164e00a40198877004621543f481d70a9e241c4b584bf0c02137457f83c507f6070462e402b80022c9c5928029006600d400d802310aa29643b0854e80532c940158b2b0ebe21dc000803103ae2c9c01a87e90036008c594812700522c8412d802d9656100459284e71186132452c887f011a017c03b8c568057006c00084e9164d00a6011801b00022c9c069896d02ad008e01881d50046000457f887300362c9c3f4803103ae25743038add11f22904561859104ce2cfc53080510bae02fa011c0231d5200c40008b27165a006c2748b2b0b3e3d3c012821f0fd22bfc592824f024e2cac4398b290b7a1bf452187d109f208740e8823f13362984171887f13f20464590805702ea05b4253832d04a5009601a86df1cde396c65c86a3164a355413b86af03ba010c3b687730b86368c4998f75003600047738b2709d23ce457f89b510e61fa401881d71a821a54659813f1b56044c15d8eb10212363c0478003093e25c43138bf3103e019c6dc86550f4e0bca011cb2d164a139c593801b000213a459584011d5232e43518d5504ee1abc0ee803103ae1fa457f824f024e167c01a8ee71e7221cc5948f4f0dbe39bc72d84c912660514461887f087a34fc2f4805f00ee12fc48389ff141e0b144fd85010e4231dc6c7816d1b2e28cc6a0876d0d2a1dcc2b785c318f2302c6d180030c4e398c73b823d07562f642a3806500a60d6200fc87311be2944483401b80022c9c0038b24800300c40ea800080072c946aa810c800300d4593803103ae000410a833100062ca4439801b10aa190452c80230662075c2b4862916562b6c4c689fb057a29142ca8641120a240c1918b2510e62ecc52c88550436083c10a8d0508f22e2c02f855b05b6225c44e846508d6174c4cf8b5503f212141228453050605ac485802f0fde02541d88d16803700c4001800106622c9c0eb8873136a007c4ae8607158623e45208bf3167e239456c8ad50482006c59389b5006a127c33283390b661e040bc401b806a2ca400d8b24803f00d436f8e6f1b9a396c65c86a30062363c0c185990ee63aa42e182ff164a355413b8a3319aa044c000833100062ca42b4801f164e075c3148f3916563dd477382071d6204246c78b2519721a8c6aa82771b2e333c5908b2d03a6373400e893303221a9c077861d008a150405a890a80470cec4938d24803f3b9c01a86df1cde))) (q (q (ReplayFast.packedGroup 6 0x26124825d0046109400481cc803307ec124800f804600941314009804a009c2cf8f4d124900160028009001e1584594400f801212940004009965a00140048b2b014a2ca2004c009164e00145928b29000e15940ea824f0451003636f827e80132ca4002856500620c5c00083c907ba0afc1618877001a2c8468c8b2d03aa260c0528b27164a093c644809f0c5e1e4457f8009104605040078aff164218bc4e38a2d14721c3c38687cd0b0e09cc340400f801e0062018c005165215940ea8b25049e08a2004c80d001100b62e4816080571a8c13b8b24804f3dbc16f40259eda0b7a011cf7503b1007e6318776803b3344759401980962c9200bcc07165100460088016802710ac123400d800a0da40004005964e2c940118b2d000200145958b29058600a2002cb25001a004c3f48791049e007c0118b2b165a00042698019004a00144cd802d003a23e43038ac30442009a00ecb2500462cb40028999002629844cd8019004a2ca400683310fd21e44127801f000200ac3ef821f00720ecc293801d120a161c30f8816805700044cd802d1332265c5928b290d0e0f24595828b024e134c3f487910e1e051c2d68587055617ec38f8451004e149c5f384a704f22f94087845b0141009e09389290e0a1cec08a8865006d001659280250002008c5958b2d00260064594868707920a2c00683310fd21e44127812709a62fcc4fd8ac3157a2ae40988be9022a044425386db17ca0d8c19a8737004e21cc40f800500460004596801300320094594800d06621e445f98ac30e1a1c3c2c38042800b19c4379820d115622b42958a5f10a602bc322887f03b60a9411980cb102600141d48b39009e09bc5d584a8804f023435040259652004c3f48791001a0cc45928b210032127c31780250fbe0ecc01383fb0671009e0118b2b0002004c3c8800d066200645f989fb1586085a012c00100261e440068331164a050400c849f00462cac145824f165a134c386870f0b5a0ce4599858703762fcc5f48131004a25b430f884f132a225439a402582220f241458b25024e054c02d87d9094e05ac01d8148803f2c940118b2b165a009c00986fd0002003419887e90f2200641458025004e2c94127801e804b2c8459483c90d0e1f444cd8a61036e0ecc10f8087032e129c48285fb10b6009404f801d008e133200ecb2d155a24a400e4027964a00040118b2b165a04845944023802613a400c400d800200340308b28803f2cb40938022801b006400984e916562cb40008b29164a0484590862f15fe093c24f87e90f22003400f896d02821c3438785ad0b0e187c19c884f132a225439a401f8fbe0ecc00987e90f2218bc57f87df101a201400c849f000225c400f8bf30ce21b3c45688ab0d1e1922011c01900262bfc24f81f48037181c316866510de2604173401396522c94000801b02820f241988577057e0b0c608400f91f215244ae8aef12a5003659482b900260f2406d800f029a00f400683b905ca052200dcb29164e006c596802b165600045928687008100761288b2b09a62cb4592801d024e1a1c24681f300f6049430e82810bea182414882a48037373465c86a3004e00645908a19199a00bc14380310f0a3354123849f11f22cfc773896d1cde368c596802b1656167c79c86070dd63d3c0008b251aaa24cc09081071b1e006c7ba8023169601244cb833905c619942e58d4100ba39942c78093056e3acc039837712ba210c037860e8093009c00c8b21164a00ac5958b2d000204840a088f9167e2b0c5ec8bf315b22b544f987ff093e187c30389b51482207c3328cf4808f01a4566403180562cac0a18b248057006401388f9165a2cfc3db8b3d03ae00ac4148b2480571e543d5829f0c3e2b5456c8b210cca172c5928b2112da23e4561898318da075c1278127028200ac4f981eb10461ffc04f867d09761a344d787bd0dc5009e5948b2d00622cac0138001164a1a1c014404396562c940438687094e0074269812704a20a2c1e48bd900f6184c01c8527100215140eb8071198a01e2020c471042500e65928b2b05160f24269801d0d0e021c25381da80632c9c00c8629004e075c5968829164900ae0a08569177d009e5938dcd197233345908a19005e1a8c3c28cd5050e006424f8ea9165a00045928d55049e041c3b28027000215a425240278072350402e80271cca363c38e87070e9a1df40158087006200a41548339031a085c1bc830113f500ae6d18d551eea2cb45908019143233347548dcd1e9e000465c8b2b1e6e3b9c415858f1d62031c15d802b0f3900a6238824f005100e65968b25024e093c2a08019093e0004171814b008211c401c89fb03ae1e4c1808c3103e6187c04d8b6902b214ac69f84810239010659281270a822cac3148a3d03ae1e4c180867118a607cc2c3861f06f60b645ec89c71a7e06fa01ccb25049e1b0c1b6836f093200c40c6403783de34e201ac251013a12642a083e910521a1c0f14029805203a2018c24f129622dc50f402f84ea2c92015cf631eca232c247802a805b2cac2698612805727d44048072804f24cc6e680268053242c45b401980322c940038b268033006459340239cde0b3200dcb2502ed0066592800100320cc402a8b2907920c344a583b6803337345928cb90d46355413b8b2d004639bc36f801903ae) (ReplayFast.packedGroup 5 0xc5c1ee88630d8e21dc0578a5910aa2334436805f00662c941278127075a002a003c003000e2c92001c00500022ca41e4800f000621e401040039652003c002800d131a00041e48003164a093c0a08687001215b4473831b120a018c52c8873057a2ecc3768b0f113e30fc436890701aa02bc02f8151012e02441de80d905b60afc545400f8006003c590849f000220ac002898d000211e452c885510e6061c5c586f90d8222542c3854a801f000441580111b9a32e43518ccd1642286401782870f0a33546a08427164a24cc05c871d1b1e003477380031b4600140008e6f1a0a11e40078a5910aa1b7c4398b4b1aaa01742e280251e7200fc5c58ca91d5201cc44f827f005a32943ce82eb0b161d7412c803880232c840018001165620ac007c005031e11e452c86ed17262be4042400d965215940ea8b25049e08a2005c24f02821bdc00083d503aa001409380c308d6174c43f83090fae11743d940098022332a001cb29000600044158873000a263452c82f7164a061c0ae8017061a0f2400c8ee71b9a32e43518d5500561e1466a8e6f1b4628640108ccd01f62d2c4168ea909de06a45a0800b0026172475e8cb708ce00243898d8f05f2048c01f8c1f006e009a004c5891649000e0008b29105621cc6aa800514b20c345928da31b9a32e46a089331b1e000c004858b113e003402e8c1f07d20ddc60c803108d22e2c06e400d9aaa002c65c86a300561e140008b291056373466a80130dbe3af42e48e6f1a821a54592893301722d2c00f8ee7000a00242b682d71e721d74595803d10e629642c588ab113e26342ea85570abe363c654800d03522d040118b1b1d8a329400e8ea90c0e003c01a81011e9a252c01d850319ce03da007c30d1b46001465c8b21199a28645c580730062233c01f4009807a35540058cb90d4600ac3c28001165220ac6e68cd500261b7c75e85c91cde350434a8b25126602e45a5801f1b1e0504439800514b20c341e48ee7049e368c01080170032333402e8a19195200340d48b4108ce003c0148f4d00122c6c762801d00e600fc46786c6801f28646c788730dbe001452c8cb91656003c58d8ec5194a007475480730c0e2574488801b108600fa01ecb29164a05042b285888063212c1e3838d1011008e01182491e9a09742cf8030804f3b1458d800f001200a47a6402595b626342518226804733b43c58023066607340128b13004d006659482c3076d003e5958f370c2e0062004c00919da3ce43c58617001d00ee61081fb0061005e5948b21008a00ec0e8801680772ca459080450446055400b40399682002201bce6f01f900c6011802505d1)) (q (ReplayFast.packedGroup 1 0x2c9c001800915fe001400387910312263456d8b290002107c1e484e916562e3c67c828b06c605f41b683bc80132ca40038003000a00042b28b250792) (ReplayFast.packedGroup 0 0x2c9c00080151649000600180010ad22ca2000c00100062ca416087548007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400a00000404000200000000000000000a000000890200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400a00000404000200000000000000000a000000890200004000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a00000404000200000000000000000a000000890200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 55, 59, 85, 87, 157, 174, 182, 205, 207, 218, 235, 243] 0x808000400a00000404000200000000000000000a000000890200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

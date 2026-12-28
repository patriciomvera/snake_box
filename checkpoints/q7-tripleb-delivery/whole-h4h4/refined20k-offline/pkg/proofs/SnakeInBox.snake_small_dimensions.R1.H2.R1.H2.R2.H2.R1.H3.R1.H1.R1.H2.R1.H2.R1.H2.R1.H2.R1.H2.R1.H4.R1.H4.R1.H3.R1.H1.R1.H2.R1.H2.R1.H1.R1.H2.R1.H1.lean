import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1887092ac)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f841) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x10615d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x10f195) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7)) (.fork (leaf 0x17a2c45688d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b5)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x12622c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ec35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846f8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f470881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xde19c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e434859) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1b21e42c857) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba3546685d)) (.fork (leaf 0x15623c45883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c61847)) (.fork (leaf 0xe61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0d416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3446684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021f43d85d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18bf102ae)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de344678c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x18620c21803)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d853) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c31847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21842c857) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e851) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x130830))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x104139) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5b036)) (.fork (leaf 0x17a2b45282d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be3746d89b)) (.fork (leaf 0x102a03) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59893) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bd)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c434851) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744a88d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b21642a849) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2444688b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc33857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56891) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12e25449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x610a212422843084)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d452895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15787e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043e841) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc35863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239464869)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c6785f)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b45582b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d236464889)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45b839)) (.fork (leaf 0xc21642b849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc2a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e63ac71863)) (.fork (leaf 0x11018f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ae35469853)) (.fork (leaf 0xf61d439853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4e01c)) (.fork (leaf 0x1622b44682d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744681d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b9)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10f18d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466851)) (.fork (leaf 0x1021c436851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e42c839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21642a849) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1962ac45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619c31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722844c889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x79072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18ff1862e)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220438841) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023846f8dd)) (.fork (leaf 0x19a2744680d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x108a0f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0xee19c31847) (leaf 0x123816))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623445883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742a84d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x6604c)) (.fork (leaf 0x1da2f45682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6989b)) (.fork (leaf 0x104a07) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59833) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x63e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c428831) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5)) (.fork (leaf 0x1da2b45588d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c678cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(finish h)⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf617c2e85b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1c61cc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ba1742681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc31853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61b43582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2d44a835) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x188f0a2ac)) (leaf 0x1722dc598a7)) (.fork (leaf 0x1ae1642b817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12689c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10815d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a472869)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45788f) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d439835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae35469893)) (.fork (leaf 0xf61d439863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x87)) (.fork (leaf 0x17a2c45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d459833) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b7)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2981b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10e18d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234466891)) (.fork (leaf 0x1021c436869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e470881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e434839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde19c27847)) (.fork (leaf 0x1622b448831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d22e454889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xba1542681d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746684d)) (.fork (leaf 0x104169) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43d83d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18c7112ae)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c841) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12222408809)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x10d1df)) (.fork (leaf 0x15a2744680d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xde19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457831) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842c851) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x5d03a)) (.fork (leaf 0x17a2b44682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21e434867) (leaf 0x12581a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be3746d85b)) (.fork (leaf 0x10317b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bf)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21642b855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19a31461845)) (.fork (leaf 0xbe15c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d639471863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10e1d1)) (.fork (leaf 0x1021c434831) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13a2544681d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xe619c31823) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742681d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61b43584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1578fe)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be344678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c234467851)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c23827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457891) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1922a444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ea1d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439833) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x5602c)) (.fork (leaf 0x1da2f4568a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2744681d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762dc598a3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2644a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1341680d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2581b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436831) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21642a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1c61ac33863) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578ad) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a22c448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b3)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x20220430841) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c632c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b616c2984b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x1021c437851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6334658c3)) (.fork (leaf 0xce18c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623c45883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae324638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x121812))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422644a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021f43d86d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642b855) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d632c5586b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba1540e815)) (.fork (leaf 0x1de2fc5788f) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742d81d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x85)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a81d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc35867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4578a9) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045f8b1)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x16625c49883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f879) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x892131c173046907ae0f5808e84bf2dbc1b78b9b06e502565b888a7143225a458982548123001404a80910605096e5b8898f184e264212ac98b16e1094e122823c80c708d411d80630483091c07c423f8352103c119c9db13c203ea118c18d03b108be55a88d1154508b61748b6e80db01b45b7422b85c210b4207422980c203e2113cb6b0e7a1fcc41f421b8fd21f9c10cc8cf01ed08464be88cf140d048635f897f140d00ae42c883e804f27544e880fa804b00941088027006600ac090421786da2dba10acdaf1b89084e6fd824b1bf9084624d8b6e841f264c5b841119f8a04447e340359e3e108c790402b80562e9c01a802503b62dca106c3a50b25082e7788f0684133d6c0858f5c84073f9c10142058962163a0f8c1f11fe1080e0f88fee8403234c47c41ff8b322f142c741fd8b4a07b42ca41fb8b4a16520fcc6c5141507ce3db87bb170107c67f581131fd9079e3fa87f301ed035e06b80fa83c32c945958b80835706ac5b841db96de07645e9836c83b30dc45b741d58226175a0e8c59316e9072e185830501e9069e18b81a6839305d426941c78842107407c41c58de22d920dbc5bb0b1d06c651d8a41170106a64e381a8835f286c5098b80835b0f0c1e280f4835703ac4c781a9939603ea0d3c30f01e906962dd80b10469068e2c7819d877e0ef407a4195847e2ee411d40eb96e2262c075898e83270ecc1d880f483231254251818f92ba282a0c6c37706fa03e20c5d00d203904ce0998e60831304cc72f4187826639720c2c1331cb5060e0998e58821b04346b94181821a35c20bfc10d1add05f60868d6c82f704346b54127824e35920bcc1271ac505de0938d6082e3049c6af416f824e3572094c1291a8d05ae0948d4482d304a46a14165825235020afc1291a7d05660a18ce682ab050c67241538286338a0a8c14319c1053e05e8cc4827b04f465a414d827a32ca09fc13f194d051609f8ca48257325c0a2812b1911052e0a28c8482930ee407a414785d20da20a0c0ff0d1e25ac34341339caa000472b413196ce1ddc5fe8774825b32f465f80a78d36029c5b841299a76041469e41279ab2356c092c17716e5045e6a48bb31a9504366b381091ad102fe3638b6a8017002c68b8d248017051c05f814319d204bc66d8141199604f465d810d024a049c094812d022e002c80d90191895002e0058c58822f045c633412d826231c2094c12d18fd049e0948c8e824b049464f410d826632b205fc143025e02f409e813f19fa33fc6758ced19ce335c66c8ccd198e32d4653810d0256049c6438c89190631dc05f8c74821b325c0868c90828f344c6804145828a31cc07e8c74828b049c63b414399ba041c66f412f817a050466440bd82860514097812b024e326464d8c93190e32246418c77017a31d20a2c13f1951050e09e8cb68283050409f81331955050609e8cb8827f32840018ca2827b32bc07f8cb0826704940978c9c824b04a40928c8c825304b40948c7c825b04c40968c6e826304c40999019202e3122099c00b18ad04c608b8c64825f04940958c8a824b04a40928c7a825304b40948c6c825b04b40979017202a311a097c00b18a904b608b8c62825704940938c78824b04a40928c6a825304a4095901520263112095c00b18a504a608b8c60824f04946348127025240448078c408253002c6274127822e3172092c125024e404c8088c42824f002c628412598be045e5b08c5a80172d74626400980122fec005411580122fe4005411380122fdc005411180122fd4005410b80122fb4005400780122f340054005800a2e440034109800a2e3c0034107800a2e340034003800a2e2c003400180022e24001410580022e1c00140ff80022e1400140fd80022e0c00140fb96c62d7c5be40f996c22d745bd40f796be2d8c5bc40f596ba2d845bb40f380162d6400440f180162d5400440ef9686002a076c8c1000d03ae45e800681d322ec00340e7911e000a072c8870005038e396800681c31c9c00340db8e06000a06cc6ff0005035e35b800681ab1acc00340d38d5e001a068c67d0005033633a8006819719cc00340c98ce2001a063c66f000d031633480068187199c00340c18c5a000a05fc62b000502f631480028177001c3128004814b000c30c80008147000c30b80008143000c30a8000813b000c3088000813717dc00440978be2002204ac5d5001102462e98008811b1564004408b894e0022044c3010009021e17e8004810b0bec002408385f20012040c2f7000901fe179800480fb0bbc002407b8556000203cc2a9000101de152800880eb0a7c004407383260012038c18f000901be0c5800480d306240024067830e0012031c185000901860c1800480b7033400240578196001202ac0c9000901460638004809f0314002404d81860012024c0c10009011e05f8004808702f400240418176001201fc08b000100f604480008077021400240398106001201ac07f000900ce03d8004806301e4002402f80e60012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4f46aa43c1829636421dec14b1b1d05667fb815883e33fa40f8429f9fb20a7a1dacfd7053d0bbe7ea82ee87573f4c17741119f5e04421d3cfad02210a5e7d5829685473ea414b41899f4a06220c3cf4d030d06167a5818484133d2410482a31ea908261048f6087473be41cfcee7073b3b441cccebb072b0a64752417f9ce605fa0bece7102f905de7378176854f39b40bb42a59cd205c214cc007054a0a9c73382991cf50a9e1538e88854b0a9474b41339c6e04ca0b2ce3502c905467198150856b38c40a841839c5a0532003c38d0306001c71582b51c79001e0038e4a871b38541c4cdff06ff37a41bacdd306e7370c154cdad053736640bdc15f1b0d05be696814482bf0a8414d817b02de3534695815e85370a6c6bc42a19a320a766778d04825b320c096418b990204b20acc18b02b20a74801415982b2402a0c5c18b05420a7480042a182b24022088c1111f860a847dc411182223f3214bc2971f820a847db429782223f2a0c4c1891f7e0a847da418982223f220c3c18705463d620c3c2091ec906160c282a31ead06161048f6282ff05fc0c282991d0506161538e9082ff0a9474f417d82fa05fc14c8e8082ff0a9c747417d854a3a720bbc17702fa0a6473f417d854e3a320bbc2a51d3505c60b88177053239f20bbc2a71d1505c61528e98826704cc0b882b51c8905c60038e5282cb06240b282b51c8505960038e5082a3061c0a882b51c8105460038e4e829b06140a682b51c7d05360038e4c8297052c0bf813f1aa205da0a5c29b1af905160a2817d02e205946a74145853635ea096c151052e04b40a6814502960aa21b8c64b16c9068e5ba85b9034507ae07f80b103d50a46553854916dd00060008290851f2d9c3dc828e84cf2d9c55b87190eed0996122816104ce0992116cb7315b608b426e436f86122dba1b6c6cb0fbe05020dec417174e10420ddcb6703762ec40de436b96ea165c5f4859286d321045b540cf820e033a1b3c59716e90d862c78b7486bf134c5b9435b87da2dc21acc0011121045608a85f486af1bb45b243558dde2d921a9c84316d50d4641f8b6a869f26345b842b780020ada1a6c98f16e10d2e4808b6c82af04140ab434987de2dc21a3c3f116e10d0e1fa8b708217042c257434187e62dc2047c0ff011d0cfe1a78b6c867b03f401b433b869a2db2181c00506050ce626e8b72866f136c5b941c183822d9a19ac1bb16cd06fe0df8b6686670414382433186d62dba197c35716d90cb61aa8b6c86570d445b643298eee2d9a192c77116cd0c8e47c8b6c864304545a2431d86e62dba18dc36916dd0c665808b74862f2bec5ba4315908a2daa189cb0316e90c3e57f8b74861b2bf45ba43018b222dd217fc0ff0d0d0bf64208b6a82d320f45b54009801217f20a9c4e109ce2dfa09fc16916ca054c6808d331a2e346c683813f19d602fc67641539a2e054a013cf1f004e3c8217dcb6b107e306442142f996d6216411341b983722d9a17bc31d064603d217ac0df01ba03d2179cda90f7a36aa178caa7185e2a82154c2a91929054e0a98d1e853f0a7c7f042ef853e3f7a096c12d19810a5e14b8cd085db067c0d0814885d72db4025803b06a10b6e1838b6e85b302dc144823485af23ec5b642d59f763ef42a48b7285a7151429b8b7e85a3229c4c942cf9d9a0dfc76742cd9bf6208c6fe42cb9e3e273479042c983fe127c08d42c79446084450388d501ed039650380e504a90b165b6834f01020d4215fc7c903ca03ec15cc00501f10ad671d81ff1c710ace7048e0b1bf637f46f78bcb1bcd0ac61a98b6c855f2dbc183849504fd0ab64e489c5170106de0db8b74855702dc2e2823483ff21dc5b5416383fe2dd20aac439139a2dc20a7c36f16dd050e3ab875901ed04be26b8b72825303f431b41278ea61d2c07b411782c61c645b3410d92d6259c07b40bd883e106c5bf400b822e0aac0868127027a355c0948155029e002c05e812f028634dc69c8d01055a33b46948cbf0da22d92156ccc519b20ab46758d2702023332156cce719aa339467d8d0f1a2e34820a7c14f19ea340468541559a0205546878d23001634e2155c29b1b01045e6ca8d930556360c08b8d84855704f46a98179030205ae14d8d7e827b05ac15581531a4604f40aa8d10855734d40a98d171a3d054e09e8d0b1a0104fe0958cf0827b04ac0a78cf68257054c15582ad027a04fc154812a855b04b466142ab852e334a154cc9100da324a003ce47000e3922153ce85000a3a1a152ce9311ce3a52151cf51093e3d3a150c2a11f662b247d842a196da0a847d88acb1f650a865b38fb10a623eca14fcfdd04e23f6a14ecffd022a3ffa0acd0050012401a0aac14f19f6056414b812f19ad053e0aa829d025a053a14ec29719a904b60968b64853735d45b5875b1aed0a6673c8b7305da39da14bcccd0172333a14acd271a521bec37c80fa85272db446a8a230c7e23e2148c2e3063a0ada147c6430ef10a2e7c884e51f25094e2e2825300c602bc07c425382da094a0a4c3b502910a1e0208047043d0a0e5518c1b15510a062ca8b7484ff2dbc0c680f900ba076a03fc40d00fe104a13eca5714b203da13dc77316cd09e65b7849b04e701941b44271962e169c5ba426f90ba09dc5b3426d96fe0a14121823a84d31bcc5b242679746088a132c24502c2) (ReplayFast.packedGroup 6 0x3da257c7eb095b2cbc58244ab8d1a227407b42c3858622a45b644a996d6100c015447d893e11f2253c0b7082512960c682b08947214c34c8356823b04745b54471800610b407c44638b0215d45b9817308c62dba1fcc08b16fd0e365b8889d1626083a0f1ca5d03c50cd611e8ba5047107963628a23140d078e46783f883bf28141c681e4817b077c0f180bc83cb238c0f341dd83fe21c405b8234830714ec5b9411d90e2060a076cb730925010e08e80430231032e1a580cb01da03ea0b3cda91b5607740f280f882b7126c05b840c80d306e4034833480df0874037822082af056c0b38156887f022407c442996ce1c5c55b832487d307fc438823c869f2dc41d285a506b50b5e5b882d7069d0f4e5b586c505f5062e0c58428877b11c41f4418983160622104c47104110b5616a83bc854310dc15042a7886e0a9a0bec43702f9053621b83d282970b540a5413f85aa04fa09ec2d5027904b6096843705aa05320afc12d05aa057a0bdc2d5025a05ea0b7c2d5025a05ba095c2d5025a04aa0a8c43f086e062c23881508793002c1e443c580160f12003c2d5086e04b400343a783160e9a088c18b02210ed60c583b4852f062c14b42a383160a8a1f6c43f07d90fae21f83ea830b11c40c2418788e23d040c344a1887e3db224ec43f1edd126635e86c101ed125e51b83208013170429c8497051a178c004449382e6055a173c0f502920b9c206448f84263822147caad15662e0213dcb67051e190c3dc827a821711fc0858b7e84f7303c13d4455943a1152217c1ff10e207b40ca4427884e10bc5bf448b85222dca244cb750fd62cbc18b44878b8a05d411b44859f3a3e0c7c344839f223e4c53f8a830361120609682d502de0bcc10a447f86f20dec5bf447d96de091c122827f07cf063416f831c814f22ac1f380a704a911ee50c8a0688f33ae45b78edb1dba11de1678ec11d423aaa23aced71db20b3c75082a488e707c41d5820308dd11ae2778b7287832ad4554400b85aa0f0423a8d9708e611ac00544758296002a239c1d71b0510fe7b384011ed10b566a481171a95062e16a8b6e825b10fc0968371031510fe5b3843f025a2d94326818a887f2db40c58053025910de21b843f16d911c67a28f4308a62d92237cffb02b111ae09f813c88d314ec28f446585e63612231cb7305d2117e29d835e88b72a1c54280fa85c30b8420e81bc88af295458244558d32095216bcc05041d03a616b80e906450ade17282b688a7114c51c847516d9114e51a8b70870b0e1407c412b9a0204aa228ced71d563b02227cf91150e3e4a0ebcda903ae36aa226cf1f08663c8221ac43504f5112e2e282e9081a2fac20c433796e604bc5e9833688933ddc7c344479ba23762119cf1f04663c8206ac20f01aa0952221cda90f8636aa21fce631152399221dc33301ed10e678b8f2a886f398c1618e64886b2ac455d8b8088633dec215cf891f3505560aa80f888530e9c15181f1075605ac101818081c729c40718a7881970c8c065834a884b1694180442396da19245638322882b216420a42d98b8a05d416c42c391560b0c5b8441f84722ed411d441b81ee101c09444158e6e2122208c75102d1102e31f812886a709bc1a944078e9a1d2407b4405833e03d2201c7410e7a03da200ca6516ea12f45b943ff847208ac12280f887fb29540b185b916e50fee12380af04710dd65b888a706e90fe644c835887ef029c5b243a38e862adc55541fd83fa2dd21cfc4bb097203d21cec1cf03a603e21cccb7516262954186439594ba297c07b438d91ca28121c4c389143e11d45b84389944a2db21bfcf2b1e5a00d47898ef51dfd0dd65b88a1904a9060e5b5874d0d9a05a20bbcb730b8a05cc1af4151853a0f34703829f0266386c0a882a107a637cc0bb8ead054a0f6470481831db20aa41058e1f1dda3c040b2817d1d5e3b1476d8eef1e060f8c78c83e91e560fac79d83ef030a0e9c7b781f11ef605e47c481591f36080c15183aa800f001c78a43739df63c5215fcefb1e1d0aa67698ee8854b3a9c75e41839d4e3b0a0bbc18302ed0a860c182a4853f380470b429d9baa37aa14dcdd51be105ee0bd8dc4853336246d0415f82be366a0b8cd891b35053600383a31e21001e003839f1df9001e003839d1dd5001e00383991da9001e00383951d7d001e14c814d02e2001c735429985323aa20a6c29b029a0e34717429b85360e2470c429b85360dfc701429b85360dd46f6429b85360dcc6eb429b82f60aa46e3426d978a168c2cf826c82f705bc14d8db082df057c0bd8d9c82bf05bc0af8d8a806f003c00680fd00ca072c01b41458f86077415f412b8256346c0a282a11a5d05be095816f053a3472088c111053d0ed608883b4874f0e9c1da43f59f1e3e821f9cf8d1f410fc67c78f9e87df3e347cf43ed9ee23e021f5cf711efd0fa679f818687cb3c7479843e39e3a3cba1efcf1b1e5d0f767788f0887b73bcc78343d99d923b7a1ebcecb1dc10f4e0bf8eb28267388c09943d19c4a04ca1e7cdf91c190f366fb8e0c879737e470743c99b9a37821e2cdcf1bc5002e0058dbc8783002c6dd412b878204ac67943c199de34220accff502b106067f9815882f33fd47fc416b9fe63fe209ec13d1b49052e09e8da2801704f40058da6827f052c6c6413d878205ac0c08179027e))) (q (ReplayFast.packedGroup 6 0xe602b803909c91626453858884632a9c5508c2f04622db22d8cb731fc6171c7f243c58b56372c1e245af96e2257450e834c8b5736fc0f78dc0891f379c6f9848e880b10145b544d980da13622d4c04b06fa0baa2d3c4d11f1110160ee82fc835f06bc10741a183421012112c2650449168614f82a086e30094175405386e2014c5b3459d80a60d5a112c24101f2027c11245998b2e0bcc5b38167026a05ea271cdd10426376427145838d8a160a2c5c58b0b2f33ac05f8cec8b2b376c6f785708b271284762459191a2235c07b458f81ea02d605a840c8b1b1f743ef80f684b3063412c847e8b17345c095458996e22864107458390b20bf2255cb7105ae12ac12d457f822e29c2280c1a1033e06b222ec269038a1404029827703710f3e22e83ce82b70ba42e2815a8af72dac42982fa8af302dc2b94577854e381470d4573881a2f8c207415796ce01a40ab804501e9156602580bd0375115622a8b70854f10dc15342a1886e0a820b2c43702c90f4621b83d0826710dc0994151886e0542256cac90ab22db210dc8d5043510c64ba84ac8093105c024840c87b73aac763847907ae3bbc1ed8f0307be3c5c2428f2b07de14f4218818a88f33b1c23c44b796ea25d418b446f94b20cca223ceff1e320f9424283ef074e07c4237820307560a8c7cd8f8909a214f4795837f05963c2a166ce0905660b34223446b896e11ac07c45718426381208ac5a3022915be26087f3096506ae0d58b708adb1a4c00280fa88bf2dcc22f853b097b019c19c41ab897a06aa24ecb71138e127222fc45f16e515ae09283348acf09241218b7e8acb09140b683348ac314ec245455f96de0c745cd814e8abb2dbc2a3806b0635156e469847a825f04bc5b944f78a9213dc553412f8a8e04ba2acc531156e2d9a2abc0b70922103221bce2904ee389a09ec437027a15546cf413d827a36da2aacda91b562f046cb43a99dca3b8c1d4896d16e1102e360840a896b0e5421d41e983d212d4249451d96d607263a784e8825f2dcc2dd81c8819f29540f38b0480271a3417f400f8026003c5b9839f0b7605cc097404d81f2090404f804d00b6147406741d79b0a0a645b38db31b6a075c6cb817089a7043426944fb874a13ec2698b70857f14ac7938f2905963c2c15f455396ce1ed438983288aa30ea44b48b70893b229416b43cf88ce2dfa1a1c64d06450d065b8834117460d0a1e5c3cf079637ec6fe8df31bce2f2a1aaca1912d22842069c35501a60d5a1f6c271162613721f5c011002e0524171848d08190ef61de83ec830f061c1f642b5830e0faa153c2b5054d052e0a58db6886f04f46dc43ed893a0fb2104c49d1ef905fe1048f231e7105f60be843702fe3ad22a7c17d1d6112860be8eae8413082425041859e7a06122a4cb730a922dba13bc27716ce21ac5b2454d83b62dca299c0150a650d66052835887fb10041fe43b189720ec20f1c97d03c50a6616a82988a97239447180f68a87229c55a83228a832cbc187453f90e21fac20a453d9e760612299c39f056d144652a8b13062503a607480fa88532d9c31e842886671c3c199450f88fe0cba0c7ca1d031d02fe05f8b648847229c2114485877a0faa027c50f17d214445b3804f16de13ec2998a070b06282c24f85651762016c28e804d004200642b888e316d614543a78063048212140ff823909e60fdc04f812504b62dc45b2853d10be213c52084df055a1ebc3e387c1035114f620782e916e5149e12083348a2b2dac43888e50e9e144a287cbe909f6160c2b2804f0a222d9c5d8804d0a3a14cc29385710a1e281c5b585150e9e05a229cc84f036105ee0b7817b042a075c6cb453396ca28741d28b7089fb3dcc7808f191e563cec27e4123943a282a08fc11f1736048a28ec041008e0882288c5830ae2144428e452d9e4e14ae2508f370411149e5058b6f00d60b22292cb6b0042006417e835103fe307c03180aa8a432164282451d96d6008400c8241015613cc42c8b648a2b239447183f489fb061424e8f7b050e128410484fd1e6d144e1fa81688a1f008400c850e8a231d0c5b5450f848202ac20f450d94fe3e4a204c4091e15016e028805b044101360268055044114065b281c517fa09a2242c0210032090405780ce87eb1fa43f380f6826b34a409a8d26850f3dcc7bb8f8b07ea0e9c0f8846f04060eac24282a2809f14040278b670aca160c1438021003215c4120822316ca21ac5b5874309e5141e58e832084df2dac137850585fa307c1a8450196ca1b145b544fd9e4e0dcc1d28ef486b309f444e8358809f013c5b286c516d513ee4b683a516e1013e2c18565050e15c427d804f044609dc5b5874f09e513ee2c18565043e091a279cb6b05fa0d440ff8c1f0475086646a821889e32dd41808be706cd13b650e8a10837f2d9c0e08b97037d13a65b5816918160c52273c6f916c9139604380f889c737bc7024431893a10c222acb1908a90906122824089c316942cd44df95a22b5c15644dd96ea16ec0f6836a89b7238c4b98a0687630ec415e8305056d13665b7814f17a2085a23dc96908f5135e39c863d025113564b484d3943a281a131c5c504c50bae5b682b1179e0caa162c2c505d603e2268c49d1ef513061088a0711aa079a1a3cbcf068d12fe0b98336897b1a4c07d44b789da2dca259c6cd0d96) (q (ReplayFast.packedGroup 6 0xea21dfc0b101e90ac604c81ea81530374049c0a9012508f65198506833306640cb80f4846b0ac45b24047846a011c11e43918b4a0f842368567043d0ac622982b086eb0e44120426589462d92026c2650b4a013210ac2150535045608a85ea85df12342254115956a1d5c3ac8591022909d643884e884571b1423988e511c61272101c3f11f060dd20f4c22b03d106261748274826f34a409b8d26822304440c481f105de05e410181588543126c1df429f853e0a821b6c1c1022e29c21abc36d051e030a19ec04505610a9e1048f88853f139414f40059a0236142238215000a0f6a129cea316da2dbc75c82cf0549031e06383568053094c014854911a617aa129c74f16d508ce1098e0483af161c2b4821c82af152452a874f05e1045613e8aa8818b235c1fa40b99432234c50340b596ea16e406240759c3e0592034cf9108d63e4a014c02916d615240348b7511c623940f3839880d31d3c2f540498bb6119c08a402d873e1372014cb6f16e600a41db85b905d2155a014cb650a922d9c5b980b916d61d3c2f58b6f0092239c24d806905d216e405a81ed0052143c47288e31e663e8c3628a1d02ae3ae45b68b6f059e3a8c7088de71b0a04fc09e83c504260f34099814d07b2170424e8dd11bba37cc7048e1f02ca12847628edb0b3a0f740f6849b16ce143c2dc802d0ba6094c0ff84e903ce3f441068ef51e0601d42e18451054e386c27185bf03ae345c09541578bce04140b9854b07f61a340ad83a504b602dc1ff40759f0608ca014c8e716de0ba42dc8b6d099601a40f680b507f60e7c01482b10aca0632034c8e511c61d3c03a8b64809315245b980b916d61d3c2f58069009101d643884048093239c3a788e311ca2dbc29b854500922dbc17488e511c6239c3a785b916ce21c41fa8169017e12cc19e810509360efc2f3404996ca2d9c0f685e90a1e0ba42dc8b6d0d8a126c24e80b50bae011415881bb06ee094c0ff807509d20bf40f3827702ae02bc024804f081e0d9c2d1842680d315245b980b916d61d3c03485ea880b0fd427442ff91c60bfa034c4b90976132c26488e70e9e16e45b7806911ca238c3a7887107ea13a45b2406983da0fec5b28b6d16ce1b1424d8405016a09dc07a8045056201a40c640b996d6152405c8b750e9e163a17fca030a29030e0a1827d154d02e62a48b6b16e62dbc2a384ad0e9e2a9c52c8a570802163c2dc81ed041a2d9424c8b6f09361d3c2f588e705d22db4472854b143a1a3412d85ed16ca1a345b782e910e20fd406182ff017210cc11f822b021209fa2f6c433016e1594115827e867f36cc2df433b86760cfa2f5caa5187a2a822ebc39f0bd20a1a093c27d024e2a9a2c7c4ad14aa2a9a223cd0116ca36145b3821502f6110c14a437f8292163a143c1cb0bcd08ce7b98f0b1e2e0f942428eff06fe3c4c29e8f73088e13447c88f93089e0a1c27782330a590efe1df85d6886702b4219840e8bd30574249420d8b4a08320a2c1451b5502d61df80b482af2db45b385e7002201140ab84a48bcf067429980f486bb3b5c2e1433b86ba0cea1c8c3910acd0cf65b6830b06790ea625082a70751178e2d28ef48bbb127c1b18a0b07120cb22ebc0b3081908863f584e8843f087c5d882208bab08546ed43cf879e0cb2272c215053908e6272823884d309a42e1403983b200e420745d396de0b741bb81d88ba32dac0e4c8710391173e5898b04887f386c153430381f2063418140938126023a20bc417009210fa2e6c2e30819143e5b6804b06fa0ac21bacf891f360a8c1ba432d865a2db2215cb6d060e143a13ac0490319045613a8114865f11442e1432d865e2e5c196418b87de1344215818a81b33e4406c8f92846f07fc43881dd178602dc11b4001800203d22e5c1ff02d1172650c88d31421171e1678ea08553167c1b342a5854a0aa221acb6703e610d22d8c54b09a916ae5b3873b156e154a2cccb810b2f21bc1da44fb96d612762c6857a88e31fa42384475876e13ea0e2c1250469031e06381c488a33ae45b78b6d1d460b3c22844718d52004a14bc29706e910b678f842d1e4109a675c8b6f1d5a3b0423a42339e3e3c842268471046506ae24e81aa83d310cc07c40cd82ba07a2064c27710b206fa062c3b702c5030e0628269018603243d540c5818a03343d5442596ea0eb42124059804a016219ecb6d008a0cf41b282b08003067400043ab8756080a27ec27706a10f6e2d5859887530ea42d883da888f16c4223417b8b56165c0bd44818b6213f2143c5b1050d10de2d585970901062e2d8818a85530ea415443dd87520f72105c3a9041504b61d485ab0b2e10dc096415f8b2e057a0b7c59702dd04ae2cb812a82a316c41d48150842b16ac10a43c98b560f22005c5ab001637346f14007875216ac2cb8437000d07c62d881f0840716c410145c387523bb22e0c5ab1b9516fe2d58dc88b3b0ea477744538b3a2db4229832e8b3b28bc326835680b3016419e445388a61672287c3cf0a1d16de0f782fa88e728743628a0688b7011406f8036876b1b1442443758b620ed423941bf96ce05840df80db80e2088a06cc46b020e116a068cb71114e036407b810d01a20dd206cc0d901b629c215fc5b11ee60dcc796853d09a20afc14345b5956e1d0c55145b396ea25a41cc44e5824a1e9a02bc4ad1545) (ReplayFast.packedGroup 6 0x153c76241fb9e520612002c00516e5067e203843a800b001429d8b6e819b067c06641818b7a129a0b5c16b030106de5b587e110a60f4a0d6c3a503f5068e5898430808710945f8804282af2fc41804105825605c2061cedb07fd01de0d681b680870eb40fd40138b5a0aa2002cb7316ca00140618b6a800b001452a854916d62dcc5b7874f16ce2db42c785370a8a00a45b28013162612bc2dd804903da01dc02184cb0669010e5b78b7300522d940028b6b00262db418383c31626295425785450a6e15245b3874f0b1e012403b81ed0b7612542b28335040605cc02140c382ae1524082874f018505461f68254820b02e446986bf0d8609f41e040778492090c21540438a921d3c2f58bd314aa239447181e70a3a07fc03b80f500ca010c1184013962615242398a1d0d8a239447181f9019e079c5208a3b164a26e4009874f024e0a3c4278596800b2dbc0028b6d020a10045b5874f05b60f140f68b6716e601242658bf10a92151429b850f02a21d3c17f85ea82a30cd41ba824904860f3a082c00516e6025c05a40059fa23a8c5b68d850b160a645b2802905962dcc7d18097027e04f45b38f331a2e2dbc75c8bd30a8e0b3c6cb8171079200146ef8ddb0346126c2dc8b6b08e61b143a788e7020a100426584c3078a3e0c7b98f910a1e384411583e11ba2379c0f683fb0536084c2b2827f0606054420e8ef483472db40148b6516de0b3c75c8ea31b0a04fc09e800b0b160a645b985471b2e05c41e48ddf0796345c0028ddb1bea0acc0a683d917a628747998fd105963e8c04b8b670522281c4738b6b0e9e08cc2008bf10996130c1e28f831ee63e442878e1107c20ea40f685651dea0cd40fe8247078e0c0a082ca1d0d8a282c4ce847311ca239c2dc8b6f093614dc2a281ed041a058c1b3840904e212ac08281a300ca0f840ed837904d908ce50e8a0716de2db41678eb91e663f4475182cb1f460afc6e8823303da05942508ec51db60f741ef8e1107c210fc6f38eab036e084c14e8ec11ee616841ae848504a6101424042bf8e9e28745058a3b1482281c47284db0a92214c34c858d0b6e0ed42dd81b710de0d9c5f2825b1392266c1ab429196ca1b145b540978a16025a143c08905ba103a12cc05901e908ce6e88dd9053608ca0fbcf191e5504467cb8110812f025c5b5854911a61d3c2f5411983ee0a1a073c7d50391030e51788a7156a0bc4552840101ce235c061868d09ba0fb42d28254812f2d945b58119012e1164115409796d61d3c08c8459012d095e2b3839706e9080e17a81730669026e12c825708fd025e2a48b730bd6239c75181191c22361409f813d001637446ee83cb03e22db45b580bf00520b2c7d18f33031e0a4447288e316de3ae468b8fd10a8e0b3c0958d9707b20a640b881ed07c20f246f3848f09c616ec1098075087e128475584791d820f741ae840507c6080c04b83c51ee6100424282bf04a6168414e8004812f16ec5b78b670a1e0d8c5b38b6f0a1e16ec2b28de71ba2361409582990a8e365c0b883c91bb237bc1098b6d059e14dc75c813f027a37747088ea3013606340348f73065a025c1c880051dea0cea1b1c02100c702ac031433b9f060542143c2890349051636288e511c613ea08cc145050e2dcc5b5854916ce2dbc3a785eb06c62db41838be907b614dc0f685bb0bb6026c22288e511c60cb41be837507a22db4183832d06ca1b143a785490b1e079c274833b02320fa40b98045077d0f465b6809b16de2d9c1838445065a0df42ed853706ea0ddc1bc8b6f0a6e07b42dd8565066a0abc26580ab04da1372143cb6b050e05121dec6bd08e10d8e5b6830706c610f419642878a921d3c17f85ea828b2dac1158b6b1d722db45b782cf1d46361409f813d001600a468b812b05322dcc2a38d9702e20f246ef83cb16ce11cc47386c50bba0514247814d07b2379c3a7818f11c6239479982cb1f46138c0b284a11d8a3b6c1ee8e11087e3aac760835d080a0f8c101829116da2dbc2dd81ed0aca0f4426584bb034a0cd4143824707790f4675c8b6d16de0b3c7518d85027e04f4005812b0532151c6cb81710792377c1e5848f029a0f646f384e302ca12847628edb07ba10fc7558ec106ba10141f18f73090a16ec0f682131ba20afc12985a1053a00121dec065031a076a148c74f0d8a063c23988e311ca2c4c52a81e7019e0a4417d8b2515662ab429c420396da2dbc1678eb91d46361409582990a8e365c0b883c909c6384421f8eab1d820d741098dd10d8a0b2c0ff84e905fa079c427885f1fa2120c002829d0b42094c7808f191e5614f41de8f7309a2080a15fcfd11e02120478c82bf03a1051623986c507c102460a28da880ef14dc5e985450a922db40d280b107a213140b68195023e012c02a8077031a03e4181832d01220fe21e8cb6d01fe0694058812702da065408f853100aa12921e1c3c3056d05f61e8817c826704cc0be414d87a205320f8c133029905e60f8817882d707c40b543dd8b3a0f72202c59d1e090ffe2ce8f028297052c2e0413d827a17020b2ce2102c90f266da85be82a30f240a8420d841a2dd21fac5a916d90f864718514815f10842e283a1091a02bc174841886b302841ac43db802214ca024c52f00910f1625684f6857f178c15f41198b9604621d4cde7091e165470f8e1b02ca)))) (q (q (ReplayFast.packedGroup 6 0x2d92000c001002a2db41b7400196d617945b286c5002a2db429480790ad2161c2ec85df006e003410f8033000213545b7809b046a1a3417d87f30a95000601985870ad201e4006821f006e2dac2f28b650d8a00545b68529000216142ec85df06b60e24231803b16d61b144be897f15f2050c1a8403b940e2dbc04d820f01ea03fc17d87f30a9500ce2c3856900f2003410f80370a362dac2f28b65002a2db429480010b0a15d42ec85df04ee216406481d7022e05740198b6b0d8a2db429484d516de026c4728a9f11c6083c0f380f502d202cc07f81c903fe071425a403396e20b342ac81c6801b00dc28d8b6b0bca2d94362801516da14a403c85850ad215d42c383f700662dc44b48b1309aa28741a68a0b01d62dbc072849f0a1e00ec2f28b6b16ca1b140198b71143a25a4505849f16de0fdc01b801516da14a400085850aea161c1bb8463041e08d407a885901fe00f401f800500fe0474006403b80822db40848161019200ec22e404181f201044cc88e5019d00ee06380d68067146c5b2801516da14a403c80010aea161c2ec85df0132118c07a804505d600cc1bb8b6e8067011404f8b6b0d8a14a40388033066a00ec0dd88590e6e02dc279403b807608a201bc51b16ca00545b6852900f200042b485750b0e17642ef804b00de2dc404c8bcf013e0f5423180f5008a0cac01b8b6d0a52011404f8b6b0d8a1fac29f887103760d4c06d82c4806f00cc19a804d008a2dac36288590e6e13cc5b7818d006e0dec0b08067021e0404135807a809b06ec03082c4809700545b680790ad2161c2ec85df043e012c04d8b6e8097161c2b48079043e2dac5b286c5002a2db400085850aea17642ef804d009601141a2824304920904231807d010603d416681bd03d628745b78081032214d40c98103021501ee0ea810a80e32dac3f58b6f06fa0ada037c969162628740534033848a00ca026c01516da14a41758b7116ca17944b4832b07122dac0fc85870ad201e410f8245048e127c5b7804d048a091c00e827f16e5013607c80810a762dca019c24704ae0e4c1cd80f8801b02c45b6800d0126023c5b88969162628740538b6f0a1e2dcc017cb6f0aca009607c818d05be157a00fc3810acd00564698b6b0bca00540f28b64802b25d44b48b710b0a15d400a82e116e500565b28b6b0d8a2be400a827705f500562f2896916e22d945118b6b0d8a282424f80790b0e0054026857512d22dc42c2897508c6000404c80f501fa06844bf8b6b0d8a2be44be84a915ea161c2ec85df004a007c05e8180803f070408b820700f500562f2896912ea01c41618b6512fe2dac3628af912fa15d45b885851446282424f801f00f215a42c385d90bbe087c0eb806f069e0d2408b80f9011602f400a85170a12101c20881dd0ace049425a863f02522dbc1c584d8802b03e45b586c5095200042ec85df002a148c2b34015837600bc0128033002a0b24203816880f72dac13a856b033d01c65b78ab50aea25a45b8858512ea126c00f846315d62be44bf897d15ea01e400085690b0e2dac2bf8b650d8a288c254807116d61b144bf897d028613f2038c21d044601ec0d180990a522ef427a80f506460d2c032864d06da085c038836483472d9410e8099034203d40dc8045068501ee2b48587043a02641304079836e2d9200ac0b308c603d2000c001036e2d92000c1a316e215d45f9825f013e000403c807b05762dbc24d801500ba117c07c4015863614ec5b94001802e004400a8bf300022dba15bcb6b16ca1b1417d82770099097e0d185690b0e2fcc15b821f16e201e403d82bb16de097c12380f90936017418d853b16e50ade00b8011002a00045b7425f843e09120d1c5690b0e17642ef896903460b0c03c807b056e0af4589834706ba09541fb839116de097c29d8b728723087c04d8b6e86bb28745b242ad90de21d415641af855a06ba1a3c2b703460b0c15e896908aa2d9215bcb6b0bca0adc3628b64856f156c5b6426b84d6088a0d1c58517e6005c00a8b6f16e60bdc15b411d8fd604740d141838a4a2dbc05b84f3048a0d742a6805d01f2060c16e42b392d20acc5ba42a997ae0cc2100cb6d114e2db455a820080a323942a5827d05510106028804108250b365b88347069102b66ec848f1bea0b3200fc01f003202b40e3841284eb101c13a438f96ea25a418643878c922b1c3bd41c3956e2a8a0c9cb6f06622f740ec400d801a064c04c808e82cf059c1798b6681b7058406d81c2870b286c283401b8032006c00e82ae86f30684294851e86eb2dd4589839506190ace4b6896905650d961c7838484db2164136436183ce0c3216ec37705b908f6562823c81370ddc1be809a86bb0dec12b435784820e1c2b3419b83360ca61ce81cc84bb214438b83288137097404d42dd85ba0c7219ec95d163627242c4433b96da28bc2118b6c86032164180430396ea1fac2a0430189320d4217ac51116e9098623182f6849b093423f425d84c2097407c40138962004a178c50d1f210afe2a58a10856707b42de81d085531c3453841a38fd60e540d1408180fa02042af429190a609b6362835082cb38140b2423388022a82118cedb07b908ae2618f90841f2db4185833c82f312642bd415982f20562101c8d3154903560f787e106c1032e06a80cb041d0616793818483fb) (q (ReplayFast.packedGroup 6 0x92c6fd409396ea1f84049418b8a7a3f440c5433990aa2acc1c24329808e0ca210ac215066d03a610c80e8817f02fc1a8432b91a60b1a186c1fd061901ee5b782e9093601ea016c02d16e906065b985b9073e0ce200cc01906c501fe03f8b6c82bf152429d832a8267365c099815f03010a7e6f38213053d0bde17b8f76861b030c23b830c866f084c2bb43039d5a3ae41348ec11dfe0c0c78c83e5056a3cac79682cb1e163c4a11dc1ff10e208ea0e3c1c70742106212ecb6f0a760972198c75715450cae3a78aa085c701b417140c9819203e2152ceff1e020a9477b8a191d450c9e14e84e5026a0242192cf9115063e4a130c29704c23612191c2e90b8a126c2bc4017848e005a099cd9702650c863628b64863b061c1f7431b83de13ca0c0c5d508ca0a62052c2df099e133429340a3814602943fa8180863307fc17e42d9816e0b645e1848680a719340294297852e0cfc1e4855502e10c4610a857704250bde29580031e4d059e5b7830702cd0b8e03587a68543086416342738b720ba4150420d96ea16e4106425d85d2126c139424184ba2d9a00fc01f0716090200fc01f06ad09ce5b782f704e603d2127c285049e02ac11d427788fe157a0b4c5bb03da0b120b2cde7042637bc0b2412b855607fc3a78168820b04ac19f83c90aaa0412099c2e31b3e0f241308d85020901f614d82b10796123c099405b96e205a417e807d03de09dc02d430d9dba0ffa181cedd08090b5676d840484eb153c13a413f827e377a005c13f001504f609e8ddc856304f46ef429b827a002a0bdc17b05350a760bd829c853305ec6ed42978b160a620d7c58b05a904ae0958298828b06bc5b7408b8e9e022a06fc31f052d01360268b7481bb05145b540a181ba0ac202cc0df00b102060508080826701d4099430191a62a8a173cde704260f32171c12b05a90b866f382130491027e362809e85bb1fcc2d842cd8a962aaa164c53b08be02c20ebc0cd03ad0b1e51186c5041d0ac61d782b0811721c404542b9825a038e09a813705720a5206dc28d084d03265b883a10191034e5b2864901a503666d48dab01b61f2406c40cb81c6032a162c5a503a3074400084b10b3504be5b982e5025d008e052809d01462dac3a784b300450af65b58743057908a651d8228857b2dac362852084cb2d943628264857706342af42b78a9201b40a341cd874a0732098cb67156e04c2154ceb916de09d41ec85c7094109fe226842d04fd0a5e4738307007e2db2140c383003d051e5b7848d028d09866cb82f304c107461408bf303a10486511812085231d64269427d909e217c5c04037806e3c7a13dc9750aa2056a13ac3d71d723b120cec0f5033a1732008c49b016e0b8c00841718b1605c2136c3b70aad09ae2b8843e84c7257427642619b3e0cfa12fc401154612c45b94239883e08e212bca27041d09266f98e08848b09f40e1424391a600fa0eccb6f03b20cc42a4822082cf12340b3423d90be125a11ac969143a282a114ca171415088647383090bd5074e13182e6839b16e427041c983922dd202fc05f03a607320aec1e1160e115a08bc11702ba0c9204fca1d013e152c107407780ee2dd2037c06f16cd015e20084f900ad087e0c682df029d0876559885f144e2c34190421795a22ab4553420f941230e4503420785820cb2049c09316e900de01b8f20840b27242d741eb8c7e150a0f2c8e50251071625881c483bb2db4294830907e900ae5b587430055075e2e282e6804721c428940218042008c5b78309031a0b7c29d855e839316e410241c184fa0e8a049ca550381000e013800301250716294830908d10166193805883832c5408541bd86220de20ddcb7512d20dd20d7c3e701f106b629580351e4d055e5ba81570501069e4b08a550b9d068e174849b083106865178b1d1586217c190419f8b8a0dfa0c9cb750962179405a4189851201ac0e6405380a62db20bbcb7305d205da0bdc43702f62d9a0a5c2e901ad04fe0a58da9027a04fc6c28d83177e36aa0c1c1af16e101ce5b9816d066a01cc19b418186022daa0bcc17916d5020604e808082cf0b745b7415584da2daa009c01316e904761488b6a8087010c5ba410f835a2dd2073c0e716d5042e5ba831918760c32084c07d16d5040e19e8b70820314145b540eb90d208f204fc9630779024e0498f1e80b7016c04f82cc81b7007400c816681af171420740c996e20b0420e8340817b213c17e40b394aa00fa018c31d00620c6a031c5650036018c157406f90b201ba058cb6f03120ba418e40a786c22dd204ccf971f9e0a5a049cf21089a0552047c47f042d022e1108b6a8103235c0a1840a80ff14a4175407d85fa30740b4406180c22dd203dcb6f0a8e01ac154855c80f329542da407196ce216439b827a80df2d9c39b855280cf2dd44ba8061860630fc244404d96260e3a025cb73073e0b7c0974041831a026c00bc09f043d004600b8011033a16f4206403f956a0a0a01ec4bd06bd00de4e789d3170100365b985bb097d00065b28b6b0d8a00045b38859007a00342f28001006e15d42c385d90bbe2dac3628b6705f2216441a87f5058e2db41b78b6f0936060a01ec74305f900ee2b2827f003a00ba01bc00116ce2dac3a1826c80672db40d3837101e900562b2827e801b00045b38b6b12fa25fc57c840304da) (ReplayFast.packedGroup 6 0x2be00f8b6f00522dac5ba8a5516e6006c5b2810b0a3a2c4c2e280af02da08da030cb7512ea0182068c1b503660892064cad10599011602282ea815f118405780c880ab02ac08f80550329024e014809316d503361838ab70e76158400d8024813b2d9c431809c81733e447c9806909d6093c023847f098a131c2af40a785ca09da014c0b916ea2d9401485b316d6023636287f505b900a62488b75019a295405c8b1316e6007c5b28b6b0e9e171416d8b6f00360ba4045808d016e056c17383eb07720c8406b82c3113a029c07e81d301a207fc0b982fd04b22164014802e819b033405c8b7316d62dd45b2808b16de02dc5ba85c5003e2d94174853b06120b9c1cc81ef0fea1fcc2b280df01a61b142d840df89362c4c00f8b6516ce01c442c85ab047e0b5c45280fb020e0aea069c15b0772126c05b81d681a30ba4246819e819b2dcc1918b6e81732dbc5b98b71064502ce473855e813b1d1c21440818bca020202cc2a707e60164048404d9f36024200fcb6f003e07bc02681ed0b6501365b9804d16e20c8a04aca550485024614c82a3068102365b781ef067a056a02cc1c31f3901365b688d3003e2dac0f68b6516da2dd40f7897500621b1451189bb142100c65ba8091062d007e00f8b7500622db452a824280632d945b5801f16da00c402c86c514462dd45b8809508f601343468a5f043101665b7808d00b200c400f8b7516d62d945b68a2312ea07e44dd8091096d02361918b7280b32d945b586c516da007c5ba8a23006208442b7827b16e500c600f803116ca022c5ba403196de02cc5b28b6d003e2dd45b5805900622dca02cc08d00b22dca046cb6d16ea288c5b88969011a02543468b130d8a02e45b886c516da025434687f304320d545118969011a229c04e8103132e078c0f3840705262afc14a40b983760c3c46a899906a902ce5b28b6d003e2dd45b586c516ce01c442c8ac7060a1cdc069404d96ea25a4260804c813b2c34561823c80b3056c19180cd05d21544176814916e2016458988a701ad00c605b831f09220ba429d85c5006215940e34091987e0c3a046cb7116260b42043cd0103f62d9409985d51a52349c09a86f9012102063a7833f156a214c043809d0d82020446b81150f3e0bf2043c74f10a6163427d831502f21af452c83330f2e049a021c52d054e0fcc14c815905020a8c7b982f6803f2dbc5b58b6516da02cc5b88a2f114e2ad40218087003e010c5f4815b16e5021e05c88d304020a4c362896712d6043419d805303d6050c1988bf30a3613fc15982710afe034427e81b8807f0a647b985a70619007e5b58b6516da02cc55a8043065605445f485e10bb617943a780df007e122c5b981470b720ba405b805d00ca15942af81a3003e021c0ca80f9050a02a4213808d030105465b68b71145e229c20081eb16e61a344b1815081672db40218121048602cc5f9820d16e504862008a55041a2dca062c373035900fe5b5874f007e174411780c4806b00d40fb410f806a0f8a065c2e90405010e5b2810f16e6010c0658b6d076e064c1fe824281972dc452a8b6d145e2ad446980ca8087043c5b98043024229545b688d3007d04865b984b10399043e5b68b6516d62dcc3628ab511a611d42dc83fd02420724087833115460a445b841218b721b1446984751446156c108812116e2050c1628300860b1ed43898737070d07ae5b68a2f14ae296407b859103d5032e5b68b71114e25a458980ca8167000446980b285f31fcc3ab835084b317141fd414f96de0b94182814e8397072c12c421f96de087c07c4025804a2dba125c8590e860402082cdd11a2e04146ec8def0aee092a015c1ef00550b1e107819111ce0052113c8590d8a089c2a542a18a4a0c8214dc2e904f205dc2f34261827a0a6a0ebc2ed08b6075a10dc6c510b20c6c0aa40e996d621c416382a10436098205cc6c50171034e5b2864916d6216451180a305f2034c07442e78aa225840ad42959476290436281b104fa21bc1b442059612081205dcd9716ce36140b880ba840702dc0e341e98e9e2abc56882028177139423280ba82f7345c188817b1a52349c09a84e70121035e2e280b70922159406b857303d20b5a130c74909d102ee6808b650176139204ccf9b0131085606c8f9a8413084c6f38dd11a022d9414f85a10177110c14e832701760a520bdc337042a11940bd41fb835e098209fc13f091d02661738098822306142d38f9b05460f8c29684851eee08247c3811083873dcc224416b8802070a001cf8316e607ec2d383f3053205ac14082a31f363e747c88f93089e3e1c2778f77000605fa17bcf8316e63e6c7ce8f911f26113c7c384ef05ed0d06140815883170f7c21c848503150c367cd815905460a020bfcf2702fd082610483f085cf13441f8429b85360f2a14ccfd1074d0a067e883aa8237127c0ff811a80b7016c5b5401f8502007a0cbc58316d5028e0518b6a8117022c5b5417b832e05ea0fac30d16dd065e14b8298825f2dcc25c812e809701ac1448b73009604660ba81188097012c5b982e702ea16ec2a3819703ea0ca2173cb73073e04bc07a420796da1184103426583620afa050cb65143a0992016cb7501421694016400b80160b9a16cc28905b10936126818c867f295c11742f185e20c945c0433d876e0eec1cc424b9bfa))) (q (ReplayFast.packedGroup 6 0x2d9c39b885900e216ac001400996e600a42dd81ed00022d9c5b280710e6e125400f830710b216ac001cb710352007c5b286c512ba2874292825b0ada0052000c02916e6007c2dd80010a8e04640ba8289025e01ac025819903120c2c02f81cf008e087a000cef503f6365c09f800b16ca00a45b9801f000200241958ea3029a0b3c5b88eb907b2082c362818f1482257423982291a2e2874799874f059616ec6f38f831c2203740f680751ba2164c1098dd9018637bc1f18577065e3bfc0fb853d030e003c7b985a707e6000c47381910e9e16ec258853b00422a5c0098367058e168c127801901ae0a34036808e80073e8c00180911b0a3e6c075819710de0bc2007cb6512ba11cc47286c5031e290450e84db04521d3c00f808d1626295406783d309d22c9413e81ff042e006401082c6801300245b28b73005200042dd800f16e22c8c34c874f0d8a0ce42d780dd02120ab456885ea801f2d94429801f00522dcc25881c50a021b1406a82fa8013365c0fd813f1ba237640b28de71bde084c70885771dea002c0be8275041600ac5b882cb1d7207d41f1801f16e600a400080090e9e2dc41658ef516ca1b14007809310de02f2007cb6516e600a400f8d170d8a00247d181ed0b763dcc7088565092a0c1c3a782cf065e3bfc0fb82b50006361442c80310a4a1004157818d02c60b7c0ed844100ca0cb403b8085001d000e7518eb9005207b45b985bb1ee615941098dd11bce3e0c6808b6502e208241298373030a000c2d383f301223e6c22780d9057100ae5b286c5003e2dcc014801b14aa07b4183874f0b762d940158b730052007c0008b6516e228742dd81ed0aca0024033874f12c22c4c52a8217043a006c0248307109e00bc5b2821d16e22c4c4b0802903da2dcc2dd801f11ca238c06781e716562c94274818303fe0b0c031800502cd00be13185eb02be28ec14a84df004a07840898205071a093c00c80cf0db20a34094847f09b100ae15082f907a600bc3fa854b02bd002600d85bb03da15940248307096214ec0e28009004a140412780a903a206f42cf80a680032dcc01485bb003e00042a3811902ea0a24097804b03320624185805f039e011c012400196ca00ac3628b7112ba2874503818f0002214c34c8b230142031c12d80e5018206ac4cd858d0e2a0504400840701ee038423740019dea2d94014802b16e225740fd8d97027e002c6e88dd902ca05f4154820b1bce37bc10986c5143a281c4738eb9031e345c799800116e60b2c2dd8f83003e38442bb81f507c601345b2802900562dc44ae81ed0d8a287450388e70322063c5b985bb003e177c29d85d900421d3c23e8015066a02ac027824f024a10bc0e8859f08fe076c54b82e2809b3e8c3a7832b09b623941978eff03ee14f40c3804306e6094c05b899d0b42096c05d868d156e086c093854908f9011e0f68046805700a45b2802b16e22c8c34c85e50e9e1b1419c80dd0b5e020c26f85ea80572dcc01485bb0bca2d940f685650e9e125400f830716e21b144ae8a1d088a006c04180930056361442c8ab700621494200818d028a0fb4196854905862a9412a868d00a100ae5b28b730052179436280830126000468b8e110426379c0fd8dd11bb237bc2bb8d97027e01d43a78eb903fa3bd40fa801f003606bc03e827504163dcc0f68fa30bb60c1c2f08b71059616ec7c18171041209a41818eff03ee094c015837310b2061418c85a701720fcc026402b9a0200a42f28eb916e225745b98f730b7607b42b282131ba23e8c70885db0bc2007c16782cb1bce3bd47c18ea304a601841b98563030a00ac02c85a702fe0fcc0968215012101860148b7112ba07b45f48b7307da0182049cb7112ba1b140d081e9020606c42e440838e9e21bc42782fc800300a40008a550e9e2dc45b2808316e600a42c085bb0b0e01cc0338b710052161c2c08b1312c216140304083811a1b1410e8217034e034c11a406794aa1d3c00f80cb16c9018600f8b7300360c1c01485bb16e22d9405b82ef05ae0b0c04b802f01520a6a018c74f003e2d9442c8525019900ae00d8495060e16ec6948d27026a04ec09c82af028a054c29b800505a6159c04181d480532dd452a802900c225d4057803116560e645b88b7316d6019c2e280df16ca2dbc10e832b0d8a08a400f874f01f603cc556821715a215841b78aab00562dac3a7806116ca00a45ba89751d72007c5b782cf012634040d78dd1027a019c170826106563a8c0a683d9015e0e6477b820b00622cac5b88b7314aa037c10e86c50452084c6f38f331f06384417d851d02aa01d4427827d03fe361468b859305e20a3c10b810501861584010832f021e3bfc01a8f730a7a0ad42d380991f0e3ddc06282530b4202ec14e8175019100ae5b38859082a00ac0f980bf086a07fc2b28019005e099c0988053031a017438682eb029e152c27c850301fe03b40e540fb8e9e09f42cc40af96d62dd452a806116ca00a44ba87f50fe61b140ef80df043a1d3c057829481bf2dd45838b25062503260358135033501865ba802916d601845b8896107321fcc3fa82f5164a032206bc0ab048e08ec11c40cb90b20a8406640c996ca1d3c52a8961143a087436282bf052a02be55680c880c32dac00f802916e62dbc00d8061015e07bc2e28565092a032a069cb250529) (q (ReplayFast.packedGroup 6 0x4f46f38213049201d42c9823116e607b42dd85650b4a1d3c10b821d0d8a09ec1918fa31f06005c003818d060e081c15740079e66003c1148ef70012001c0ef88e70616290414a820f0096345c0788325006e030c03c80bb1ee636142d0810504d2094c1528373006a0442002c00516cd002e001808b16c900265b586c5043a25d428e82fb10ea21bc0ae827c800f2dbc3f987f503be152c24f815f0075001603c80a3044d000e0008029074a00045b98003005216940f6815680072d94004802916d61b145b9800301ce00045b7832301ba00143a78197023a1f7c429831903da0cac2dd801f156e097c039800b000e00840ee801901f1002e55b874f013a09043c281c080130014001802916ca2dac3a785e50d8a15ec08487df01ba001e12285eb0f3e135a002c01f16de0b3c708800300522d9407381af1b0a0a5c158848f00ea01f41548eb916e600041918b6b000a0cac751859304621b1406e820f143a3bdc061810f0e9e04244378875142e214c18c81ed04ae3ccc1d88b671a2e379c17880071b2e05c40438def04d60cbc77f80350a7a11d40148f8316e63dcc24283ef0b4e3e6c04881691f45001e5b785bb023205d42a3806b0f46066419480210bd500160008b730052007c5b783b116ce000c5b280e70b762dac3a788530bca176c2f0801b060e1b140f683190102037422c85eb00aa1524012807302da12ec02b8335034a094407a824d0089000e5b9802916ca07b400485bb0aca34040d78dd1027a0b846f38001003e2dbc1d882cf1d72000c1308f8316d638443a7807502fa0aa40088f3306561b1475185930462001455b82f310b2345c292818d000e2dbc00f8b7300522d940f680090b7615945b5874f00221b14001800510b214940c681970656000400580210a320774068807e800f360c038806f020a009c071832f02de0b5414f810f04a63c0401a853d030e004c1098de7001a001a009c0431f4612c4010851909fe146c0b480f905d60ecc0198053022e124a006c2d91b2d002e5b7801f16e600a40f685bb0aca06340ff8ab700020484155820d0916002a002c01f16de0b3c0d78dd1027a0b841308e1100ea05f41548eb916ca2dac1958ea30b2608c47998b73005207b42dd85651bce00042d28b671b0a005c68b8105065e0b54087800d16ca1b145b980290b7615945b78001003e257450e8473058e0644473801d058200140a2400d9dee3bfc01a853d030e00347d1802103ba03e2006c0011f06340402c800d018a04dc129816f041100465b58b73005216ec2b28b6f0002169400f8b650bb6178400d849509ba00b43628401014a019401881d900822d9a006c06907de0a640ac828105463e6c7b985a680132dbc0148b6503da000c00085a516e6007c5b585d110e21d3c3f387e9001a03a404f82bd0d8a2d9c13780090042146c0ee81bf002203e2004c01f16de0b3c5b28b6b0ba21f9c001800d013e3bdc3f480e91d463ae470881af1ba204f415e8d85052e02b403a8593018609840f883d904161d3c36281010a96083c6ec8a17109e095c5b38f3300023e8c2f58ad705e2002400f807b16e500266cb8171001238446e88d0102f500260878f83065e0022008c04f00b5003601485e50bb617845b9801f16de0c1c00080290b4a2d940f68b6b0e9e1b14137824b16ce003417f85eb0a920ba42af400d813601040b082228017133c059816a80133bfc01a853d063a00fa001cb7300022dbc1914001800600245b7800116e225745b28a1d16e600a4258801f16d6174401186c50e9e1f9c15f854b0202083c4ce89b704660c1c15b825b06b21b6420d40038012000c5b9800116e22d945b5808b0ba202d43f3809e80132dcc0148b6f05d216e4004826c800700a40008b7116ca2dac2e887e70006027c2f2800300022dcc00f8b6516de2dc4183800d080228745b585d10fd21f9c3a78b710d8a257417f800b042e020c1418b1b01de0992006c01f16de0c1c014800300022dcc5b2808b03da16e41b5827100172dac2e887e90fce1d3c4388b71143a1b144ae82ff05fa0afc2f5899d056e096c25586d903c9000e00f8b6f16e600040148b6b0e9e0ba42dc8273001217941db830705fe17ac2a4800304f20e7a004cb7300522dbc1398b6b0002007c5b285d10fd21f9c3a782e9093616e45b886c50a9611d426980fd073e000c2f582210591000e5b98b6f05d2126c2a4822d000600f45eb841700ba0762001cb73007a02c2000cb6b000202dc0148b730b763bd45b8801f16ca2dbc75c807b059e056c139849b1b2e07ec4b683b70296002c09f847311ce234c3628ea3029a0f6410580031ba207b42b28dd902ca164c061800916e600a42dd8b6f03da15940ad896d076e2d9423986c50246239c174849b04e602dc046812b02e60674032803902361472004c0090afa013c0c6801503b60224032800d033900265b7849b16e616ec0f6856504fe056c1db8f3305d209cc7858f831ee60024258839f1f4609e4115818a80132dcc7b98b6f093616ec0f6856504fe056c1db8f33002209cc7858f8309e2168c0048b6f016e126c0a58f9105160a1c00a824f01b60062004c18b1f4614ec0bb825c800700a45b9815b12da0edc5b280dd08e500065b78b6500121b140008b6710b200a45b985bb0b6e2d945b8895d08e6239c50e86c50322) (ReplayFast.packedGroup 1 0x40148b7300060e940b4400396ca000c5b5874f000a007c5b782cf16ca00a4001800b000229545b58eb91c22025475181af036e374413081f107b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000860080040000000800040000000000000100080000004a0000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000860080040000000800040000000000000100080000004a0000090000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000860080040000000800040000000000000100080000004a0000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 55, 58, 87, 100, 158, 175, 206, 219, 229, 230, 235, 250] 0x4000860080040000000800040000000000000100080000004a0000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)

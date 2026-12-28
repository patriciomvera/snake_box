import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x140e7a284)) (leaf 0x17a2b4558a5)) (.fork (leaf 0xe615429813) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e43b875) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x152874)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722644a889) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1596ab292)) (leaf 0x16e2cc53897)) (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44688b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x19e3346584b)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14be9028a)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x102159) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2bf)) (leaf 0x19a31461845)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1656c3298)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619431843) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16626c49883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xcd593242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 41 3 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(start h 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x145e84506)) (leaf 0x1622b454831)) (.fork (leaf 0x1aa15422815) (leaf 0x2023e47a8d9))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x185703604)) (leaf 0x202304588a1)) (.fork (leaf 0x1d21c434865) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17627c4d893) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14b866)) (leaf 0x1822e45b839)) (.fork (leaf 0x10aa13) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x11318f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x19a32c6288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f88e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744c821) (leaf 0x12f65727a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14785e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1b616c2981b) (leaf 0x20238460881))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce35c63847)) (.fork (leaf 0xfa1b42682d) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x14f86e)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xda19422825) (leaf 0x20230440841))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be35c6789f)) (.fork (leaf 0x114195) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e4da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 42 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 60 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x142e7e4fa)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1aa15429815) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e234466891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x154878)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433865) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15d6b3294)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d81f) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2444788b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d636c678cb)) (.fork (leaf 0x108a0f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x14685c)) (leaf 0x16e2cc51833)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3646a855)) (.fork (leaf 0x18622c41803) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63bc758cb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x168eca592)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac31823) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa25449815) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 41 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 49 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 52 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x148e8a288)) (leaf 0x10e1b1)) (.fork (leaf 0xc21642a819) (leaf 0x1fa3ec798bb))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e635c69893)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x18c7112ae)) (leaf 0x1c631c61883)) (.fork (leaf 0x1d61b435863) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2744d895) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1626bd296)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd619c32863) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63746d85b)) (.fork (leaf 0x16228448889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61cc31833) (leaf 0x120890))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1488e0)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x6704e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3646b897)) (.fork (leaf 0x19623c45883) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1736df2a0)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xee1bc34867) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc39867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 43 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 62 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 50 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 55 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x141e7c4f6)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e43a869) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x153876)) (leaf 0x1141bd)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b22e44c889) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15aeae292)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14ce9228a)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe1742d81b) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc2f83f) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10f1c5)) (.fork (leaf 0xe21b435865) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x14d86a)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xd619c31823) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 41 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 48 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1448d8)) (leaf 0x1622b448831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e46c8b9))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x188f0a2ac)) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1616bb296)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1021842e859) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x10e1d9)) (.fork (leaf 0x1a224447889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61dc39853) (leaf 0xc758730c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c4748b1)) (.fork (leaf 0x14e29451883) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x15369f28e)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x87))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15623445883) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d232463889)) (.fork (leaf 0x10a16d) (leaf 0x11b806))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1706d929e)) (leaf 0x1822f45d89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21dc33837) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722c454889) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 46 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x144e82502)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215422815) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x15587a)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62744d893) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x15e6b5294)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23646b899)) (.fork (leaf 0x13e23c4580f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d636c6588b)) (.fork (leaf 0x1021c436869) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x12d653278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x14f69752c)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea35462855)) (.fork (leaf 0x13224444809) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21b43282d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17e2844f897) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14e8ec)) (leaf 0x1762cc5583b)) (.fork (leaf 0xea1b432863) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be3446788f)) (.fork (leaf 0xf21d42a835) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10d1a7) (leaf 0x139e6c280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(prev h 42 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 45 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x149e8c288)) (leaf 0x16e2d459893)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235469895)) (.fork (leaf 0x1021f43685d) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2b7)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x17a2844e895) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1646c1298)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xe61ac32863) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1576a7290)) (leaf 0x1ea2d452835)) (.fork (leaf 0xba16c2a84d) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4781f) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x176ee62a2)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc34867) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e639c718c3)) (.fork (leaf 0x1422644b889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x12581a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1141f5)) (.fork (leaf 0x1d62b45588b) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 43 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(start h 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 51 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 47 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 56 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14167b4f4)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc798d7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1a233c66851)) (.fork (leaf 0x1021e43b859) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x17a6ed2a4)) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0xce18c23827) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1722844c889) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x159eac556)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14c69128a)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x10c159) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x165ec4298)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xe61ac33863) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21d439835) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 41 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 57 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 48 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(bitC h 43 0 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x146685508)) (leaf 0x1822c456831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1568fc)) (leaf 0x18e31461883)) (.fork (leaf 0xf21a432829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d88b) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x160eba296)) (leaf 0x1722dc54839)) (.fork (leaf 0x1021842f859) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1b23544c859)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61d439853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e891) (leaf 0x13065927a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x15269d28e)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x85))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11e23445883) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a232463889)) (.fork (leaf 0x10316d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1be2844f81f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x16f6d729e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xda19426845))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13e2644b893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 42 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 50 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 46 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 54 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x144681286)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xea1742c855) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1a233448851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1816fb2a8)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c32849) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1de39c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15deb4294)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d633c6584b)) (.fork (leaf 0x1021c43786d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e821) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x14ee9628c)) (leaf 0x1e62dc59833)) (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3746a855)) (.fork (leaf 0x18624c41803) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac2682d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4d897) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1696cb594)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xd219431845) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d432855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 42 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(inc h 59 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 49 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 45 3 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 52 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14968b288)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a849) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e636c698c3)) (.fork (leaf 0x104a07) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2b3)) (leaf 0x1c632c61883)) (.fork (leaf 0x1d61b43582b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c64869)) (.fork (leaf 0x17a2744d81d) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14c868)) (leaf 0x1f22e45a899)) (.fork (leaf 0xce19431843) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a22c448889) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1a23344684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xca58d240))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x1c629c51883) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1566a5290)) (leaf 0x1ea2d452895)) (.fork (leaf 0xc21742d84d) (leaf 0x79072))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ae34c63897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x151872)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xee1a433847) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45588b) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 43 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(start h 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(inc h 47 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14267d4f8)) (leaf 0x1da2f45682d)) (.fork (leaf 0xb215429815) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c234466891)) (.fork (leaf 0x1021e434839) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17def42a6)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e2744d893) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14a8e4)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x10b139) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d63346584b)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x14d69328a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf61742d84b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1b235462855)) (.fork (leaf 0x12622c41803) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1181c5)) (.fork (leaf 0xfa1b435865) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1686c9590)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c31823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2744a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xea1cc32855) (leaf 0x122894))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x16e2a4538a3) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 41 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 58 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 52 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x148689288)) (leaf 0x3603c0600b115c2a048030)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1b635c69853)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1578fe)) (leaf 0x19631c61883)) (.fork (leaf 0xf61bc3686b) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x161ebc296)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1021842c821) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1be3746d85b)) (.fork (leaf 0x16224446889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da374688cd)) (.fork (leaf 0x1e61ec39833) (leaf 0xc8589310))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16629451883) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1546a128e)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x5702e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be3646b8d3)) (.fork (leaf 0x13623c45883) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17e27c4d81f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1508f0)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e27c4b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1dc39837) (leaf 0x124898))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 43 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 50 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 46 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 22 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x145683504)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba15422815) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1ec3585b) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x184f022aa)) (leaf 0x2023045f8b9)) (.fork (leaf 0xe21a432849) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15eeb6294)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c436831) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x114a27)) (.fork (leaf 0x1822844e899) (leaf 0x13d84a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x15069928c)) (leaf 0x16a2cc52895)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c470881))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3544a855)) (.fork (leaf 0x19224444809) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43282d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1be2844f88f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x16c6d129c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xca18c22825) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432835) (leaf 0x123896))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 42 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 60 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(inc h 45 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 53 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1458da)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1aa34c62855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2bb)) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x164ec2298)) (leaf 0x17e2f45d8ab)) (.fork (leaf 0xd619431823) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a625449883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149862)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2a81d) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15a2744688b) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1776e72a2)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce1a433847) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c668c9)) (.fork (leaf 0x105177) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(start h 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 56 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14167b284)) (leaf 0x17a2b45582d)) (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1a233c66891)) (.fork (leaf 0x1021e43b869) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1528f4)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xee19c31847) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x159eac292)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b6334658c3)) (.fork (leaf 0xde19c2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14be9051e)) (leaf 0x1762d459833)) (.fork (leaf 0x108159) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x63e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63b4758e3)) (.fork (leaf 0x17a2744681d) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1656c3584)) (leaf 0x17a2ec598ab)) (.fork (leaf 0xe619431823) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21d439865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 44 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(bitC h 43 0 3 (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(finish h)⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x146685286)) (leaf 0x1822c456891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x15687c)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432849) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b627c4d893) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1606b9296)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x10c15f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc658523e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844e891) (leaf 0x12fe5827a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1478de)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19231c62889)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1d638c5586b)) (.fork (leaf 0x17e2844f81f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x14f8ee)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xba15426845))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x117195) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ea1d432835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x13b66f280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 50 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x143856)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xba1642a845) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1e234466851)) (.fork (leaf 0xfa1ec3985b) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1548f8)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15d6b3564)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2444788b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d633c6588b)) (.fork (leaf 0x10c16f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c22844f89d) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03803405004) (leaf 0x1468dc)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b61742d81b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b23544a855)) (.fork (leaf 0x14624c41803) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b43584d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x104147) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1696cb29a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xda1a432863) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de344678c7)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 49 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 2, 14, 22, 38, 70] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 52 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x148e8a512)) (leaf 0x1101b1)) (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e635c69853)) (.fork (leaf 0x102a03) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x18ff1862e)) (leaf 0x1a632c61883)) (.fork (leaf 0x1d61b43584b) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a473869)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1626bd578)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c32863) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16629c51883) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x155ea4290)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xc21742d855) (leaf 0x6a054))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be35c698c7)) (.fork (leaf 0x15626c45883) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e25c4781f) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x173ee02a0)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc39837) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 43 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 63 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 50 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 47 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14267d284)) (leaf 0x17a2b45282d)) (.fork (leaf 0x108153) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233464851)) (.fork (leaf 0x1021e434859) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1538f6)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c53867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15b6af292)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba1542681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0x102139) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744680d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d63346588b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14ce92522)) (leaf 0x1762dc59893)) (.fork (leaf 0xf61742d853) (leaf 0x1f63ac5d87b))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1b235462895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1131c5)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1686c929a)) (leaf 0x1f62f45d89b)) (.fork (leaf 0xe619c31843) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1d439835) (leaf 0x122814))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc59873)) (.fork (leaf 0x1131a5) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 48 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 52 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x147e88288)) (leaf 0x1e22c456831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b635c69893)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x15787e)) (leaf 0x1c631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1616bb574)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1021842c851) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1101d9)) (.fork (leaf 0x14224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61ec39853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x153ea028e)) (leaf 0x1722d452835)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x5602c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19623445883) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1d632c5586b)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x150870)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0x124818))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 43 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 50 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 46 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x145683286)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1aa1642a815) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x10b121) (leaf 0x1558fa)) (leaf 0x118a2f)) (.fork (leaf 0xe21a433849) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1762744d88b) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x15e6b5568)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfe17c2781f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e27c4780f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba344668cb)) (.fork (leaf 0x1021c436851) (leaf 0xc4581300))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f891) (leaf 0x12de54278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x14fe9828c)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xf616c2984b) (leaf 0x2023e470881))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1aa3144a855)) (.fork (leaf 0x15224444809) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x11a804))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x16bed029c)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xda19431845) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d432855) (leaf 0x123816))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 42 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 5 (by decide)),(pinD h 60 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(inc h 45 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 53 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x149e8c516)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021f43683d) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2b9)) (leaf 0x19a324628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1101e9)) (.fork (leaf 0x17a2844e88d) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1646c1580)) (leaf 0x1101b9)) (.fork (leaf 0xd619431843) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3346288d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x157ea8290)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xfa1742d855) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1be27c4781f) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x176ee65ca)) (leaf 0x17a2d45689d)) (.fork (leaf 0xd219c23827) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1722644b889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x104177) (leaf 0x12589a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 43 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(start h 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(prev h 51 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 47 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 56 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x141e7c284)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e43b839) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x17aeee2a4)) (leaf 0x10f1bd)) (.fork (leaf 0x1ce19c31847) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b22844c889) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15a6ad292)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1ba1742d81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1bc2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14c691520)) (leaf 0x1e62d459893)) (.fork (leaf 0xf617c2e85b) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021fc3783f) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x165ec4586)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd619c31843) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1d439865) (leaf 0xced96242))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 57 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 48 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 44 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 51 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x144858)) (leaf 0x1e22c456891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1887092ac)) (leaf 0x19631461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x160eba572)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842f851) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x16224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba344668c5)) (.fork (leaf 0xee1cc31853) (leaf 0xc758723e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227448821) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x152e9e28e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b232463889)) (.fork (leaf 0x10716d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x16fed829e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc39837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 50 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 46 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 54 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x144e82286)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xba1642a815) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x181efc2a8)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd219c32829) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de39c53867)) (.fork (leaf 0x1762744d893) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15deb4566)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1be17c2d84f) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4788b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d636c658c3)) (.fork (leaf 0x1021c437831) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1822844f899) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x14f69728c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xbe16c2981b) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ea35462895)) (.fork (leaf 0x18628c41803) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43284d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac658ab)) (.fork (leaf 0x14227c4b88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14e86c)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219431825) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21d432835) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1408d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 42 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 49 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 45 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14968b514)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b21642a849) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43d85d) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2b5)) (leaf 0x1c634c61883)) (.fork (leaf 0x1d61bc35863) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c54869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14c8e8)) (leaf 0x1722d44c839)) (.fork (leaf 0xce19431823) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da374668c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1662ac51883) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x156ea6290)) (leaf 0x16a2944a835)) (.fork (leaf 0xc21742d81d) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13a2444688b) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3382f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1518f2)) (leaf 0x1822f45a89d)) (.fork (leaf 0xee1a433827) (leaf 0x20238440861))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1d639c71863)) (.fork (leaf 0x13225c4a889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 43 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(start h 2 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(inc h 47 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x142e7e284)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c234466851)) (.fork (leaf 0x1021e42c839) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x17e6f52a6)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15ceb2294)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc217c2d84f) (leaf 0x15222414809))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44680d) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d633c658c3)) (.fork (leaf 0x10616f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4e891) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x14d693524)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xba16c2581b) (leaf 0x110a1f))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3646a895)) (.fork (leaf 0x14622c41803) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x168eca29a)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xe61ac31843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xea1cc32835) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 41 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 58 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 49 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 44 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 52 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x148689510)) (leaf 0x360300588ae1582a048030)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x18bf102ae)) (leaf 0x1a631c61883)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422744d895) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x161ebc576)) (leaf 0x1822e45a899)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224446889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61cc31853) (leaf 0x120810))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x148860)) (leaf 0x1722d44a835)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5b036))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x172ede2a0)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33837) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 43 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 62 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(prev h 50 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 55 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x145e84286)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1aa1742a815) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1857032aa)) (leaf 0x2023045e8b9)) (.fork (leaf 0xe21a432829) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x15eeb656a)) (leaf 0x1822e45b899)) (.fork (leaf 0x10115f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646a899)) (.fork (leaf 0x10d18f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c428831) (leaf 0x11f80e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x13d8ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x150e9a28c)) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15226444809) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1942682d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14227c4781f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x16ced229c)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10f195) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1942a835) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13ae6e280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 60 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 45 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 53 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14b68f28a)) (leaf 0x1762d459893)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea35469895)) (.fork (leaf 0x1021fc3d85f) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2bd)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61ec35863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x164ec2582)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61ac32863) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16625c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x121892))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f63dc798b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1498e2)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xfa1742d84d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1776e75cc)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ce1a433827) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1422644a889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c2344678cd)) (.fork (leaf 0x106a0b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 44 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(start h 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 56 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27da1b2c4e509da01f428a81fe86c731b40a5857704b5065653b819514f90d8610588450f821eea1afcc6f027e098a1aec20b0f821fcc3dd435b83da0b121acc95d14ed0d5e53f8d3514f90d4e5cd8351839231b21a7c8ad06510d0e4f98d3313ed0d065f58bef08490cae57c8afb03f90ca650189fd04090c9e1fe8a77064b302463a4323950e0c8a18cc31914ca0c8e54582048643286450e81fc863f31bc1318cc304bd0c7605b8c6e863727d4638431998e629840cd8a64862f0c4c18ac3fb07ee07e2189c377050d0c461ec83df03fd0c3e899914284bb09747b7430d84ba3db2185c25d1ed50c2612e8f68860f09747b3421b84363a0a182c21b1d010c0e10d8e7e85ff086c73e42f7843639ea116c22d1ce90bc61168e7285df08b473842eb845a39ba174c22d1cd908f611e8e5685cf08f472a42e5847a394a170c23d1ca10b7611e8e4e85b3002c72342d7849237d2166c2491be50b2e1248df0855709246f742a58452374a120c2411b850a8e1208dc08487090c6da424b848636ca110cda5049608846cb42a18496364a14bcc690d390a36633835080a3318c028428b98120a264af8b1a850f11e4233427d9f0225847c1425d9ec600047b2425b838a31b212bcb9118da01c4638425395fa2bfc0fe425198d6205c6838814848b372c6e680ab8db602ac639423d9c96082c726422d9cd239ac0a6cc6d029a31ba112ce591976396a10fce851d0e08760bf8c6c843739dc1078e78820f38e471b8cb31c1d04060808e228017002c7198e230432002c12382491c66041c6f28df51c0e002c12482291c66041c71a8e1b1c3a383c7018df304a2378a10ccdf9195e37ea083ce231bb6328c6ee400b84a6041c1248df7048e37a41228dd90482372410e821b043e089411682190016450489f8d588017002c6b34219843235d2116c22d1afd08961128d8c843f087c6ce421b843636b210ec23d1b75041e1248247045209041218e0b1c1a37ec6fa8de51bce37746ea8dc31b6a095c110821d1b2a365c6c88d85020e360a12bcda50ece3682129c249048e08a470f8e211c1e093c7038df51bce09466e98dcb193e3732127ce0f1bf232a46fd424b849636041038d82849708746c242499bd608346f64247845209146eb4229848e09241148221043a369c6d48da11b2a365c6c88d8501fa360a124c2431b6d091e1208dc4848b0914121823d1b7109161208dc6848736bc0018db0848336f41048dbe847b086c1148daa8437087c10d8d9a843f089410f8d8a844b08b41128d7c845b08b411e913f227a355a11ec00b1ac908b610c8d728453086c1108d988437087c10d8d88843f089410f8d7a844b0894114913d22763552114c00b1ac5089610c8d708443086c10e8d868437087c10d8d78843f087c110913b2272354a110c00b1ac1087e10c8d6e843b086c6bb821d043e44dc89a8d4e843f002c6ae421d843235aa10dc21b043a44e489b8d50843b002c6af421b9ada08666338d688017318c6ad40098012341400542178012340c0054215801234040054213801233fc0054211801233dc0054007801233840054005800a3244003420f800a323c003420d800a32340034003800a322c003400180023224001420b8002321c00142098002321400142078002320c001420598d2319463e41ff98ce318c63d41fd98ca31a463c41f998c6319c63b41f398a2002a0e1cc2500150706610800a837f2bac00541bb95d2002a0dcc975000d06de4b98006836725c4003419f92de001a0cdc96d000d06664b58006832f25a4003419592ce001a0c8c965000d063e4b18006831b24ac001418b9242002a0c4c7ed000d060e3f5800682bf1f9c003415d8fc6001a0adc7e1000d05663ee800682af1f6c00341558f6e000a0a9c7b1000505463d68002829f1ea4001413d8e0e001a096c703000d04ae37f8006824f1bf400341258df2001a091c6f7000d04863618002823f1b04001411d8d7e000a08dc6bd0005046635d8002822f1ae400141158d6a001a089c6b1000d04463548006821f1a94003410d8ce6000a083c667000503f6332800281f7001c331800481df001c330800481cb001c32f800481c3001c32e800481b3001c32d800481af001c32c800481a7000c32b800081a3000c32a8000819f000c3298000819b000c32880008197000c32780008193000c3268000818f18fc00440c58c6e0022061c60f001103062cd8008817f12ac00440b986d20012057c367000902b61b2800481430d84002409986be001204ac35d0009024e1ad800481230d64002408f86ae0012046c3250001022e191800081130c840004087863a0002042c31b0001020e189800881030574002407f82b6001203ec159000901ee0ab800480f3054c002407782a2001203ac125000101b6069800480d3033c002405b819a001202cc0cb0009015e064800480ab031c0024053818a0012027c0c3000901260468000808702240024035810e0012019c083000900c60408004805f01f4002402d80f60012015c079000900a60178000804f00b4000402580560002011c029000100860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x378c298cddb0dea3772296ce371c721e9c3d0820483933f3c7f18fe51faa3f5c7e48cf11f7d0716051809680ef31b40e280770391148610681fe8a372b245628c808a330cdc2124515971a2df45b9451396ea34ec5b7450fa16a148485b450b8e1e19f433a4509944a1b3436245018e1a1c3c0fe44f787ea22bc1de43f5916222d419443f387ea0fcc0ff425998de050c12c44f598ea2f546a08bdc84c7098c63744f3841213cc04d809689e7013c029823289e301b402d823289bb31d46048af117a9135e4098c6a824b1e0c09284d58f1e0812268c0f3092a11a2267c1ef03e207e2266cca1046d130e1348133047112b62ec826d046912760f880968863263c4c981fc882b154425d84e487a712d427383cf8a2a145c0ff43c998e22b941ea43539416285410241258f0604943bf425f95020d4c53b425984d2098203cc25904be01e41c9c26b03fd09de1198c9d046d00f678682771e1d00ee36687488067209c4118c80805320944158c80804f31b4638849d0afa107c1e581c50122009603b81fe804731d4012803d007600cc01880270052008c1c98c6d0792102463543c998e20e441ca83cf0b12258463683d3029a073c1798c6e87631c4c55e43938c5600f209ed101220610545f68c72804b00ec6358b83004900fe54e8a97040900e64c28afd16dd009601e803b18d600e4018803f0006009c0118025040e31b41d88c71027a0e4c2558c6e8727055c22e8c6f18da12b460482f306a216245788b22827b31b4635813d095631ba09ecc7115ca31ac6378c6d05e60d4420f858907260f244c287f303fa0f0438686ef027a10c43a844778bbe1092209ccbf03950ec601e803b0062009c0118c6b076231ba204cb9108110ec61d88c6c88172ca45978c8087630bcc20543a787822f5201ec03d18e90e6657a8af303f90c9e1e78c70831b3b0476b41239e1a09bc787403d807631ac5c1803c822f1e443c98496807b0c9c01d803d006600c401f8039004e00a40118025040e048c6378c6d18d60e64256815708ba11dc6358399095a11740ab83b10776103c0c68413022e0e9c0fe447798e20e441e7858912c211da209c49b15c2104a091c02500460c9c0148039007a00ec6358033007e000c0138c6f07620e641dd812d1812126c2668d170246130c54044cd981210c453d8ae112c20e42265cc09145e2574262ca811a2e29ea261c487040913065348c72897f04640a881fc831b2e440c644b392ba0f12257c5d7046d11fe2938c7e864f0c9c63743c398da073c660835082a7054c1e144118eae1d9c3a54405940e12ca1fcca9519010f16604832b163d0e7e875821321d90e664788903075a0e1e66a82bc86a7049c1cf4327807631ac01e8039006200fc0138029004600941038327070e31d4636839918da000c1798c6b18da12ac2568ae5039e0d441a9814d078a12bc244812b170610444af839c87330bcc245438798e231d4636847f05e6122a193c025004e00e401d8c6b18da12ac0118031007e00a41038c75095a0e1c6368ae507762b0c19382f307310e1e63884bf18da00ec6358031004e008c103800d070e101465f83f8897f0bcc245447f98da0bcc6368351083e162423f44b9a16a42dc59a8b37040912ce3c98aee8873257c6048438895f2b0c1cc8326870f1bbc1c344ad98da052c17981ce895723c417983ac8733073c1a9814d0dde0e62254cbd91a5a2f7a253c46919e61192252cff9201d128e837821120e112668868498831b256c0c68b20893f11740ab8b2088ff2e0c578847486ab16441aa4411881e104423f847708ba081224ecc710afa0f3a24dca29146611920acc159222d12660ac911488431084639449798062fec640448d92ae0e8a0cfc19f036e270a245c2bf19a20aea244c8f10e221d2a243c18f0322270a242cc6b11e21fdc0ae44839872300c48a8c5482bb31ac409815d1021117622e8c6a88ff25540cf8477963a352c59043a798d61fcc3de8810825b04b41d344758fee31045ba43a7874e08120abc15718d5104e604841288e31c34362445d8306057c407445398e215f41e8444595a22b0c2334439878229da1d3c3a70366270a218cc0906ae06540968204884310a4673842a874f04b41d3441f98da15f41a8441b96e635345b84419a16a146485b4415a2021784881441392be29da208c9d513ba271a207c9c51a6e270a0acd111042a444a0abc15702b2203a205c62b18ea0d445cb8409970625f41e4440790b2215c0fe43c194620f021fccc6d07f2072a202cc6d06a20fe62be85891706310412983f8880728045c389c688031dfc68d878087ff23c4388874887f31fdc5ba43d398ea2bc46048b1a8793310c5788b76878f2bc414543c3829e20421e0ca2f03f9073e0e78c6c877b27fc5008c8087771d2468d8746851b258414643b195a22b0c23443ad92060d6a09ecc0906ae065409e820487572ff46028c80874f066c10243a394fe351453c439f83720812139cf0d04e63c3a193c95f064d0e7663889f11a6e27ba18cc31918e50e66195828a872f25f45b8439598e20e4467483ce872718c463a8af116e90e461e98c70871f0854308438d85f60b121c3ca310e2e2164362437f98d623c43fb8368864f2b2c5688c73064e119a1bdc97906e724fc4e2436998d61a245c1881086cf31c4102832912a6) (ReplayFast.packedGroup 6 0x182e85890c68c1342cc8624607a1624312302d08b213d180e845909c8c03413418645ffa04a40ea2fed023207517ee81290388bf3408c81c45f79ff240422f9cfd11fcd17c67e98fe68bdf3f4c7f445ed86063eea12ecf3304b917ae79a825c8bcf3c2478f45e59e163c822f0cedf1de5002e0058ece8bbb002c76645d39c4e0b72110c5d3044238022e9cdfd1c290b5e88d82d6860b446416b42f1a236447a173d119223d037e06f8eb68543037c75a400b81be002c75c424185423a7206fc5d305ce0c1417880df048239922e9c2a11d4117461508e9e85af447416b4159a21e056209ed0ff0279173e87e813c8aeb43ec2ba45cda1f215d21cfd0d5073d172e869839e8a9b43442a64541a19e1532298d0cb0a610c3682f830c8617417418544a3a0b6128c2a090688947128c83b455d9f86151613e8fac86073dfc18142ff9efa0bfa177cf7b05dd150e7bb82ea84fb0c1c2a185451eea09f47c245458a8a3e4a2a1c5431f4109767a2825c85c33d0c17042ab9e820aaa2a5cf3d05450c1e2e483070a963cec2ae8f4a8a97152c7ac45c99e4a171e78885c59df6170e77285c19daa16fe75f82f79d560ba610f8e9685bb38f4125421f8a6a087c17b82e91cba38ec16e421f843e3a2229ace250a6737f470842459b220912187cd8f04890b5e18782d70a6644a216bc2d722610c3e18785350a66449a29ac2d7225d0e7e1cf90e90a6a437a1cfc39f21e515362a690e70a6a43722a6c39f21e114c629890e50a6a436a298c39f21dd0c36186854120d90c36251907a86170c2c2a0906a8617128c83c4309861215048334309894641d2181c303061209f47c643098a8a3e6a181c5431f510bfe17f830304fa3e2a181c5451f310bfe2a18fa685df0bbc17f827d1f110bfe2a28f9685df150c7d242eb85d60bbc13e8f8685df15147ca42eb8a863e8a12ec25d05d615747a942eb8a963d82170c30d05c215747a842e18a963d7a155c30b055615747a742ab8a963d72151c309054615747a642a38a963d6a150c2a10606037c73082ee8543087c746424b84960bfc17582e11cbd092e10f8e8a848b0aac29882450546092c150854c8a17091c21881fd0d2e142a03cc07918dd127610480b7093904a61058179028a04a2284c2cf027208da1cbcb83072d133610584b7025e04a2261c2090a1104ce1348133099a130a2dec2070a150cb60008335096a0cb2241c20b02ee051c094403b8e2e00ea1d6c8f107590026004848286b70b441ad45bb8e9634443a842bd857a33241604161841e145c0a081d3026a05820a9c15318d5035610680d4884b109463945b9800224e2109c213175916de10a8c2a8b6b00144bb45b393de31c210bc2170c7916c65338c728b5f298c63945ad829a31a43eb40bb8dea319c05d45ab80020cb22d4ca6518e5169e1088aee86870d0c63845a593f231c22d1c20b0251108e2118c72884f109c6394429885231ca216c42d18e510ae2158c728b43083c3f740978412025a01bc207006d072e0e58c6c86d700141b5459f841e05822cec2130b41071e0e38c6c835706ac63541a5834a31aa0d0c1a118d5069e0d38c6a835306a4635459b84161eea130c26118dd0f361e68c708b33203c6354597902231aa2cac21718a50f561ea8c7087970f2c638459397b231d22c8cbdd18e9163e0048c548b1b2f5463a457397be31d2172cbdb18e90b2e5eb8c748487082436242198012192a06fc2e501be390471b87951c71037e2b982cb1c4608641658e230ae6037c1218e151bfa0aac29882450546092c2a682a11b1e32546c842199c1e384c10c824281bf37e406f8dfa8b17409c01f90288347068c635458781e203b40fc458590520c8a2c0cc6d02f2051412d457f8d1212222bdc4bd03f115e65ba8d3916d915362a68da285970b2c715413d827a441a2bac13d220915ce1658e2c848b09146e745318a62377a2b8cb8b16e915be07a81f7038915b611a8cbd0471159e8708b9321c50f867ea83e11fad071610483fb038915968138a8d2051158618a847d08d915767a4823d1e8d155678e8f011df1154e7ea8a051fad0f462bf8b9b18e107360e68c6c85f32fa45f28c8085b30cf42ef84e4859b2a245428c80854b11cc247846e849f15f40b485468493262c34089c4848f1fcc3fc81fc847b0be4637422d886e2a34639422987a231c2112c7fb0ffa07f210dc2070ce904067ea83f11fad002e1128553043608b41208e67047a0b34152800b0452091c1248e471c6e39246fc824f020237ec71c872f1b9904066e98de7020237ec71c87551bb904066fa8de31be6382470d81011c5d0a961528e0305b2041c70b42cd85b2041c1668e1b1c62002c7244553843e3a42112cea51d46154c74982251d29154e1208e6305e20c14173c21f1d1d09061738553059638c412082cd1c39154e72282cb1c56388c7218e39196a38da165c2411c32385c1278243844237fa120c221054a3812110c2cb0aa6155412082430a9a08822aac2451ba1154e2988de08a9b15346cf869b1b4115366388c6d1b4201cc6cf454b9eaa001c7ab45459f1e00147c845439f3a150c7ce83851f3d150e63889811f3d15068308ae520c514d686b8b8521b104f609e8c748a67448c10b912485af44ac004912c859b0a9470482d70a62091c6f242a5859a14cc12282a48a67))) (q (ReplayFast.packedGroup 6 0x3b122b3c5670cb91746379860086131a6437983088a63159c29844a38de6128a2dfc30f0ba1150e347854285df1a3c1774245861e09142df8f2c85ff1a3c17f45ed8d1e17b2150c30f05411dee1878240843f0914187821e81bf0c3c06f42a3861e1a3c12282a284fb0914187868f04f914ce18782450a6514d618782450a690bae122830f0d1e0bac7f84545848a0c3c2a245c1861e09142e04775848a0c3c2df8f2685ef0c3c12282f685d30c3c12282e885bb0c3c12282dc820f0c3c12281068bc3002c2f045cb8ace172a09ec5670279173e2b385ce8a9b159c2a645418ace1502302c6990c09180e34c860286171bcc185430d8de6413c18647738d32421a3b7c69921111db65678594867f251419f8c728ed707fc1e7833b09cd1d8e0d1803103511d7e0bb817b03f11d760ff83cf0672139a3aac2c319620b123a9c1231e3505ce63582d502e6068a352c95b0d491cfe2d78d2f0b511cf65118a2503f91cee0e38ccb039d1896635804d05be189239ccf0d050a3c3a39bc63118820af239ac37506f207e2399cc730152177c211473185a20af2210cc7308fa1082397ce390f2a38da396cdf90e2a37ea394c62b06251c9e0be82f305851c8e47d85968e430bd406d82c08e3b09141878ea905ed0f6e1ed83dd18fd1c6656b8abc8e2f0c441a483d48cf31a4433c821a8e1731b4179814b0399176e2ef85da8e133f046388fe31fca1c1e1f08fc90e0b3eac7d947039d761ae44128c6a8e031a64379908d1f8231c47da8fc91fca3fdc805901f206a412418590892132183484a908709464114818901b200e3fd437fcfdf1fc20f847d585d28c1b159c85786c10c1a173c2a086f182b2173424c86f08dfb1be437dc22516d91be64bc897f03f919965c186648ddb25f45b945dd95ca2b5c253400b861e177437c8ea70dee1bb400546f98542002a37bc6b91d251a6683e8af720fd0c3e72c813b1cb50916122868d061d1a3e347869918e51bce8298ad120a11bc689082d68ddb090406f45b18b6231ca375c32906a60e52020cc6b00821544373c1390345199e074866680c7018c01180368dc705f40bf8b6e826b074c09a46e1927625442dc46c38d862c8a322c78f0d0a191436fcd0f0e951b763c887931901130668884c0824b081434a812480c3008c03080368db715dc2a346d791f61a241dd46d182fa1b3e17d848a8d8f31ac3448b83048e0572326c3370d8d06664e38199138910463ab87670c9a1042364cc6d00de31b42c1814b02f6096a363c34b0b551b1605c843d03fd1b0e0cb8b1a810302040ff466d87ce07fa335c2f30cd9049e53b866b1502049c10246c1a182430c20c90a121511aae1bc83750401176e05486aa84973aec0f48ebc84433aa418342178bb6085a083c221020e092a35fcfb31f911af675d88211d791aee63581650d6d1ae675d81db1d791ade63581ff0c46011c31e46618cc231c21abc323098a0d5c4ab86e904091ad637781fc8d67081c0fc46b195161ba453e46afa12a42a2356c2e706091aae09c82308cab280c32a46a995fa1a92353cb8316dd1a9649f85b88d470e0c1be81f88403080410181f88d4307d40fb81f88d3b3ffc80346999ee20cfc7b94693866e07e2347cf71128a3dca33dca81024e29da33bc7bd0b3519d61728d4d0b2519ce0f3859c8ce3407c81a466fa06a4122336c17d057518a60378628869b0d342d5466b98e2254c54081b30b4919a66388329040a254c2d2466788fa119a332c24716dd198e85690c08cc3257c5c885a48cbf08b40ff465d8b9615040ac85cd05ce126418242fd85fa31fa32dc46b19da119a32cceeb1e01195e41485988cab1a1c32846539706271a328cb83138e34bc4e4464f800207f2326cd0f0e9d192e15d8cc70581192634389c7022a135a323c67b04351916342878f0e9d16c61918205128616c2321c78d0dd21e12127c551049d090e37782428ad715ac2a3464195961a2436c88fb0e91039e3c686d30e99038e07180e703f10f461e8857d0b6518fe5bd8b768c7b31ac0d28cb9035518d642c86370c6a101a31dc67f043505be0b781f88c730bcc16346378fea1fc40fe46358d02086a319c4b7096a07e2317c6d50f1a1d32209cc6d08260d422bdc4bb0af518b609c855f067a0b6467c84e28c5301040738167006d04d609a81a88c4f0cdc2d545a3828a168a312cc6b0abe04e40d08cc50345188e0e981d703fd187e05484248c3731ac02581d7034d0e261c4838b03f1185e84890a48613420c82b83088c2b40b48204613a0064072308d003202d183e7ed8ff084fb09f47e245d39f5e3f122a5cfaf1f95150e2a585428b933c4c79345c79e263cb2299c5331df917167738efc8b873b9c78142f785ee3b5a10fc21f1d65157674c8eb28a8b087c75643079d323ab2175c2a30aba3f72151c27d0a8a3f1a13ec27d05460bac1838f7884fb09f47d842a38b820a8c2e48f3e8b8316fc2e38f288b7f14d42e28f148a6b14cc2e18efe8a6714cc2e08ee88a670bdc2df8ed885ef0ba417b8ec285d3087c1748eae843f0b7410f8e9a880b2b1c108840488e328c43658209108e1bbc23844a1989a2aa2220cc4d10610176250805c873f18cc22042218442174a125c2211c4e092c29a8e3e85bb088416e85331c5104f61cf813c8b9f0e7c2e745cb8b96173a306d0b3218d) (q (ReplayFast.packedGroup 6 0x22fc39682a30c1e231417546f19186173c37848d582463bda348c8b70e5a15140c686f705ed191e34886468b8f171c15548cf90ae2bfc42648cd826221c2465c13910e123167df87bd1f81230e8848c17221522fe7f588bf1fd6287c7f648bf98e60ff47f645559e0e155245dcc7518822bc42c84475970611d2142c74d1a121d42140c285050207fa45cc12f0b4522de76881fb1da51d4e6378ef91e0a1d4a274c4ed197a13a245ac3930ad922ce24088aa916318c42b941758f5242b20b7c17502dd22be09982389143255c45048ad8b92150a11cc39303fe029c11c47b19dc6048c77587b088d711b4677846a9157125406e846c825304c409448a998e215f41c083ca914f2b0c568846e85d31cb4711872f05d122961c9826291372e145c18c6b0a1204e4167816511350b7639682dc90db3bb4780886c91471f747e648a18242047453d489f930a262c0fe489d815608c244dc763072509ee188827b07b5226609b823285bb1cbc16e4897880e2214637489588de32c423648938ff6166a448cb211a6a2c8a1b2c1ff06760d92447c2ab1e2e3caa445c07f03fd212e445858c899b07b43aa405b884a016c216414982921332155c84b0555150e425854285c3212c17045eb909617aa12ec84b04b90a8e42582a284fb212c13e42eb90960baa446c5df0272138c67c84e49117349c2b9488995e22e445bb48878af6153c2a3488585e60aea126c0f100d600da11fc24d047e15b2441c07304b52206167863890ff2b2c344874890fb31d45f58a1b0b2507267e781c8834f1f040d3487b82720b3c35080a3046121e6635804d02e521de38888ed11c921ce09b851709d521c62ef823090df3aec4148ebc90db048c78b4869a17e423430b4849a16a42dc59b88488b633f547eb81010cd9038607080ef0b610c6618c8c7290cf001410246058c0a0c1a432c269046d218e11b823305c6218605587488f371f243a580ab05c601ea18cc79b0631217e136826718fd2156422884703f90d4e7ea83531fad214e638858310a301c41e5484f8b1214bc5ba484d98ea28cc2c647a38bc61642317cc6d05e605f41b144c98992341c317479d8f3a1e8c25c484b9e720b8c79b40df81be3aa47584849a16a1e0485b45898b122e4463848438e3618ea041c231010608ca41dc33b09c5055608f815503f920e605482df046220de667822e805700ac0d54347868e16aa41ac961069616ca419cc6d02d2096a418cc7100e212541e5482d83b2075463f481994ee34fc53c481795720e1423347cd83fe0e4c053805780ae01a43e680d4902b2ddc6908b6c870f18ac0be82c6857f0e1c15f4813892a1a8c253463983da18e2408c71111c9203e5178358901b095c12d480b864608144ab8a808b7b03342de44c98daa1e343a744c7898e13243cc4807846e328411c480381e61b422dec2470b79200633e87508feb3c341408f0e8edf31cc2158ca1085917962f28f051df104ae3a5812b0e911a3e09884828c0b388c39681068c073f545098fd68ba31744302430d861a1812177c30d0c050aae15582ee85430a8476440df81be3b2a302c76f0c090c0e3b7909a85ff0bfc34783031f791fc617f8fb88fbb0bfc7db430ba0960c2a3ccc0f50fb916262c48c6c85c70b8c4818c6a804f1e6401344c181a62bf426047ef8c560b44074817d0c7119361be83f70c99187e63985df0c3d04d609a8c6a8d4b25e435247ed896a1932354c9850d511e0629587808e7f1cfc639473b8e7631b23f5c1fb043a236415d47038e063af22aec5bf0ab91fa660485728fcf2e0c0cc47e597d60b9214ad04906150a4e149829508cd1f8e0bd806f006d1f8616982c918fd1f7e5c1868913891f7607b81f88fb7124c310846e8faf286c63a40ff81d203fa3eacaf118e919d633a8c748fa703d404b47d198da01c42c4835103d6079463f46158ba2180a1f5c3eb0c2a31fa3e3c7c70aca31ca039c07318d91f36027805304691dce81884a38ee6411425147cb9d7600a475e406980b601b411a405780ae01a411a47c98e9a341c3a745859d763af435e85848f8f409c21e90288cdf407c337830a8c2b3f5430a8fd687d73f5c7ea83eb0f8b154c63847bd9faa33c47eb43ef87d60fbc63f4615940a0fbc63843098c2a0c223ddd0970c191e9e636817d0f4d1ee63fd8af516d90a264be8b8516ed05c65c8828882db05b40b881f8870b0e144c08c708f6f31ac34489030b2d1ed605681fe8f6708c402c82368f633c0478b472398d61a2439147af81ea0e22300d0ad0c0107260e4870884e7075c0d6403d807a09cc63f439384d20e4a398c0e90e611eb60f684ac88ff42d485b850f08fd0e3e546838e8f0314a40ff8b350f011eae03381fe8f531dbc84c47a78afa096a3d0cce308511e6e36a82048f3331c463680670afa0c9c021841e8f2f23b436c87488f1721045f58be08f03000c102477f92ba16e23bec6e104091be616f82308de72e0c5bc4031806200ac0e5469b8602096a0d3c13b034d1a6663885531fbd15ae23e83fd0cb515262a4856a89ab1e3426a4341867a0d0203dc23100f608d2039c0730d3631c232ec54f05b10ce619c84e2844f01a402b822e8447089c11184e48c0343042a085cc8b5f2b1c5678c8089830cfc37c85b8861f31cc26085ae84830c3c7548c6d18d63a5435c82411d62) (ReplayFast.packedGroup 6 0x17fc48c499795960cfc63a8a1b18822e0c12484dd00be101a138cc3117ce16520c0c27107b505e60c08178932b053412d4663a062198a141c28304fe07fa4c8c221131b1bdc49a498982820742019c03309ad026652e8ffc811f023c04c822880af029402b41dd83ba167a4c1c96112be08a2110c55d0442238a4c0c32b0efd1f3e0478099079909de13482768cef1f3c33b417982f207e2413c6891706227c4e2451b95ca0d5a13bc13704ed044e413803302260454166851a92ff310463a46a595f21a924a4cf1705c11e5e11289488d0b1a143c7874a8e371c6c3cb497985c61d2a4bbc6850e951ade00c801700361ada4bacfe30bed1fae07982fb0fd524e663582cf027206a218cc5b1041a0d4a0b9cc6b0aa204e40b9430f861e0c6246bcc711f820f8449c47bb862a235a187c943061d1b9e2a887ba89df0b7c37342d78aa204e42ef84ee82b3056416b4973859a25c653e8d3114f5252e026894a92df135414244cd85e613324b6c7f11f990c2e819830a92a70a5417090350fba254c80f4945928a0d4a27bcfc118e23ed42a58fc91f560f844994305981213da173c2e7060925ae3cc877492d33eac3074797959619fc3cb4967820e0c1a4a9cfcd129b3f8c47348e9a026184246bc47911ad23864a69006916f22b438045d39f56152a0dbcee31dd6170c0db454392b2150a2d3d0212069146e28d85a68a97152c49988e90aa63f042e9487b9dc614d445688d502cd09ee13d827907b520f6009800d10f50fd657a883d07e91a3e4bf870f116d17ae25b81f50d1d0bfe2f582fe84bb097417f45ed8bd617b2178c25d0bd905660ac82f085cf056417345f791c217da4a7c8e12019239e470900a85430a8447340df81be239a170cf3105c1238e76388e28aeb15d463a4197832e31c244bc1fb112d233e4a78c748de72e44379486d919e31d2070c0fb01c116f606485bc89830344260484f896205a42a886da8fdf07b43f746a9970a213a326c4b50c99150e51186a8852f01cc14b41c5838a31ba0aac86d18dd043608681548a6714cc2a143998732254a4b2c48f10bd22fe45f90b6816f02dc40948918f9e22440af889291030d142d5404586f2011224ec0a30939026e058809a8eeb059444041678eea150a022c167008924ae49590b49233185481a89189263063449849639e2e171a0e2cef910d902de05b81c48557404c80d4245848a0aaa4adc9cb1a72270a266c2cf0999236e638895f11b5255680490132035159e303856692a7227c48981fc92a306342e145c986de1342299c533024617224a7cc2d17ce15ca2bac85510f90ec661f898715b20ec2298c5410a6215d2120c24111c523a67f088e8929b3ecc49c494b89020eca47ec47908d91db66168b7f11fa1db245cc4ed1972139a0b1c163117125261cc8578928f18c41658beb18e9251610785b0927b24f42a14521a16a42dc25c852b0a5214820cbc955032e2c92327c64f0f31198e14a84a3061a0c0c3038662928318348469094927b248c2e4493b966e1e023dec2f305c61d5234cc8e90f7a1a6249ccfc9126506de63781231e2d065e0db8196926f3cbc17047b580861ed249acec511c524ce7ef88e88c03172c24cd01f02b240d4178829505ae1ea430084989263170c447492fa00e406a496cb731a462dda495c7bf216d24a60c68eec924f07b444d492583da1422491c18d0b89180e7ea8fd70c06283c64049219f6a3f2248fcfdf11d2401a1f3cfd507ce3f5a37fc6ff11d1247679582aa8137026c04b491b9c1e388c397853292330a5430387a90cc742b486085410de1175e0f685d704da14222e0c5c10a85159e33185668f7f14a429581fe8d9f03cc36746f395e231043fb86f287eb1efc3e78892869f0fd41a7491787c23eaa3c5caf1188230243c5460f8ba6183a489c93f0efd236e21888da9223001426a40b5816a07fa487c14d04c5242e5fd8572921307b463746838d061e3c2dd49078a7a07f2379c97d0de524161798c6e8a7b081c285453798d61a245c1815c8a5f31d450d85370a5e14ec29e85390b1231b457886db0afa31c460483c712be2c940ad8c7115c21ac4638895f15c2202c34a839c9207255c26248ff89aa16ea47bcb350b6923d65688ac108d123be2a686f08d5b07b43934575827a15d435646ff9f8231c47da8fc90dfd163e571858e832f065c18d42819e1a0a0478748eb841a08120a1c1430b3d1eee09c87ba91871f243a7868d0345017e50d895d0d51008e011805e84fb09f430748bf965a2ccc640431b98e20c6c68685a4916f1a5c31d46ad82b212643564869a14242a443445cd8b9a12623ddc5e309c91cb646187ba8c1b230c3064701918622fc380471d916e1cb438e45679186159a307c8bf0c1d091639688b7048917de45f85f6894b22fc252421f8e5a087a13ec72d116e09f2299c72d116e14ca29ac72d116e14d22a2c72d0a89170639688b70b811dd639688b70ee90bde39688b705ed041e3968106831b22dc0c645e1916e1782005c8b700163b7c77a41599186056224cc8c3093123a645f8ff491cf22dc76e48e3916e3b6a470c8bf1fed237e346874891bb1d6c3b085b291b731c457086970b6513de4af8b24869f13dc1a783bc80bf017c01b48d788ce32b423742eb892a03cc2324045808a0932092c71115c2190c09242a3916e)))) (q (q (ReplayFast.packedGroup 6 0x2e440b8830518e2257c5c890c918da05a44be82f3035a11f416b41ad91da056c6208c7112fa2bc45c88b790e2231c44be81ad15c21982233c47b08e620b216bc0e908d62b942d9807304b614ec29c8466835b26c419489ad025500c663880310de631aa018c2cf219231b40b48c7118de286c63985df0aa204e426381ad027215446368169029615dc018816105ad06b65c886f313521d8c0ff833b15e206b4182461da19205340a583c7169e05c229fc7bf107607fa0d6c52909c505861348160806331b40eb8031035913b609c85df106e232a263c26b13d90b5e25881ff079e0cec16b4453a0521f1c32f4093812608a21f9c61d092611ba1d9ca7314ea1e1a189c85711e20e6c34486770ea21d643c784d5007e12320cbc4d5040a1ba43c340b98c56199a03eca2921920ddc50d8c7308f23514519854f067a1ca407b80f5112a15ec5728af100fa131c5b38b5518da114c4d7857d0cc231c43738197022227540b8830502b6081437483a3153a1dba03eca3314520c4c8648377143631cc3948479112a28c451785df03f631cc57280f7219203d42bd862b067a153c1bb847918de139421684ed00b604ec03e80b903fe0fcc1d9804b18d6091c5c187b70e4e31b2263ca31143631cc5148313219228cc39483770c562bc423c889515ca03dc07a857b067a153c6378d45145e1e8c272842d09da016c09d807d017207fc1f983b3009631ac1238b830f6e1ab463643f387e60c44638897d0cc10c4e50d8c73219228a451984c70a7e12f425d87990625038e864853f097a12ec07144c798e6432432e813b02720dfa040c7630101114e0be862b098e1b6a199c333084906660fe889f0a0219fc0cc84d50e9510ae0338350832343246368c6b048e1c5431d807301e61a3c4b08c710702114c45484490afa05f433c80e90d8e255c03984d5040a1e14142820d047a02ac441835100ee00943da808f0855063e0c78191139127d663589f38f821c8a4f8c0a7046527be322820493db029c11744fb89f6139a015c62303fe00ac1a849eb83aa079412841e983ae07a2421c98b044a210a17ac2f504020aea46dcc711722236a3d3c8430d1e01cc3d38c7092330cdc27348f3892a2462277c413039a019c479402d839a00b412d41a198d60b7c09c84ef198a06824e0c9c116e127a666281c6915711f445549e780b61ed421648a5914a31ba4efc96113be0f2a4f2c6f5063d0cb61a5832c8d4f1fdc35349e3a04217fc30a86070b9605642e68541218242b43d4829513c30aac81b49dd8bc61642099c1ed059e04ca3a8c5bb0ea21d2c0558ad10849060e0f681770262168a0afc18302be094227bca7d09ee29ea4edca93153632020e2c1c51239276681984a2804b010c01243e387c6217a4d4c169135127460e9813f03992146638849510a1273663681690afa1d1a16dc2db046d105609c8414938335245b7481198da059440847a198e61e8421349918b7e31b47548eb1132126fe0278055084d01660368059084d07860f08c6c93770e144c384a69353154409a414383fe0e4c0a141c585ba16fc758893503891bc62a086f082cf3be40b348bf917e42d2336c09f0cd909360fc8389049900ee565803a893f15ec24f46f18de225fa125cebb1d7a31b412589a8936b04ec1bf49a598ea30fc51484dc91ab31c44be8b910dcd0ec65618a29076107a60f484d689df13bc635404198d60b7c020474783ae019c20947218f32080444246e798e2257c57085b28c9718643108c7e8a6b25f45c285511111091617a82010c9506de16881ed0e41063616e85bf1d6224d4183818d036e3b8c29a824511aa171a321cae5092a190a31acacb0d121d1a28bc1370a2e139a01bc635006e2bdc4d2871111e21a242dd8c75143630242c68c7510b2215c3fb8af11706233c44f857316f22f8c5c58b8f0db900de63a86350e2226944da88591812286c4788683006e21fc36a84cf18ea302450d8af100be1b1c3738572936b31d450d84dc934b1fbc63746f984ee015a336c1390df10cae34484d683df31d419581ee87330fc4336432186420e624ccc87b0e01265e19380910795265611e8994920713543e448ff894a17e213dc3d907be09ea479c13f03fd204641681cc8d170e4c1f4885e84e323cc13840e381c6119a17ec6bd10de0812176c2ed05f909ee141827a89ef25841e44101926613dc1f38101050222b22d0c8210b410d5e35e886f0f962b541ab4635988231d2019ca890065146e4b0895f1061133e19189030409130638888f102ba23c447f4037870200da02bc39300ae07fa0f7cc0909e904a60f78128893f07e42678128881f2b2c344840e873723c440840378fee31bc4d28c75143626d457b8999181213d442c8857097a265c19a88f10afa1c44341862b0f321dd41cd8c6f132e26644d28c75143626d457b84b1181213d40be862b066a12f43cc87750e2223c4341833f040e01bc01b84070d161dfc4ae84cb16962d6424f832287370e6c4af84c08737017c44f839b00e618d21cdc39b0a6e146c19349b5932e33942be89ae8983130428549af82fa18ac2a349a983c207fa4d2cc4118e922de30a88b690171af4437880a933f019c19349998fde31ba138cac904e100ce54283230d0e00ca48cc58708d91f9663a88410fc907267d981c91f9e239c2f7901f0bee) (q (ReplayFast.packedGroup 6 0x404638444581a2260220ac8f108d506b606981ac880b032446d43f38192210a1ebc74718d90f2e4e88c6c8767286448943a794361e2a165cc750b2235141654391895231d21aec38513bd0cb61b6832c84e32e241384129897a04a2199c3830c510cbe51186a485b32fa43b6427588a6409a131c7e918e9086e06680d318ea30241d341f18036005c12541b58042007412541a9971618fa0d3c74d05c6230a040c4eb010206a20cec37d070608041be86a302da0522017c3d5005e0f2a0cbc1390abe0b620c8c33318e503e6107858a81c70f2c12d808d00ea1e62016c1cd005a222a05ccc710722326c1ea40af98122a02049c9010b29015e63980a9084a10a403d80a100ad023e17188f1058101f626a83b280632a3c56a84048057177c19b8414804f42f487a88ee804b2bc4864862b004a009c4208d4518824324636803114520e040c88a33143631cc5188a2f044a01f404783c10b221544037807100e605a4127802b07ea024c23e80e281271c44476809301ea05340da84450b36069c43a88de812728cc5148a1b18e60e041528c6f139a31b40b4857d0e220bcc05c80f5040627440e6865b0936111423d8ae5092619144168197000a07fc13a80b304c5023e039884280fb00940138841219231b40c88169146228bc1128c41006215f4514838118de286c6398d4514661c44476887705e624544ca83630b0218ac05c807d21920894620884111da18ac43b87110702081c33f88430eb61d2c22280f5005501f61e0859b07ea093c25d87990b2211145f4887517ca19140738285040a1b745c586c2805715ec127402798de31b41798025032231bc5188a2f044a00c450d8c731a8a28cc01581fb080e210c34785df00e60b3c63690c902d215f420981d913a227341c08c730f9a007c047802708f611cc249885f027208da015c19118de31b486480310afa05a44e8802500fa31041c08a1b18e6351416789dd012604e42a884ed098e00ac07c81a9083a1054271849f0a4602bc04a806f08ce124c1eb40f9814607c41184093943631cc6a28025188227740c88a31145e31bc63690c9006215f40b489d1139a0e045198093014e028c0ff808f00e601bc42183c1041607e41978414812731cc62089dd059e31b4864816913a2109421480a103da1f32047cc6d219205a44e8841310661874047842d13ce024a03ec19d0782082c5178025080e0fcc03e8b83219200c46378191139a31b40b48c410afa28a41c08a1b18e628c46a28a330c560bcc05c80f913a21cac158829d0f3223c4344821b0f820d7210dc9dd0f9a001419784d50ea106761f9807d219200c4637819118da05a45188a2f004a08942be8a290702286c6398a33040e262c3408725043601cc209819d0c5602e44d780f901ea15ea1f9d0c9006231bc0c88c6d146228bc01282250afa0e041f9898b0d021c9410d807318da05a4209819d0c560bcc4d78581097625aa1f9ca31145e009411283c1080e19da1e8cc6b17061a24242419180fa31ac5c18a31145e00941128c4118da4324018857d14520e046378a1b18e63514519862b02fa0bcc05c871111e21a2424284d701f2064414e82b106fe04ec6358689170612144788711188243241c0820b15fe215c4fa81530f321fb44ee833709761ecc3a8834d09ce1e343c08b1e832307f444f819910861e9c33c8ac7159e229c039814d02962b941a8882b104a2bc45bc8b8f0b5e064453a86e907a22c7a0c8caf103222c7c0e183a287a3102c10240f98d1223c43888b83146228bc1128c411a8a28cc24d844515ca12241ff8685025a066426a8857090e23943ac8a78804b31b486480310afa28a41c0807d18de286c6398a31146628bc315817d05e602e415280f903fa227c33f83d118d6091c5c185bd00e60d44578846b0d8e135c0cc8025105607ac4128ad1158e2b3c5d883f316f22e3c64082150a7500968648c6f146628a450d8c7300620e0405c8a3100fa03e444f8a2f03fa0f4463585bd00e618bc578862b18da05f4103857d05e6220c0a6807706a2091c28086790a162e0c33f82a51a8a18ec5aa86c3163608144c1820d0f6a0e6401289c7011e2b443b7463b98d62e0c12381fd0cfe227c864817d07022de42c88b8b171e07ec3aa82e309ae06640f5882515a216bc1f982150fc114ee3f086ac88d70b8c35643d1a19231b4637817d09990d9e42e885b050903e68648a331452286c6398031070202e46368c6f146235145178aff01f10d760d68c6d048e1a2447d835d1036053416bc1db039906b66358247170627ca07cc20b05e643240be862b0702133424586ad18d603e407b80f50f320b8c1238b830d121b1c2cb8153027615ec19b85df0fda0d343a884e7163e2cd426a403198da31bc5188d45145e4324638897d0c3a00c40be82f3035a0b5c317807315c20d9c864862b10050d9e26682f3219205f43158c7112fa31ac1238b830d12122c35680f905c61b1c26b882906ce03bc0cb42d79a8a31c4578817118de31b401882f3219205f43158a31145e133424586ad18d603dc1718b830d12054c28541ada19231b40be81cd039e01cc570895f07a100c66a28c711452286c5188a33145e00c40d686f318d506b66378c6d035a0bcc63790c918da05a41b1807318e225f45c8895f15c216ca0d6cc6d044a31c430e8c7315e2) (ReplayFast.packedGroup 6 0x18cc8508e2315ee310426e88d910ae21641bd8fc118e2383c16e85bf01be002c39789911de217943a98c6f0c3a3be43d882e105fe048c77187170bc643d4864889f18da3aa434889c10d4e226c2e2908d18d63a5400d801f07ce171c35c8139125617cc3f885c1077e2b2c02f8c74877f3f3437f8fff1fc6253c80384a513c50dee218862e86e704dc43241a38d120ffa09acc6b18822bdc09a86a9079631ba0c1c13b10e1053e3fb839a82432e2c592408797fa19d202cc059010e31c407a86a3056a0ac40d18c6c82372b2c1b94087810e310463a408798ea1bcc635813918d614d4158805901ea060c07483850e56021c6358c6d029d021e3cc838906f6021c31788890242046c5788b7f16f613944648285022e1e8a0c1c05918ea19044af8ae118da29dc63786ef03060dee07a83850f320e24000862884e71b4c142424f88a60812040c54f0db5016663a805918e2058c040840718de00043cc818318d9058e3fe868e8103016463880f704e631cc15a82b10e560a741278c6d0346058c18a868f053a1cac158827318e603a4127805905720ad40d1879918e6189c4b08337000231042ef8c7115c225f4277822503fa02041bd80ab044610940d686d315a219141df8b9118e10efe2bc8669109e22421bdc001044a31c44be8c4111ca0a145c888dc849f11c412180ab044502064be88f111da31ac1118509027202045c88b78848728c412141a3829e068a11dcaff04a60f04121416385621fdc1128c6b0002053c3cc412f8bc60b2a02cc27318e604bc02c82b505621cac14e80e9044602ac0538285118e23c4635823b02c62b4420e874f0d1a18f412788810c4631b2127c7990b2e31b20b1c12f053a1cac15882b504e601640748c73044602ac14288c711e231ac11d80a705720a9c127812f053a1cac158827300b203a4639822301560a144788c6b18de058c636424f8f320cdc4408627076211bc1df85a28477310451984dc8447177c46589b5046106962a7857d0a8d04be0978c6d11da210402c8c4104e631cc15c82b50e560a7407b80e9050a02ac36586d3034a31b415a82b10346053a0d2c31518121e64578822300020cdc440834d0f462b4411284270ea215fc342868d0cfe31ac31e81fd049e188c1fa8b6f087a08144ce89a111ee22e20d1c37f02760dea097cc6d11da210402c8c4104e60ac43958b8318d603a414280ab047623b43958059056209cc63980e9050a1b2c05580f7056a0a745c28c6d170604d4635884118820a9c346867f03460694129813b025e075c18a8c090f321e8c00083371102109c0fe81ff00da0154487889284771d2c568814f044703dc639831518121e6457887a30a31016602c8223170631aa111c05904e631cc15a82b1053a088c5788c0900b22e14620827318e60ac442087a318da08ec3cc833702721392111c8cb0bbe04e42848081814e177c5c28b8301020cec111423b82c631ba0dccc6d03ae10aa0a7c16318dd01660dc80f7029e31041398c7305720ad415882a7053a107c3cc8315066e22045788c6d049e2dd42c485a318e6177c09c80a700b208ea2d1cc6d0c46119c637441f98de058c63641b9829e0ac43fe87fb18da06e423881fd00021e640b18c6e837331b43fd88d90ffa053c1398c7305620a7446580ab05621cac63783c10486058c327414f98d631bc47887f7188209cc63982b505621cac1bf83d10d1204ec26a8005029e1fdc620827318e60ad415882a7053a210442c8857113e177c11b839318da060c03381e90f32107c0008af10cc9053e4728c6d0eb21d6c3b085a30f32000419b83f70c9a0d341f983a315e230240dc8a77163e053c1e04597830631ba297c54f0a5e151a285c6890b2d0dee2d18c6e807731ac478868900762b2c207837b128618dc187427398ea2bc41398c6d18de31040c187990002101c60484f484e731d41398c6b188203dc06580c9019a142c6388c6b18da00dc3fb8b8313162702139c0e902720ad4158872b053a31b437d879918ea286c0008acb027209cc63a8a1b1882231c26e42738e4a1b64139472598ea286c0008acb18820eec33f840709b9017e02f827398ea310426e8717118e101c2f1867f10c208c2025c04b04e51c5e63a8af104c51bee2d18c6e8d233aa46368e0f0e5e1a42286c50d214119066048c748c6b190447d86d91a3618d2361ca1b0ad631ca1d9caf3076513461c2898712fa134463841cd98da073464d81ce8d4b1af4475824a8d031fdc10e888518d90e2e10e87f718da0bcc16240b18b16000c13a402d805a05040ff40238716008a04bc09d0162025a33cc377135d0d0e50183428ccf178c2c8465f867608b4211465d8e2e07fa324cb91060918fe6048a768c770bcc637462f95e22e445b6462995e22e4437d461d9812098c693858c8bb724cc80389e28b2b23a4819456398da0534482825a8a771e7445f40d58f2a0352291c943139d13be57e82530d2e0fca004cb9915ce0022275c2df0bb5018603081f8898331d41e084dc8953177c4f8449b90e6339428b4489824631ba150c2a11d76037c3bd8e951d26333475e448598da31ac0ed882e88d72e142b140518d1a0142019c03318d5044e411811288cf13bc636430f898231aa17bcc7315960c3a126c49515ca257c1ce417982f209320e2c2f70389114e3248c6a8203))) (q (ReplayFast.packedGroup 6 0xe5e46b869912650e1e44f865286eb07b4637435f815221c2143ca3318e90046008800d062a0a1a1a2c0a900f50c7663680710b06134a137c03f00061b1212dcc73014611da110c429084e2b4419f89ca829308040a481f8836f1b7c3a7418797162dec5bc417384de31ba082cacb089d040e4f4825a81233f0463884d90be6245c3ee404d98da013474a88f11d2605942668c6e81170f941f1407995fa01e2026cc750442041c71182dd1c1e1d0c3a28535009a28cc50d8c7308fa0904045804d146228bc120877b0442041c71181b7048e286c63982dd1c1e11f451980dd1d523ac449a8ebd101201e42898631102e2e4420d408b98e222ac1c2836f1706187c19f89c480f3094c57f853c809b08840838e23009a06dc120404d809a08840838e2305ba383c06e877b05c6040c3188173030e090463682fb071a05fc3af808b00f205cc11081071c460b747078241009a1dec63680dd05c6061c1c6875f02ee05ec0bf81030c6214d42b781050ac20e147548eb1126a3af440489c080f30d146398ebb1d7a07c42c281af10122bc428c8513070a31c4418849506ba0c9c2628091182e0c7403c4345926a3aa475841b791e203fc63641b190620244193418791e209020b9c1ed18dd040e0268221020e388c16e8e0f01ba0b8c636824111e20af436781f70ebd0136026824081c305941c6404d809a14d411081071c460b7470780dd0e861d143a0877b05c623e4478890118da03fc5c180e103da31ba070c38d01c21cdc10e838506fa2dc44e38c71171a280c0818ea90d7a1232070cc6d05f6005400780dd071a0af41c3821d011618c47548eb1126a3aec75e886f0d7a20ac0818c71106212541a2856101c21a92081cb8312fa1a3c2898397089e271c129820513fe274c4eb86e5075629da045c1b11d52022a07fc62b1005036e638849506bd022e75d848c809b0dd411082dd1c1e120400a800f0a6a041c71180dd0ef60b8c04587bb0152158431086190922040c07f804d18d623ec6368ea91d6224d475d8ebd03d6079463f87ad18dd022e11082dd1c1e31cc06d85470a6a041c711877b18da3aa41208eb1126a03741ba81731d76061c0d8840918e2214404588b2830f12ac6374173836e31ba06dc375001e004c11082dd1c1e18ac2a7857b01b621e42978c6b030e05ca2a3c8f1048114d66378221020e388c16e8e0f01ba1dec6368ea904823ac447884ab126a05f475e81b70c622bc44c3851990121ffc5b740db84420b7470781071c4623c406d86d118d9142e4788f230a131d4c49b43cb98da05941e544ef8ebe2212272cad10cb5136e00b801f0f9903e607c827480bf017c81344d98bde17c44628fcc860f0b7418342b582960ad2269cc6d02961a6a246ceb1126906ee0f981bb03823202160c1ed05a20b02237cb1f1a922c72227c6890fcd11267828f1a86572e0c195442b874a3eaa20fc6dd034d107643786a487cf3b8c09185c084e7135413943cb827e074c0e643438d2a0d0a1dfc3ab15050dee30e8c7484e723b4139435f98e20d2c42942b5856a31b2189c50b18d50ae66208c74822304442d242b58b06096a158cc6b0d121662153c5650d390a76249881083b7076c4108c6a84a331c45708660842f31c41888583133e19720e4c311069208a20aac5e30f6504d64f5882d18fe07ac12840e398e23f042d885f280fb255c03e408d981e24545c7858e81131624406405980b231d203ac26906bd017e4ed902880b303d402c8af705621cac14e80f701d203cc2bd8c410762017c5188a2f044a01d45c8857880eb0a7439582a70562016407b80e901e60ec402f8a1b1ffe31cc2bd8a2f1462089481e8e0f05ba16fc06f800b1c46264477885e5188243d431990a121922bdc15a8c710af231b475486910b122e3c5c58eed0aaa01d42278ad1089211e40718fab00e6019c2f683f30782101c63782cb077e0b843ee8089188223b41fa80e710ee1914102890d00620be2044cee30446048c05380ab082e24ac81380891a2e404c0468c410e5e1d840a7908d18d63a5420e81c8811b0a1446087888113383c16e85bf01be002c4c88ef10bca3bb42aa85ed05c21f747e08fcd0bde12946388ef90b8a171c7d987091f92239c1f3878d128a42342ed407581d2383c16e85bf01be03cc71189911de2016457b80f70af63104319829d0e560a9c15882b5057242841d8805f0d223bb42aa8a2f146208942bc8b8b171e162450d8fff146640f400585e521ea432403a84d909a6136c5c2908d216a109402d842d16de02ac1c2898b08de101c6378ae5202602247e08c710abe0f2c0dc8fab04ea16c42f685f3094a17e430a8ef90ace05544a987a8811331ac1e888f1029e1a2414283bb121a1d6426a8acf13b6123203ac05901ee15ec6208af7053a1cac15382b1057203a407983b100be28bc5188225056a15e42c48c71143631cc519821700ea082c3cc86a301120a9423787db15ca31b46398c4115ee177c02d842d062631ac09a81b903fe10d4416893880eb016407b857b18822bdc14e872b054e0ac415c80e901e60ec402f8a2f1462089415a85790b1231b46388a1b18e628cc1e0889f07e61a9c039888318d604d41a880750f321a8c044808d054a1f6c114837b1059107635c818c87cf0a144608782877f055477c437b8baa279a02fd03d0af6) (q (ReplayFast.packedGroup 6 0x119a08fc1ed21ea186463681e503d612bc3258299042a16bc0dd40359dc60a842848753126e0244252908d02763f04171890111f220141af805f1d7a383c2fc818d10f6185401a40c598de18c45788b8318da00e45b7898b0d12102463885f1018a215447d82f3098206b41b087c104a903163188af1170631b429e803916de0e144c5800718e6302465883570d12047c333884d08da2b440c580c503da059414c8313027608c405583ba818b2e0c3188ea900163b8c15085e5000e31cc5788b6f070a14f46588c09023e213423684791f5612742f68ef9007231b40c582f308e62b44062866713160d5c70785471d621a248098fff16ea40f42048fc121920eec31081ed015643d426082d70cee3a4c18984d7060e04ec47182331dd609a413585c51e02038c45184a5037742340f681231c1e3aa46368c710e5e0eec055823104660a7c134826d10be3c8c05887d103d6223c2fc8e231d7618544cc418b800e31cc3188b8315e22dbc1c2853d1962302408f884d08da11e47d58ea900163b8c15085e518da00e44c583571c1e151c75890131ffe2dd45c7903d0ae2102463885f11f82432417188f1120223e42558f230c4e017c15682f11d2643d4165830711c63bac2858091114612942fc8ef902463f04780888f1f660e3c7e485d10b8619ba08fcb830c623aa40058ee3054217940918af118da14f401c8b6f070a262c0038c73181232c41ab8e0f0a8e3ac434490131ffe2dd45c7903d0ae2102463885f11f8243240fd84071df212747918627126e188430c82f31d260bfc04890f5060e12944718eeb1e02223c4b683ad13161a246048b8315e228cc1fb83fb0ae61d7c25583130a6e135c25f8151113e047c3a48285031606ec45084d4875b11b4568847908e63eac7d98fc90b86407c2ff844905c6240447c83ad00be40d414a830d071e098c1e0815109323aec0f881b5026a06bc2ec89970f99126649188ad0202401c80d903109460c0c39683090bbe0dcc30884050b62183a224c98b062612fc0a88749023e227a1c7c1231dc6178c202838f12463aec12581af132d0e3e456870086af11f423683f707f621340fd840718de0b44179875f0ea90b5e16784ec84ab053440d81b182ca0b5a01ac96d0e01001e3188b8315e22dbc4c58039000e101c60484f4800f2bc46048a1b11622f8c2f188cf0c622e0c5b7898b18da00e46378b750c6e189c7498f2305e643d465886190c422e3c1c2853d207a15c42048c710be23aa48648499092a095c28d81b1064e0f8c1ab801707da010c1f48035098a071c0848a8b059a05340a58255000e2c7c325893b071d0d5e2f1908d0aca1dec7588ef91dc60a8463781230892002c29a893705fe02440f68fc1202613141ab8a51126a3ff477584a51e0217e4447861512da1c044568923060e383c16886f88933388c7918b830c6231b401c8af116de262c6378ef921ea2dd45c7853d207a10246388ea900163f048648c09143615942ba88b1119e42347718be30a6a048c1508449126e0bfc04886271d26259c24c8e231d26259c77c8ee3054231bc0918449001614d449b82ff012242342b285191d6243d47e0858514a224d47fe8eeb094a3c04447896d124622b47da86ff1f9217042fd861520261c0224cc1071dd63c04447896d0c020f844ba8fc1202613141ab85f9160a2c544918615216e428445686071f6a1bfc2e58fc90b821262300cee3211a159477c90f5171e40f47e08fab1f663f242df9013098a0d5c2fc8b05162a248c30a90b72142040430385c10c0118de578863110aa251c27a873d16220d82313c165099918764c28af10c6231cc23c8c09145e1dfc2b989b9137a178c211873301560eec2558c6e8bef10dc26545f18b1215f45ba41b38bbe20e20cdc19b036627221f1c3e307da0e4a1f1c3e30d1517be2ca87528bcf16dc54c8a950409178657088188bab3bdc49145c78d122b0c4e344af98fe217c25745c598de3be40918f011291041e08388e31d52259a284c5e10a1109762c785950bca1d4c12e421f8a32087a2e1cfe511cd17067f2894e8b7f3f942fb45b39fc6253a26cc7f109b116963f88fce8b471f7426c42e19e320b822cccf1912390a861508eee8b2f0a84778400b8542002a06fc0df1ddd165606f8ef08b1f037c00545678e3a170a2b0c71d0b89157638e8eec85bb0b742ae454785ba16fa083c1070ab908863d08220805b00b463644f7836e1e6a0a4c16d029106961b881a4810312c404044db8cbe31ca240c97109ed11de5798476880b007426d407580ea31ba1f9ca290d8503b6076848081a7033406940f1909631d2046cc3d0119008e0788022876726141d940cb8196101217ac0cd07e506b606781ac857f25ec38c42938fee087434082bf05ea1aac1fb82928a131794284425d926e0972284c50904b914f65c18c3f130e2dba29acc6f1df2048c2f344d39326134a28cc1070b7d134e34b85bc893b31bc77c8123089112461508ee300163bbc2f243918bc60e42095cc6b02560f44227820489030fec24e4097812e07fa23bc98f0efd080e1e787bf0c91049e12b858918da071c66280888223044409340b396fa15c204ec09d01660fec10187d2843317d410c4445803e005c1688393014a07b42b640d381a60f0422243e59ffe184c2ca4111822216ca095c6890255) (ReplayFast.packedGroup 6 0x6244ae8c090c320874636840918e2010c00387f71e46015c77186311d520a846368cb115e21fe43f983c11212038475888e30ea624dc2048fc111460ecc7ff8509012212947758589018e178c5ab877f067e42340c480d121ea087463890c908fa1144225844715a211e481e8689070e047c20b802d073217dc11b411f8bc62e3c5c584270156132c1dd81c1037e079a021c11f216a42dc287892b1092149c033867b15ca0c9c02183e90471047e00387f71e46015c77186311d520a846368cb115e21fe43f983c11212038475888e30ea624dc2048fc111460ecc7ff8509012212947758589018e178c5ab877f067e42340c486e1202643d410e8c712192078c22f8455207a047c22f903d07f6001c3fb8f2300ae3b8c5c186311d520a846368cb115e21fe43f983c11212038475888e30ea624dc2048fc111460ecc7ff8509012212947758589018e178c5ab877f067e42340c490f5043a31c4864840d046a088c7d98fc90b8600b40a3411fa04e1ccc2fc86150d1206c47eb85b1134e047a0d8cfc118e2253480f9035052a1ea43068609212a172c25181592062173480d8541200e430449990ad1f9242847d985eb04460c540d8824a83c7001c3fb8f2300ae3b8c5c186311d520a846368cb115e21fe43f983c11212038475888e30ea624dc2048fc111460ecc7ff8509012212947758589018e178c5ab877f067e42340c48c09043a4324216825b046a088c7d98fc90b86051c1d8889515ca203c0f1423985da0d4211bc7ab064d079e48088f9190107967548c6d18e2047e10780770a5a388c26a811e836301bc4cb402d9dc600640108137036201ec11990a1051e00b20f1c6f518de0bcc03a4147a026000487a8cb118da31c42d88933200e02bc0f18311073202b42e381ff207a019c03189e3039607e40a390a083c731b463885f703fe019c193822903961164286903d03c902be4ae8c710f6a17dc0ff806703c6079c1938ae5091e02bc21d864a846b17dc125422392a2223c2cc81eb824617520c4c6311d5231b400387f71962015c48480e11d620ecc7ff895d1812404c0058ee30542179487a8f23043a10247e08c712192116c1b78463089a016c216861f1f5640f412d8e0f05e21a8c06285eb11c642847758753126e024445184a5036216c44a6901f0bfe18540f2900712663f247d98189125607c424489308313181c2e581590b9a150486090ad0f520a5481a80b104ea1af403389510ac6223c23781891e1d079680f85ff0c2a278480d89e3052a42d485b8085166e128c0589030836300640da87f51256254444784cb1f662a747e489450b86176a0c6c28f05da0a0c11b407798da01c417d807683170b441a2413588fa187a08fcee305423c8c0708eb1036a24d42848753126e024425285f9211a3bac3fa8e0f09ee03143898951207a223c30a8701115a21ec4918e9302663bda070c77b0a32151c7498e231c1e0b7c07040c5860e3a4c16780e11c460312063c0070fe61fe43188af10782098a062c72f0a89028649a86f7020d0216181894080af001c3f987f915e218c4026c3c106f500d617c84970b21001e5c1863118da10246388af10be22dbc01c898b000e21542608c6f05e606c2003c40918e2031424a8e23091e031c22384552026001c7ff8c7315e22e0c3188b75171e2dbc4c583850a7a40f401c857118da17c4754800b1f82432477182a10bca00d40fd840718de3be424e8f230c4e048c30c89371d2643d417f8091020e12947758f01111e25b4397804d0bbe31ca026c04d0152383c2b088ad1f6a1bfc7e485c1200e407c4f085ff052a0c3402b890111f2017c38040578d1231b42038c6f0c4e3a4c1798f230c6231c45c185f1062614dc26b813b031501363448c6d05e631cc6388b83084a10a4050804d027608c411984f105c60a6442f84d703d6119a026c0a118da31c45c183690f6e240447c84ad080a01ec11a89db026a07fc1f1843f00ce110c11481c706aa02140a5828c806b18c46048af10cce2e0c754800b1dc60a842f2840918e2031424a8e23091e031c22384552026001c7ff8c7316ea2e3c5b7898b0a7a40f42b88c6d1f82432439790f5098219dc6378ef9093a048c0f6811f05c623c448088f9009a142c791862700be3bac17f80911d263c042528967111e17e44b6805711e23c8c01a40578b362c1c58b90b72142063477189230ac207c402b8e0e831b22b47da86ff1f921704803901f13c2406c331411f98de07b463682f302463aa477182a1093a3be439786890c62199c00585e50a323ac47ff8c7318e22e0c2f88fc1023e07b463682f318e60b44054861f00ae10142148231014207a409d846702ca0da208fce0f0a8a238c77585c51e020bfc04884a5031a04ec08f81ed18da059409982cf0c4e13b41eb82390e2202ac002896e823f3a4c26b85610316258c791896d053e0adc1cd87110446101448680ab023e0a1448884668377248c37b856083631f0447d818d8d1231b45c183691036166c0a681b083173b8c75482a1020e14243a9893701221294775812321ea1cbc3448fc11c1e159c447896d0316209408f418b9dc63aa415081070ea624dc7e081231dd6159c447896d0a12024425281ed211a31c475d887b1f6a1bfc7e485c1200e407c4f085ff05de1c0481390290f8e02c411683730532))))) (q (q (q (ReplayFast.packedGroup 6 0x43d42e5428da1ea173a075d0f50b9901de0758076806b00d463a427b939a0a3a073cd2301cd09561a18c708427041c13d41b1856a31b2045c08b07c504be0d88c6c8037006c2b3404d851a095200dc0890ab9002e63a88411882137400580170032006c0268c410de625f4635816b04250136638832b18d60b5435d400b98ea210460483a718e611f462084dd14622bc410d8225025e213463782f310ee0164005835507e600b4635833307960bd4026820b068e0d121aacc751082310426e8a3115e2086c1128877001623521a3cc7300b60274349434598e607fc19d813486570e9c639802d00b215aa193c32b18d5063639a818c864308440e2430d89620b762bb82ac85af2e4437642c58676092a10fc21f12690afe06b893284db162c40e826c857731c4570839c839f31ac343865680cb01940e742b786de23f20f9c53b0f3e07ca156c54f0cf1084e16a86b682df01cc1b140fd8a8e3ac4109854502de03f214fc02b002906060c0831084231af44378210852f22b437f41db8e2203940ed411f8b66047c2e042559f7e31c44b68254851f0f5c2c4857880c31a8c03040fb81ae183a06cc021003e062a06bc0d701b20d4a077c0ef01f60d4a139c0170032062a12ac5531299084e4c680888423219c12541e59c4615820eacc75181221f2087cc750f261e4401a409792a2079203bc077012d033e56184e48193075441f80c9019e043a0eac1d5108231d20edc0ef04e50766039814d0e75075600588ed18ea3104578821b044a1c4447241b783b608120adc95f17222c940ad817082df157437b8928821f31d462084c081fb3c040f2400b91a2002a00ac0ed093d002e00a862b11a625fc0058c7512fa18ba073c7fb098100560738c6f00b21dd2009c01500261cd43dd40e798d6002c3798c7481432b1c4ff89c680bf1c7c622816e8017002c63a403d92ae29e2005c00b18121ddc3b88471101e0892005c2550a323aa475880a10bde3be46378c4101ce0b647e08c712026002c2cb85e5047a01cc48a8779121a0ec487a903d0c560adc30c8621211a432415a90a118122bc41d3802d1176199c426857918e63ffc6358e9517ca16245c586b90796259c301835100be320449481d503b2084478085c5007a11fc17f8091094a17e430a86070de2430485687a9052a40d480f894d114625b47d58963067a11e41b7855f1236279c4a540e785b2310463888ed18122bc41d38c73122a243468e875b0eee1dc423883b1101e213402c865b09ca11f408780e70afe06dc07e829703fa1a7c1fa8441040a1214109895707462a3c1fc426d84da162a146c96d03cd09ee397855c84db207c02f42558ef2388a127c33f0b5502fe1c080be84730164232416b82d605a4317421394122dec5c58b29042508de5c887b8821f043c4bb41bf80b23c8a0b7ca29037d010663581f902de010211aca1b17c108b66378ef9024624f20f9c79d09721e9445f41e7929a1c1c2e141e58246223a0f1c3970ba5077e43983648397118481e410598d604141274135826a31ca0e0c6c10a6106fe56182be8363160c03b409b81d607dc04d418d83f20c541a340b598de02d4452418b8b621f120c4c975023e16fa0a3c2691131047e4628fc8823308a467683cc8207229437a863e81c33ff452a8ffe81b70e042be89ae81a3059c30740c78d9a0eea062cc71002a004c35180da817f0e1435340af843a072a044c2dd11c63aa4183408581e60bec15d4057820631b2016c62b000f18c40038cb1017e2e0c3188ea90016015c77182a10bca001c3fb90f519623c8c3f987f9043a31b42048fc115e2432404280070fe61fe41e08c09000e1fdc79180570c623aa477182a115e200b424e893708123f0463781231df231b4658890901c23ac410e82f306b603144718eeb1e02223c4b686891c1e002c2f282ff01220e2c17186271d26091c10490f521921634458810d02320474142874910fe2b0c0f98fff207a12945c78b8b0b1231b463880af01120514351851b0eca29da057d0131c461cbc3c88561211a017c2fc88b6810b2ddc4c28987113e40f448480e118de3be424e8eb105e6048c1c5893706b60b8c17f8091018a1a244718eeb1e02223c4b690130982043408c887f0e923ffc4d1899b094a3eac7eb8fb3129a3f2480f89330bfe401c4f0901b052a0c3404284a320620f9481390290f8e183c11680ae817f31cc63787f70fe61fe4484821d18da0bcc1c5835b05c60c843f987f901a21b3443f810d098102be456824b1245010e36481f8805b001c02b87f7196208747548c6d121200b406282d109d60e340a3402d881231c43188c6d000e1fdc02b80c70bc60ecc5788b570ff21fcc1e0877f067e010c2c4908d03123aa4658890901c23ac47ff86e120263b8c15090f50c321884791821d1f8243244718eeb0ea624dc0168fab137226f40d88235044625b40578fab062209ec05f842b07ba04dc08f8806815f17dc0578c6d0032062c09b81e5205210ec219818d03be147c2ab859c831b1f840c682c4815f02bc0ff8067082631ba0d8caf1000e2d5c3fc87f307821dfc63680c70bc60ecc19f8043005a3eac658821d0c39051e7498604818b383c062411f89c614943f04043814e010c21e84ca8087109c6798422805b162406385e315e2001c5ab87f90fe60f043bf833f211a) (q (ReplayFast.packedGroup 6 0x151c77180df1d261d4c49b88a306ae0bc40488c6b17061a2404b87c7003e007400b8c3f207a30b461b90130e5e42848468c731ffe177c25285f9016e388c637801b03da105c0f387cd027604c433882e30f6e2da434090c90e2a03dc3cc8315066e1d440f98362816f30fc620836b06e605dc0bd86a3062a026a04bcc6d1882025c3138c6e812f31b46358689016e2b2c04b90c916ce2da4637841507761b54082409798da02dc1d98a1b159615946208f231d2631ac5c18689187e40f4604901318de07b4179811515963f047d58e0f0a8e3b8c06f80890ea624dc451835705e20244775872f214231c4846871501e6132471182e9109208444a2809712ea3ecc2fc8fc90c2a24cc303811f0ce20a540ba90c10a6242f485490950ee6406c804860f1d52059a08ac6810e6e023c3db8537064e0eec36686d50332133c0a8811512b6295c33a40e58776133c36686c6816f31b46388c6b17061a246208af1181231cc2ef80b721920e045aa8b6918de07b417981290d5a105433581850f6e1c5407a8799062a15ec09d8337069a24643a88b250f1a24ea05bce0f0a8e3b8c1ab8fab18e2310479182f101be3a4c3a9893701223ffc2528c731f82228c61f903d185a30dc39782a304da048c0f680e50036388c07980b681cb3ffc80990a11f8231c484681e7111e0cac7d980e51f920a34803426d9c1e151c77183571f560bc406f8e9301121d4c49b8091094a3f044518eeb18d6404c8508c71211a3bdc7808ea903ce0c1c19580e5200e04044918ebd03e221bc13683648547383c2a38ee306ae3eac6368c7118823c8c17880df1d261d4c49b80911ffe12947e088a3187e40f4809872f214242340fa8177010a388c00d81e70656039480381010ac23bdc091888f1f663f24146c93304e6035c495840c82033f042cc86bf0201039680990a120360ccc0724279a14242344248945123e0f32082cc6b170614dc08241eb9f82383c2a38ee301be1d4c49b88a30e5e006c2b085991f663f24080811f18e20d5c178809108524284846884904220f3443d82a282b3062c1f5827905b502e6771895103d502560ff8095067102c60fd84dc812b31c418881ff012a02e2013d0a1211a05d430589d9212a42a43608027051a42d485b8159166e03ac05884130a990dae31886ce856f125415b41a582fa15ec0d242698a5609a2131ca1b04c50d5e06f82b484cf130442c8407113e034a0cecfff211a0b5485b8b370a5602c42fd8615211a169c3098149852a1dcc0ba90950c161b041ab4063859e04e40f685df0c9a05b441e8405100e06740a482670116018c45783cf06920cec271836b0ab20f720b6c5df0c9a20f40b643039f6619c47e48295126624bc18142a3854640221cdd0a1211a409c81487c70aca2a744248fff0735020e2738083067e0fbc4e144358d1215fc4bc82c288670cfc0558a5b084d0396846829502ea18541b1836101ca21221b9c0f3092a129a0c4cfb50b4a06241ac88d70ba50d6608f82a786560d8c1ad82a70ce10d563b483590a01067e4a1819e86330b8c44e42a39c1e0a8a177d08d0bf6169c1778e0f052a0f340ba90b5216e2cd42958b37063214b41b983608613428484690bd06aa1484184827307be25a4308438da16a0e3485b442f97c6242a1edc2d307b5067e0cf85b485473b8c30780d904e60a0415141e7929a079c06c82730502223a181c5fb0ee61854181442d8dba1f22151c72f05450d9649583648857177c31640d184962514068442992ea06241f0870485c32f8c2d441eb929207ac17043738a8a0dcc309423597c608d2121c6cd048509a6134859e830b18ac0c280f709150c0e84a83028383428484690130aca0cac0e044258652148c102435fa11a404c2b285f90ce2406c30a82950ee60d7a20bc26b0951103e5c1840e804f43040134373845a183a181c34706060dca07dc78d050903e6195901b0c2a0ccc14a8345051e0564075854121820d0c84a877313b203ec07c41c18c2218543b983090c16425443481c088270c241aa425b98e60fec12d440d86563ffc1ad8363200e19c4499827301f1102662084dc871b2cdc1b042c1a1820b021add0130656406c1998362858342a4013400b801631bc16081650999009e1a2802681e32e0c63a8b6f01e21fcc20442198c56213a0eec4930c4208620c0c3db03020772160c00b01d20b0463782f306b50d863058361051e42d485b82e70a560e340754409946228bc44f866487f331d45148c3f15e20dea1abc28f06ad0fce0758158858331ac63a802d001603a466482c118dd087e10f808887d343242a043e582fa05fc4e043e392fa19521eec42f086a31fa07dc0fb0c210e36058838c87af188c4c481fe801731d4005884113490b5680982d486e70a3c1b9435786ae05621e6c5fb0b4e0d8a10fc6f70919041e08386f7043d0eb657086b508710d86305836086bf425418183430d820a3c1af439d8296071a1cdd00705a90e5e07582e6871f182c1a2841921410e363b98541212a1b021c3d09506850b56195901b0c2a0b543038295051e05d41b9c15921820d5a1b2c67106c7185414a860702ea0d8614790c106bf0b9c1abc54101d50d5630b90be86070c0c3044347860642ba1a2c7a90c110d0e3d490ae8667408481b432ba03e17f216ad01f206d0ad62c785e4851f) (ReplayFast.packedGroup 6 0x42dc2948b35166e10741b0901b200e1bfc1168ea9060d03960f6857d055a18ac01b84bb007900ce080903d18ea31b46388c6f0066383c2a38ee301be3a4c04487531dd617147ff801d18e611e477c812318d61cbc6049013021a31b400e8c75181204046388af118de0bcc0f6803318e60cf423c825b18d615f4156862b02fa04a40d280e509761e6410387110cb60ff4436884d10b2225c1e8889f04ce1b8426a89b908690436864810d00b21fdc5788b83005a1a9c01c865b1316101c426410d98ea2bc42a38ee301be02243a9835705fe02442528eeb1e023f046388f23111e013406886ff170600b4456802703c904061d88c74806731c463a863118e600746368c3f202640f419e847904b6383c2a38ee301be3a4c044875306ae3bac2e282ff01223ffc252836f1df23c0463781230e5e42847e0908d05e60dcc6208e231e46158401988ad009a1bfc19590070c2a406c199829502ea0394864838d06c503960c281a481c315942fc90a1211a16cc33880d106c63ff407090b5216e297459b890281af3b8c749801b00650346846832b0c2a42841cd90070ce2406c0a440c798d62b2c26483b30d121a0c0724033911e122200ecc750066031c00e802d18d604e46378c6d0c4e02fe3888af11596302450d83b3011a1374058842f119e0e4405b885710b2101c44f867f030e02fa063cc6f02463ffc7d58e0f0a8e3b8c1ab80df003a00b474a80890ea617b47758c6d018e1ae4068803301ae3aa418380b9012212947e088a312a2432409c8c730bbe428463882b302ca186431085d7082e05644a68ef91246258c7d98fc91266401c578908d076240f416a892b04f6236408240d78c560072068cc6d018e1ae47ff801d00663eac8508fc1211a383c2a38ee306ae037c79182f10c4e18ac77b90c9000e3a547548241060e3bac3a980b9044625444918091009a0404252900720260ec4195901b207a0ccc1cd86150291031e00e802d18d5007600e81ed18dd00f609487990cd5007663a8033181200745658a1b007a1c44578808d07660e4405b84f5085e233c42b8859080e227c33f80d5030e04e405fc6dd0e9e0c642dd40b78e221ff41128407048500f6636803d0c4e31ba01ec03318da007450d87170bc6302457888cf085e13d41d8903d07661594635803d18de3be417980b721923aa405f87150a020434047815106d102fe7e08fab1dc6383c74980891dd63c047918123111e3ecc7e48c710a8e0d5c17880df0ea624dc04888a3085231b41798c6b0d122b2c39784c9017e31b46388c6b17063a4c79180331f56009c0638e2303d502fe7fe81e704f209ac431813b017e388c2b080d6817f31ac07987eb011e0da205bcc6b17061a2456584150d5a0eec04b84bf16d61eda01ecb8315961c3c4c587f904922de40c38a57171e10b200ecc6d016e00740778c6e803b31cc05b83b115e21c440198c0918e231ac1e8837f0d1223c45c180bf0fee04ec6378417007a31ac75483d11d263ffc7d58e0f0a8e3b8c1ab80df18e612742f680891dd6171404884a51f82228c77c8f0118de048c1838af1006631c405f83b1207a1c4439790a118da423402c837302fa129c31c8e232026123c24982d3059206ec23f89631f6601347e480d1004a1374468864306a6084449983e7200e183c80d8611003a0ccc185403d8d4e00e44c58407109a053c02c8239019e2b942bf83ff0d0a13543ac812d007904163fe80e681ab31ac47887110d0a04aa068c359057e103205bcfff18e600cc7d5872f21423f046388c6d211a383c2a38ee306ae037c79182f115e20ec481e8c6f0246189c6358e931706009c3a98e23126e006c04888a3111e12940f38fb31f9203447e08fab18de048c7918c6d0066189c7498e0f1dc61cbc6388c7315e231ac5c180271c46006c4478fb31f923ffc2a380df0ea624dc45181e706ae0bc404884a505d21a2417983b1207a177c60490a1211a15f41c086ad025219ac0be8415030a0b4c3cc83150e2a0cdc25d82a5202622043a8834d135e15243c6878f016e103401284c51df206ec08088ad200e406c1998295003a183c1398945072610f405389bf01a903468648ea901b2401c1ad90b5216e067459a852901a2107417740278d9e125407989bb0dc5007684690a102ea0cac3088615004e276400c801d212a24ac16040ef80b21dd2068cfab1f8231c481390290f8e10dc54e80d081b324cc0f180d901de107443d40b7a16a42dc29384df166a2cdc17684d50eaa0b8c3a84033806631d205ac9850235025e5658c6b0d120eec36686d5048e0412019c63118da3104019862718dd00ce04b820d18da31ac05b8acb076631bc0f680c71ffa00cc8648b6716d21054082403398da31bc17981ed016e286c5658fc11f5631c46208f231c1e151c77180df1d2602243a9893711460d5c17880911dd631ac5c180970e721f1c106801f003a005c61f903d185a30dc604872f094a3be478081e701ae1584711807106d6125407980b502fe023c0de81050a6e0d7401984c4818f2b2c6358b830d12007c00e80170bbe1f3408a82e3018e091a06bd08d202617e430a90a10ce20a540ba860b1f8231c408088ad200e406c3b981c1212a183c85486c11faa035c1848530822b007c00e80170bbe105c3e6813b0f6d02de7e08fab18da31c46208f231c1e))) (q (ReplayFast.packedGroup 6 0x71c28284fa806718c46368c71003a17ac639864d0f32122c1798c6e804f0b3c0b281aa804300746398021067a177c636847904b6009c053842300da015463782f303da0c7a013cc7106de0cf42ef8583079e31bc179814b03da00cc319806f004e04dc12c84e30bea17a4281855b03020462019cc7106de0cf42ef858309361d740ff8027026201bc0c6402798e207240ff4021804e31cc2ef8021006604e416784c718dd00ce6358b830fee00cc6374021803a31cc638802700b231b42c1802118de0bcc07781dd0c32018a010c3cf0bd61c442ef8c6b07a20dfc3448b8311e21fdc09d8c6f09ae0bcc01081ff000a0cec26a87510d920c5201fc04d0605008601081e10285009e63a8c6d004e189c637402798d600b4636802718e200742f58c730c9a1e642ef803f02f6122c1798c6e807f31ac5c1879918e60c540fc86a1019e08242b784f3057a26fc09d833f0f6e1fcc413403383da0452013cc6d004e189c637402798d600b40138c730bbe31b4638801d0b0600cc0fb83fb014631bc0a381ff06920cec08c80ad084d00ce6388c6d003a17ac639864d0f321d7c24582f318dd009e635802d18da31c400e8c730bd619343cc806f03f215bc80986f500e600fc01990c9076240f47e08fab1c1e1cbc0138e231e46035c7d98fc91ffe151c77180df0ea624dc0268e9306ae0bc404884a5083242340288ae5077210047ea823d1266122c80381af1d523aec0b380f880a331cc00e8c6d0bd631c4037864d0f3231ac35081f9041201cc01f8033170626ec2de825316de1a04637403f98da00fc1798c6e807f007463685eb18e631c432687990c62009c1d885830bbe31ac028803f00a607dc15e82d305c6028c2498b83091605fc3db8327027608cc02e85070232022c637405d8bbe1dac0a081e1038d014e63686310ebe122c1798c6e807f31c46358b830d1217ac639864d0f32177c2c184a7137603841c186a3041e00840a08137062a1a84051856f0466033c32d82bd028e01fc13f87df08e60b8c05d80af067e02f42298427073e00fc21f40518c6200cc8648c6d18e20ec481e8fc11f56383c39780271c463c8c06b8fb31f923ffc2a38ee301be1d4c49b804d1d2600742f58c730c9a1e641ab82f10122129420c908d00e601bc0fc86a1014615bc37a805115ca0ee420090131faa08f419589330916185480381af20363aa475d833302ce0a5430783450c22276484a83470d82150409e82e701d5014631883b1207a31cc2ef8fff0832423425383b51faa24cc803901320360cac1998615052a0d1414782e701d615048608343212a1dcc13a814718dd00ce6368c71003a17ac639864d0f3218ac0be848b05e631ba013cc7518da0bec638807118e6177c24a80f3004e029c019801d18da17ac6388c73076203cc04d802d102500ce6358139059e089c11780530211009e6368c71003a31cc2c185eb00e20ec407f8495018a0bec2ef80b318d61a245c180d101c200840288af7004e00cc1c283830d46116c37186a100ed00ce6388c6b17062bdc013805d03ee028c03d829900650176062875f006501462ef801d0a2e00742ef81df18da31c4038849505f602cc63580f3018a17ac2c1833f0f9e13840ff814100a20e141c186a30fbe0c5435080a3019e08cc03d807f05320742028c01d0bbe077c2708c6d18e201c424a85830f9e0bec0598c6b17061a241e780f3018a17ac1ca83730182188430c846b0ad2017402887e3062a07e435088f3014608cc56882830105026e1fd809a81c331cc63881ff0692265c08c838507061a8c1cc80ad062a028c11040d1876203cc318881301da31ba059c5eb0bbe31c42c1816d107a0f5c04ac6a3132d00ce638849500e2160c4cb812f03fd00766368033027202cc63a801d18de02fc313401d98da00cc09c82cf003a157c0b2804b18e20dbc639833d0bbe138c637862703da03bc0998925080a22bc30c8621012a14744b240b398da00cc63a8c410c4e31ba019c03318ea31b46388c6b15e2302450d88cf18de0074072810104c610bc26e80d10e2223c43fb808d01661b742dd867d080e132c5228a4f0f910346086903d202604046368c71003a31ac637803301ca43242b28c751c1e151c77180df1d2602243a983571dd6171417f80911df23c0409183e121423f048468f23111e25b44ba85f901a200cc63a8a1b181231b46388c6b15e204041318a51098a255c52e8a55003a0f8470785471dc6037c74980890ea60d5c77585c505fe02447e08ef91e0231bc0918f23111e25b44ba810d207a404c07290c905e607b43978689170600b41dd8027011e388c38a8561052e0382068cffd129a034433886ff005a0d8c75490b5216e0c1c2948b35083a08b2086c3b118e904066368c71003a31ac637803301ca432463a85651c1e151c77180df1d2602243a983571dd6171417f80911df23c0409183e121423f048468631187e310481e8f23111e25b44ba90130bf21854080908d18da31c400e8c75187e40f4019856507c2383c2a38ee301be3a4c044875306ae3bac2e282ff01223f0477c8f0118de048c6358c411e46223c4b68975202617e430a863101ca43241b7872f21420dcc7118561115a1bfc0c485b3216a42dc3388529166a2cdc14a841d02ea0d844aa8ea904f904067fe804d0ce20a541b18175216a) (q (ReplayFast.packedGroup 6 0x122027c75f00a101260068ee30246018450d8c090091006e635802d1d26383c7718c71002e12543978e230036151c06f87530006013c1ef83d90502252400e8061076240f463685831812124c5728055055a43240068a1b18de3be401f864d1ffa0122027cc71003a000c63685eb00aa0ec42c1811900de013c7fe903d1812005c24a8e2315ca0ab4864800d1436383c2a38ee301be3a4c04487531dd631bc77c85c502460184024404f86de018a024cc7100060f8470785471dc6037c749875306ae0bfc0488fc112da25d400686b10e5e31ac00e8419009a0d7c80386ff10163aa41f3403f87be0f6463782f303da052c1c988a504c217a401f856d058e01243af401798da31c400e858300060ab400c8016805f07b46374019800e31aa00bcc6d003a00340018c7100aa00bc4b0834906de005c00c8469000600741d483af00b9006650d8ad918de052c0f682f30205005e00b8019042d00be636801d000631ac6388583055a001c638800318da00742c1836f07aa01540338c7100060dbc006805511ea31b400e858307aa0f640178c0918d6286c3898ad9099218ec637814b03da07741c988a5011e098437a86830bd2065401f8205116a083c027821680cf0e8423440619d26383c397801b12c6158477c405598da31c400e858300060ab4864800d143617ac1b78e0f0a8e3b8c06f8e930ea60f8420c8fc1037e03cc658879900aa142449b8e2306960cb432685f30e5e006c06b8c09005e072c7fe896d03ce12941af900700c21bfa031c64d002207e2030c72f000600746388c6d0bd60dbc749800d0b063b8c70787150f32031c1a5833505c60f541ec83a5050213a445683cf09f213fc2b08ef703da0bcc1c988b5009e099202ec4fd09d101563cc8457065900fe16483da8067013c452400398ea31b46388055003a160c0018165006600fc02e82a90371017663680030c4e31ba029c6890ca100fe3ba8c6e8067000c02c8032800731b4638805500ce00742c18c6b00ba05fc0be8cc900c6001c636805d02fa4324664817f003a31c42c1800d159617ac02a806718d61a2402982730032005c7d58e0f0a8e3b8c1ab80df1d2602243a985ed01c63f0477581f100060ba405c88a312ea388c397908d1e46018406b803f18dd018e5c1868911e231bc0f4839c80bb00746368c710b06003456585eb00aa019c635868900a62e0c05a805d17061a242c180b711e231bc0f4870a80bb0174315800680bb122c1798c6e80a731c407a80f70f321a8c319834b045200bc1f88457049e256a001c05518da31c4635800d00ce000c00e858305f6031424a80f300a605f40bd875f0d42082402e8007011d01766358689170602d456583bb012e1b1c36a838506ba081419186eb033d015663a8c6d00aa05946358b830d1205fc0068acb00ba068c14d82af061e31bc0558005116901766368c71001a3eac70785471dc60d5c06f805502ca3a4c04487530bda3bac0be90c918d633240bf801d1f82423479189370122228c02e806118de3be40918f01111e10a4003803f83da0ec481e856518d61a245c180b515963eac20c8fc1057a023c80987b70a6e025c1dd898b0d9a1b5425f825306a60b2c04c803e80c33f047d58e0f0a8e3b8c06f8e9301121d4c791893711460d5c2f6809118da31c41d8903d001a286c7758c6b0d122e0c05a801d159610643188c6f1df2048c0f68f01111e1cdc0478fb308521edc29b809707763f244c586d5097e0d4c499811f06be401c7fe8c0914ba19d202ecc6d00aa05940be90c918da31c47e08fab1c1e1cbc0798e2301ae3ecc7e485471dc6037c7498753126e00742f587990c9a3ff40268cb1076240f463583570bda02444518429001a10641af90071d52036202acc6d00aa3104006801d00ba04e405f405d943631045658c710b0631ac1bf8689170609c447887f7016a135c06a81a30e2215fc187898b18de1c2c25f88e50f261e44543848710561d643b083be80ab31b402a862718dd015663580550c56001a02acc6d00aa31b40068a1b0e2a302463781ed05e61d5417180c680ab122c1798c6e80a731c418e8c6e806731b43138c6e804314442ab8672801b00746368c710b060084033800d07be00cc639833d08f2096c3af80518bd61e64030403398e20d2c1b68228801b31d46368c71004231cc00e800d00a2003400e8c6d00660082028cc6b0c9a177c2f5805900a500ce6398c710c9a160c2f5803302da0abc14d875f06fe028c0c140338d1223c45c187f703d2016403385df00c207dc41e80a306fe04ec118829106a1003600e8c7318e2193401085df18da17ac3cc805518da007463980210bd631c4326879900062e0c019800d02fe05b40be817b19921d7c18a86a1041215bc37a805d1316094c2bc806315ca00b40288b150745018e01689ba80bb0034636803317060f9202acc6b00a705b441e806080a31a24067808f07760574096400d805a31b4638801d18e600842f5864d0f320184006872118dd00ce6368c7117061a2400e8c7300420ec42f5864d0f32019c00185df0b0618c4019817f02da05ec664875f062a1a8404780a30ade033c32d873707760c4c0ae81e90dea11cc09d812d046601444dd8ae509260e8c4b0811907e20fb44ad87e1018610ca028cb830d1231c403385830fbe271c19f83f10232) (ReplayFast.packedGroup 6 0x7406a403b8e2a1c44335403392fa2222017c2050da60eea002c3cb00b2196c23d8473000a00c44ab81ff1902102c04e8215078a1a8c0a6829d0471008e1558332803f404c195401d80b2033a001c00318e9006e5c182d6802f12ec297400d85e60612001c009000631b40068017003600740b18a1b0a86101c26e401d98da005c3138c6e803725f42af813918e6177c19e84790856065c2718af702d62e4400d86f30c362b844af8c090c92080c0ad801d1466016a00dc62718dd005e635802d002d00663268042802f000c00b86f318d5005e636800318d600240068b8312fa22241bb801702fa0202006cc6d001a31043138c6e801b000c0048c6d001a31046358b83185a30dc269897d15ee1a243188ae1003212c400b4019803217ac25a879900462b2c50d85430036145400f8c6f05e607b404786c707760da419386d5097e0ca421289cf0226295c043402398821e643188c73067a11e412d875f09160bcc637401995c225f43248b910032257c604820b02b600861e0801c803f286c6168c370e1a1b3437784c307762efc47c897280371fcc10e82470a021b3437784c318de0eec0fd87bc801b000c6358c6d001231043188d4d001a0b742f584d300332e0c16b87f3075a0004637879903da1a02006cae118d62e0c269897d0c922e444af8c0902b6005c16b87f307820072004cc75001a002400c8c41027202fa00cc003001a00246358b83007500266378c6d001231cc00c85df00362e14446833b124d006e001800d003631044be8888803700346368019003631ba00cc00d00061bcc635400d98da00343138c6e801b007c5658019000631b463586890042008c3158cb112fa0034207805309a62e0c201893f13fe025c48088f918de07b4255838b0dc62dc457f8079172a1cf43668c81059a0b82011cc6d0006006400f8c6b12fa00345c18c6f0d5a2222010cc6b0d122b2c50d897d081e150c0298b830806293452c809713fe024c47c83ab0ae60b9403c811d12e1007e636801f0c4e31ba00fcc6b003e18ac003401f80060064635801f18e60024636817d18de0bcc0b781ed007a193446a401f92fa2e0c444401998da00643138c6e803331ac34480191596000c50d801f0032286c0018ae118d61a245658631001231b42f5897d001a30b42078b830a86025c2018a4d14b6028447c837507560af438a87990f9219344af88d50eae2a0a00fc97d001a30dc61683e31706150c04b80530806028447c82cd07560ef45f182f70e7e0dd405586cd0ada091c0b9815f0b6d006663680190c4e31ba00ccc6d0c6200242f5800318d6134c6a68b83003231bc0f682d70fe61a043cc8001075900660018c6d001225f45708c730c6217ac258817d16aa31bc179816f03da0614245803d062a1ebc19b88350b5500260048c74801b25f417182cf012e31ac49f840e8013000c00c897d172231b4578800d15960cbc01087110012058c620892d01aa101c0d482890c5205ac5bf8139003d00860018019001a0cbc4be8b9118da31bc31382f303da31ac04b800717060b8c161821d0835007e36681a70dba045c11a400d80322bc4001897d1722003400f871102c631044968b6d046e2b844af8c09060a056c1d683c10dc2034c12f8125136e22f4342401f9ffe31cc00c8af1000625f45c890c91f56383c2a38ee306ae037c636872f001a388c3a985ed2142423479189370b4612948098ae118120ec41e3830502b640f46378ef90246189c17981ed18d63a4c06b8689000e2e0c26985611f66106c05088ad0b4a1fcc2a584390b5a0eb41e083590dea1ba43ec84cb0dc242d403a84a1038609bc553401d8cf6097c194869513f5006663a801918da000c63786f318d6006e31580ee803331d46368003002e189c637401797220f1c3158c6b0d12134c5c18c6f03da00f420a800102a60eb2006c00318da31d4637800d172225f4578801708ea00243888163188224b463581a9046e0a245bf813902d60064565832f0e7a1bf421786cd083d00666358c6f18ea25f4620816b003231ca006cc6d01fe31bc1808c750006017c5c88c410de60f1c635814d0272154405f8c73001a0a7c29c806b00ad00662ef813906022bc460481710c920f040a680b1082e006429f81d700c9006609c81d304d1005e3138c6b102a2e0c1b5817f0835005620381ee801b05a40158015004604a407681790712161c18081390bbe2bc45c884a705160c1412681d903a6064c263853e800731d4636801d001a31c42c18003091e124c637862702960bcc2eb80ef0c322042001cc71003a000c00681390abe31b4167816500960dd41b78c6f029605841798217003e00cc45a400d803a003400b84b10031005e001801d18e231b400684b50bd61e6400b858318de00fc17981dc802f003400e8507003a31b4638858300060dbc00684b5096243242f587991c1e151c77180df1d2602243a98eeb10620f2408c8e2300de18cc1d8903d00223ff46378ef90b8a0122006cc6d003a00340018a1b18e2160c00b8ae5091e124c00d896106920edc0178c6f02960bcc0818021009e186442f89e50c7d013e6368c71003a006c1a5800d14360d2400b849515ca2584001802f18de0bcc0a58103009e160c7718e0f1d260224775854701be1d4c2e28ef91c46015415690c906de0ec481e80111ffa)))) (q (q (ReplayFast.packedGroup 6 0x60068005003600041bb8c6d001e31ba006c005000200341868c6c801b31b41fc801b00020014315837718e6004423c801718e2257c57080130bbe2e4463a8af108e2032c02e8c6f04161ab4006849f062a08ac0c8401b98ea0e9c6398c751082001400080350039005e00d8001000a153c1fc8c6d01b618ac25e84bb0f32005c18b800d18dd006e00d8c7510820014000801d00b200ba00dcc75074e31ca00cc04d118a2532004c8ff0011002e0058c6c802f001400b857d00020dc46398c7514362fac604817d0cea0e9c3158c6f03f619ac07b80f5110d005e63a8c73074e014c01b8c6a801f0014094817d0c5600343908005002e0002002c00318ea00141d38c7300022bc460488411882213423c82cb068202ac476810517d202343888285021e2e2c2bc40098ce20122002c3f918de31b41798055000211e463a8af118120b6400280f3001223ec5c18689005a13442e480f118e230dc5c8895f003605fc3f987f905260f041bc804500d61774330805b02220d3c1e187c30041002600280f318ea2bc402a800118de31b46358045001e18c41bd83fd056e31c44be803313660942002cc7515e201540008c6d18de11c402f802d00c20dbc0088063035a227c00c80090c9a1d7c002400980c631d402f88fb08e2013c850903d18de31b40168001211a018480983e11e46383c2a38e230e5e00942f789371df23aa407e803d1f8225b412e84d90c6a3ffc026803b0c2a302457881ad113e03c461b8e9305b2002448f89210a663aec75e870310de0bf441589570062102c3e582f9164a179c5a9886b06d1006600086d30f1a1b5c02b89b9145e1dfa004c02320360a5402581750ee6182c3e3804310920142002c471035a227c0168b8311f62bc417985830c9a006436486330e1606c40048005090601cc38a813b003e00fc15881cf03fa0f04410877c807b11c40d6889f0d1200045c8895f15c2134c01e8439078211dc4d589b9082227ea031cc6f0c4e31b2030caf1000231c40658b9112be25f400d831b0fe6091c4d583c108ed017e6378c6d0c4e31aa02ecc71078210c402d400f81e6003c12240498c2a0a54024405b82b6044202bc8fb08e2140440081fc80ab015431a8c72806f2bc40ea884518e2211c2188a1b1812257c5c886d901961b9c2ba80d30bc2131401b875714861f2202acc6d18d6189c63740538c4e31ba024c175068a010c02483f280970e1c1c7804305ce012c075405180920e5a025c0490096106485086ae8097430c1f44049a1820fa2021d0c9051d00ee4ba832a802b005463a40378ece0d52013c02718d5004e6048c74801f003c009403580b200ba002cc6d000a13ba008c0f5002100be5198a290e51006663682f3003100960838c6c803b102463a4001800207b463740098c9a001666a86c90401000663a8af118ea000c23880010e2231b400282d9108231041658be50192137410d808d004a0bd41e0879710ee0fd45c5890d006a16bc018804a800b00040028c75000621044d2400598da0024000800518e203244af8b91057500160008009000a31d450d8c0918821f92002c005070212540178c72800b000400480050e361b6463a8beb0e222104620823b059500166398009000231bc01b8005003a31ba002cc7518da21046208af105962fa4604884d06f6086c38882f3139a0324238857d011a0bd411284c100b221dc10583f50c56033c486804b00fa00c42058121000900de6368381043231bc00ecc6b18ea00240008471108231040d6801d098100be31580f3094d009617a80e6803b081c63682f3006e31cc2be862b003e227c039801d0b020c52010c45d02ae1682000c0010005007e4c585bc80030fe40008af118e90006000862b18ea007c636862718dd007e0038c6a8003007c0008c75035a31ac63884d3078211c401e895912fa16e45708b830d1223ec6048b9104aa19844d3802f02ae1174593401f98da189c637400198de31b463a805318d606b447d86891706302402a84710002227c02790c9004a00ec1bd8b690e46010c26a828506ce21d42c9400198de014c63a8c0900aa42847548e0f1d2631ac5c188fb035a3c8c7d5854718da087c2ca82b505e2423481e872f08e218d444f8c731ffe013c010817d02fe05ec0bb804905ae0c54000837d1f8214040fe82eb007e191c711901306a612e410985f30aaa129449b801e8043014c6358c6f18da221438a80851c4606b463a8c0900aa3a4c8468020809f31ac5c1868902ae1b1c22e80cd0965008647d803f06a618d47ff8f231f56383c2a38c6d1d52087c2ca82b505e2084c2aa89370b46129463a8471113e1cbc850903d202600847e088a3003e253425c886f00a2013c470402198122b84324895f1722134c010401f9146253400f82a706c624cc3388fc90f8e0c847d9405598d62e0c34488fb035a31b41798c7502961b242388635113e31cc3268049110a06c40e687210e2a01cc25b8483007e16f409d83c10562073c02181b6809331ac31a8c7311f605fc29b804880a731b43138c6e80a340f400f861500460d6c14a90b5216e05d459b83612026406a024c17f02f605dc0248799062a033a027cf23038a189c749404b83b627ba024cc6b170623ec229802e8087066c0c784c4807f1b4c07d402f8d1223ec227802e807b31ac0d68906803b) (q (ReplayFast.packedGroup 4 0x31cc00084eb03da31ba010c9630042248a011c0410002008a022c2d10d7500960128002801b000400640439d52006c248400b9d52006c77182a08003002c0004035806a31d2020ca1b18e9007e00f8c74806700cc63a402d805a31d2003c00718e900fe3148c74807b14f463a403b876231d201cca2518e900de42c8c74806b31bc6208af10006302450d80b1072209da018c003001607dc336402f86620f4a015cc6b008e0682014c40718e9009e13580a5004d00460088c6a804331b4001802118ea3104318873103da31ba011c02302aa15ca013c56d045e178c0fd82e48043008463640258152002c63582cf0056177c006883d0081008e0f68c6e8043008c63886b918d600840028c7518de0b44074801315e22e0c28940238036008400282d118ea009463780270d7231ac2228af101d2004c35c8c6b1706008c2f1871680471ae463582110dd231d40028b6f0be20e14604802900461ac2013ca1b1466009a014c24b036a3aec63980a908fa0cec39984db0f6a1202011cc751436233c2b98be30045009e63980a90bbe108409a80690589008e75e80231d7500960f68c6e80472b5457180288043000c3f78c6e803f310401c401b8016000200bc73118d9004e0f6838a8023011c0eb8026801f31cc19b8134801b07d446640038006) (ReplayFast.packedGroup 3 0x24aa009cc71014a027c04a81fe8023262c15c80010029003e0028b85170600aa006c01b001a31ac09c8041001e0ae400180110bd60b7c3ea8717003a0c9401a83b30bc600a40118045006200bc359400f98d6189c637400d98e60094000c00d18e2011c0008c6b170600ca006c005000231ac00682d101d21f5401e801318dd00360008c6b000a0034639847d009200b432d400d800231ac0068007800a001c4848016801b31cc00280a9001e0b44006400f98e60a1c0008c6b17061fdc00f800f07f607e410380290039003e0028c7307ee003a024c0e90009011e63682b9008e07b46374047800a18c43984001800a))) (q (ReplayFast.packedGroup 2 0x3c85082df02721d4c7d585ed0faa00fc5b68c6f1df23f0409181b30cb23ff44a48091114600ec81e8015000a31b400d813903663ff42c48c7105be000406e830104ae12540938145027e004c11f8109021624ac0c58565129a404c00440159c46259c01080190036000400290130aca1f5c1928009004e) (q (ReplayFast.packedGroup 1 0x189c0008c6f0fde000a000c001076600140008039006e0072002cc6d00363b8c021800b1d52001411282b9002227045c1908d001a31ac74a82410c4a) (ReplayFast.packedGroup 0 0xc6d000631bc3f78001000a31ac003400598de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080200000404000a000000000040020084000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080200000404000a000000000040020084000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080200000404000a000000000040020084000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 91, 101, 114, 157, 159, 174, 182, 205, 215, 228, 231, 235] 0x8900080200000404000a000000000040020084000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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

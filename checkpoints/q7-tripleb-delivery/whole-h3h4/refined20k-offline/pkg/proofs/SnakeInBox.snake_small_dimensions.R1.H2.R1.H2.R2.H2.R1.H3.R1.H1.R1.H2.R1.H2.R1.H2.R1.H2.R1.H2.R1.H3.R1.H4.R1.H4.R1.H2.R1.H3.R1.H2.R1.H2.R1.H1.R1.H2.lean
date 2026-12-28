import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722d454839)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae324638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ea1d432835) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1b21642a849) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23346284d)) (.fork (leaf 0xda1a432845) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d236464889)) (.fork (leaf 0xce19431843) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a631c61883)) (.fork (leaf 0xc21742d855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b23544a855)) (.fork (leaf 0x108a0f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be344678c7)) (.fork (leaf 0xde1a433847) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1ea2d452895) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xee17c2b817) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19e27c4780f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10aa13) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2844e895) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b869) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17e2dc5789f)) (.fork (leaf 0xf617c2d81b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e62dc59893) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21642b819) (leaf 0xc658523e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0xe21b43584d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a452889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b633c658c3)) (.fork (leaf 0xd219431845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2844f81f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043c871) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc5388f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de37c678cb)) (.fork (leaf 0xee19c31827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844e821) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec598ab)) (.fork (leaf 0xae14c23817) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744d895) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61742d81b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ca1d436865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746689d)) (.fork (leaf 0x19224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762dc598a3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xf21642b855) (leaf 0xc4581300))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0xf61bc3582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12222408809)) (.fork (leaf 0x15229c52889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e3346588b)) (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4b81f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6585b)) (.fork (leaf 0x2022043f879) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc48831) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x19a324628c3)) (.fork (leaf 0xfa1742d855) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c434851) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11a804)) (.fork (leaf 0x17e2dc59837) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239462865)) (.fork (leaf 0x11218f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1021842c821) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e434859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc568a9) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19631461883)) (.fork (leaf 0x1b616c2981b) (leaf 0x122814))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35469855)) (.fork (leaf 0xde1ac2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2f4588ad) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e821) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13623c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1ea2e45a895) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21642b819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c71867)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba3346584d)) (.fork (leaf 0x1ca1d432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334648c5)) (.fork (leaf 0xc217c2d84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c69857)) (.fork (leaf 0xfa1d432835) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e32c4784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c470881)) (.fork (leaf 0x15629451883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2744680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb7d68236)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722d44c839)) (.fork (leaf 0xbe15c29817) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca15424845) (leaf 0x4f01e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21dc33857) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e29c4782f) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xf617c2e85b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635469893)) (.fork (leaf 0xda1942682d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xea1541a815)) (.fork (leaf 0x1762b45582b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1a432845) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21642b855) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea39452865)) (.fork (leaf 0x1a224446889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467851)) (.fork (leaf 0xf61b43582b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x19e334658c3)) (.fork (leaf 0xd619431843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4d897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c634c61883)) (.fork (leaf 0xc21742d81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c436851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844e899) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ea2d44a835) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ae15c23817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3a472865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a432829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0x1021842e821) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422744681d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c440871)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045f8b1)) (.fork (leaf 0xf616c2981b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623445883) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1e62ec59893) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466851)) (.fork (leaf 0xfa1b435865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a23346584d)) (.fork (leaf 0x1ca1a432863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x20220438841) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2c45788f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de33c6588f)) (.fork (leaf 0xce18c23827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023e478881)) (.fork (leaf 0x10e1a1) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x138840))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb6d66234)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5989b)) (.fork (leaf 0xbe15c23817) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c6a899)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b61742d81b) (leaf 0x121892))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1b432845) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b21642b855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x12e25449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x134838))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021c428831) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc5582f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce1a433847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2b44688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb4d62234)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14224447889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21e434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235464859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc56891) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c631461883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x111197) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc3582f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x112a23)) (.fork (leaf 0x1c22844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1ea2f45a895) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21642a819) (leaf 0x120810))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc568ab) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ca19431845) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354668c5)) (.fork (leaf 0xc217c2b84f) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xea1942a835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xea1942a845)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5)) (.fork (leaf 0x1c62ac51883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xb8d6a236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ae1642b817) (leaf 0xba56d236))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13424845) (leaf 0x87)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ea1d42a835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf21642a819) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374688cd)) (.fork (leaf 0xd219422825) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea39462865)) (.fork (leaf 0x14224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c234467891)) (.fork (leaf 0xf61bc3686b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xce19431823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021f43d875) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a632c61883)) (.fork (leaf 0xc21742d84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde19c17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1a433827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb255d2b8)) (.fork (leaf 0x1ea2d452835) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21a432849) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x79072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce33c63847)) (.fork (leaf 0x1021842f821) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2844e88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427849) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746689d)) (.fork (leaf 0x13623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642b849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a452889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b633c6588b)) (.fork (leaf 0xd219431825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2022043c841) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a31461845)) (.fork (leaf 0xba1542681d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c69857)) (.fork (leaf 0xf21d432835) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc5382f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f470881)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb6565234)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec598ab)) (.fork (leaf 0xee17c2b847) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xd219c32849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x121812))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2644b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23344684d)) (.fork (leaf 0xda19422825) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1762dc59893) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 43 [47, 35, 59] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xb215c2a819) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61ac3182b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1622a453889) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19e3346584b)) (.fork (leaf 0xd619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2844f88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f841) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e22c457831) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xba16c2a81d) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4e89b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c434831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xd219c23827) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2744688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4561234)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239452865)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c66891)) (.fork (leaf 0xf21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a232462889)) (.fork (leaf 0x10218428821) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e42c839) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a631461883)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x122894))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xda19416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15623c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17a2d452835) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21642a849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ae354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3346584d)) (.fork (leaf 0xca18c22825) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334648c5)) (.fork (leaf 0xc217c2d81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da3345686d)) (.fork (leaf 0x17627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1d42a835) (leaf 0x106605408))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda19426845)) (.fork (leaf 0x15e2ac5388f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20238460881)) (.fork (leaf 0x15629c51883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb8569236)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xee15c29847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5602c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5789f)) (.fork (leaf 0xba16c2581b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1b432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1c23746a89d)) (.fork (leaf 0x15224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62d459893) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xb215c2a849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0xf61bc35863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b633c668cb)) (.fork (leaf 0xd619431823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2844f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457891) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2a84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2744d893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea35462895)) (.fork (leaf 0x1021c436831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1be3446784f)) (.fork (leaf 0xee1a433847) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023f4768dd)) (.fork (leaf 0x1422744c821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb355f2bc)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1d2394628a5)) (.fork (leaf 0x10d18f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21c434865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b232463889)) (.fork (leaf 0x1021842c851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43a859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b61ec2d853) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2c45688d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xf21642b819) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1d239c638a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xda1341680d)) (.fork (leaf 0x1d22c454889) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da374668cb)) (.fork (leaf 0xea19431845) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x20220430841) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca31461845)) (.fork (leaf 0xc217c2d857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1de2fc588af) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce19c31847) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023e470881)) (.fork (leaf 0x14e29451883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11b806)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ae17c2b847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3a472865)) (.fork (leaf 0x15e27c4780f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x6704e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778e9)) (.fork (leaf 0x17a2844e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xf617c2d853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3346284d)) (.fork (leaf 0x1ca1d432845) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ba3546685d)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21642b849) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625449883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0xe21b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x19222424809)) (.fork (leaf 0x1622a452889) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b63346588b)) (.fork (leaf 0xda1a432863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2022043e841) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b454831) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1aa334628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x131832))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844e821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5563234)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3b472865)) (.fork (leaf 0x16224447889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d234464889)) (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e638c698b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19631c61883)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3646a855)) (.fork (leaf 0xde19c2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ce1a433863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844f891) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19626c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xb155b2b4)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf21642a849) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b45588b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762d4598a3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e324638c3)) (.fork (leaf 0xc217c2b81f) (leaf 0x124898))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23bc738af)) (.fork (leaf 0x17627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be35c63857)) (.fork (leaf 0x1ea1d432855) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x1c62cc51883) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xb956b236)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x139616e87c50e121c02271cabf154513860bb829089bf05ac266c42b084e0ada262c1f5161112f655c8a7915d112e60048a83159e2bb2258cb1315662b2424d44af8ff6125a251c90b1796243a24ecabf15820f9a24dcaa9162512665028a070565125e48d8915059512565698b1289270d041584491826204cc15b448d96e61f9a241c90d161d11f61de83bb056111de1c4838f056d11c67ec8fe886b70d6c707446586b63832231c35b1c1511661ad8e0888a30d6c70342f585ea347a222c2f51a3910d617a8d1a88230bd468c440d85ea345a192c3251a21102e1928d0c880b0c9468543fd864a34221fcc3251a0d0c9e1938cec87ef0c9c67543f5864e33a21f9c32719cd0f8e1938ce487bf002c66e43db865e321a1ecc32f19090f5e1978c8287ab0cbc64043d383263182194c32918a10f461948c4e86570cac621433186563102189cc3306620c4c61243c9866230821e3cb030c290ee65698891147d0df605d83758916048a1b9c3c305610dbe5878551063e0dea1b6ce271c520c864498321161d0d6e70180011c090cf60f88b08866f048c0148128866b2c341b0803506d10cb662c80a718b50c9e67082dd19c50c966818d05030b0614584431b99de2d7467842f59a260b8468a42f18cf22c2a177cccd19962d546504195822e32da005c00b198e32dc176800b06460cbc663819518ee321c64c800b065e064c6638195199232b46578ca1192a321419a8c7285db322c5a98c8c832b32dc6348b4b18d5002e19b8195065e32241918c7b065a319c1948c5705e20bbc17a831b064a0bb40058fe71fca2f9a005c00b17e90bb61768c02864b0c94606431b8636306a17ac2f518550bbe1778c3a85e30c9c6244195865e0c8c0c983290656327464f8c8b191a321c63b8c7918d2318c6288c43067a0c4c1788c23184a307c609819518210cf66198c2d02310cde1978323032632c46598ca1066632646438c79066b318462c8b4318b50cce6508c8b16a23232198c331181e0b34608433185e2304a197cc7d05be31fa191c193065a31920c9c32f06620c8c18982f1186a30dc6178c23184a307c609819318210cc61958c44865f0ca4629432d865a0cac1938c46865b0ca462a432b987a000c61f432998960b64626432785de0c8c61c42ef85ea0bbc61442f586360bd460c431b864a0c6c6054325864a0c9c7f28fe317c90c9e0058bf2864b0bb4600432385de0c4c61342ef85ea0bbc60b42f586360bd4604431b86360c8c7f18fe117c50c8e0058bf086370bb45ff431385de0bc460a42ef85ea0bbc60342f585ea0c4c7f08fdf17c10c4e0058bee85eb0bb45fe42f185de301417882f51fba3f6c5ee42f580162faa178c2ed17f10bbe17782f11fbe3f745ef42f180162fb2177cbfb05db2c045fb400b95fa2fa2004c0091736002a175c0091732002a174c009172e002a173c009172a002a171c009171e002a003c00916ee002a002c005165e001a170c005165a001a16fc0051656001a001c0051652001a000c001164e000a16ec001164a000a16cc0011646000a166c0011642000a165cb0315fe2c6a15bcb0115fa2c62159caff16062c5a158cafd16022c52141c00b15f60022140c00b15f2002213ec00b15ee002213dc00b15de002213ccaeb001509ae548800a84d32a3c005426790ca000a130c8630005097e430800284bb217c001425990ba000a113c85b0005089642b800a8447215400542218e6e001a10fc733000d0876397800684371cac00342198e52001a0f7c6fd000507b637d800283d71be400141e18dee000a0e6c663000d072633080068377189c00341b78c46001a0dac61d000d06762f080028337177400141998bb6000a0cbc5d5000506562e98002832717440014191800e173c002418f800e1734002418d800e172c002418b800e171c00241898006170c000418780061704000417b800616fc0004175800616f40004161800616ec000415d800616e40004159801216d40054157801216cc0054155801216c40054153801216b40054151801216a4005414d8b4600220a0c59b001104862cc8008823f165c004411b8ada0022088c5690011042e2b380088207159400441018936002207fc499001103e624b800881ef125400440f3866a0012078c333000903be198800481d70cb400240e986560012073c32900090396193800481a30c9400240cf86460012066c2f10001032e177800081930bb400040c785d60002062c2e90001030e173800081830b8c00440bf85c20022056c19d000902ae0cd8004813706640024091832e0012047c195000902360c98004811706440024089831e0012042c18d0009020e0c5800481030564000407f82aa000203ec0d1000901ee067800480f3033400240778196001203ac0c9000901ce063800480e30314002406f81860012036c0c1000901ae05f800480bb0244000405381160002028c089000100ee04280048073020c00240378102001201ac07f000900c603e8004805f01ec002402d80f20012015c077000900a603a8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x1b6c19683d106621bec1e48c1d166a307a176cca1194a0bb419540db9916036c64645e19da217847694737961620ac3034735883a13342148425041e084c58e41d183a22c1a1aac34d06aa0ac2399cb1315aa1f34346473181c60384158472f904e191c34e472d961206bc0be833c8b2f17d42cb472b961205dc0ff81fa8e530b5403081228e4f0ecc26683f08e4b129c158437f961e0dec1bf831100720ada390cb11171214b237dc6fb18610f5e1eb8cbe8ad715ac7d7471f8ad63eb238dc3d719810cb61968c5c8db71b6c636462d85320a5c58682b7060618b41b4471981760b54143471591aa2c32383c25316be095a1c8ce7d072239fa0fac2d9077a07d2382cdad0fea36ba37fced1131e3b4a37ec337056d1a26586836101d20d8a2f1c005056d156e6f482db1bcd0f7e6dd8dbd1b5a36bc6d08b751b310f6673e891d1cfd0d961b28b0c87a7209440943a18ab62a245874381899a0cce1d9846707dd07e60fc8b08865f0b6c584855f00ce0cf2193cab915662c7a192cac1060e134a191c3070afa134a16dc2db16110c6e1c08b0e85eb0b342f14195928a2504159412d824e2d2409641938852109458e41139cfa0e8473f400b86361bf417a83250652340419383d907a6002c0c98323065e33746658cdf19160ccc0898c8d199a1a2462d411398c231e40ca8c8b199631a40894195990e31cc6428c9b195a065466143d387a632541ef82ef19510f661ef82ef07b232b4662800b19bd1bf60d68d2c8637350c6a086fd1a5e0c6c69846fd865233f4205844507ef06b4695432987ee1bf41eb8cc506520f6465746fd99b60f5c65f8cb719b233345ab8cca87af0ca46558ca906660cae1898c9086530c4c1e98c9686270f5c37e86ff06520cac37d83128dff0cb462f46fd8db631ba37dcc2d00d230ba37ccdf5000e37da37bce35000a38da378ce430de2390c1a38e448de32c343788e4306a63912378cb0f11563912377cf0d091e3c2a376cf810a763e0a370cfc905d63f2a1edcfd100123f4a1ecc3d319360f6c36d832318ed0f4e1ec86e1065a0f4a370c6db18e506b669081ad1a422c2c3a28d22835b2c1c69181ad16211b7e24f84e88dbb2c24101805b09891b6e63480bd18d51b3e6658ccd0dda1b9c16541f5813a024a0f8c3b505f60fba042cb0903e202140fa46cd85be0ada365c4a505fe1372364cb0d137e2c342fa88ad11a51b1e18b834d05e51b1658989430cc11b0e0a482b68d6b000419f82fd05e5145e7b085171ec51aa6353869c875f0ebc48e8b0c8d4b1a543fe854e8d2b1ffc40184968d270ec41d382b68d230224347c0b3056d1a365898aa117a62aa21b9c3c106e51a2e20b80e5083919e63b08b068cd31d1458546678da60b2a316cb0d052a0a5c14d82b7074618b458e4663845208ac158465f961a0da419a84db09a603c432f4661957627ec555465f81220ada327c82f058a2c1a326c0d1056d18e6298853d163918d65a282548c672c1c0d28631960e05a40ff81d68c5f0a5c0b482568c5b2c3429883a506d118ae115809280d301a458446298a721294269450b8a16143415b4627925e24dc1654625852e0a3a044c287051a0224311c299056d188637486eb163d187e5298a4f149a294416586e30dca2c7a30ecf6114aa3d8a30dc251167e095229dc53b1621151e0b585468c2b27644f48b1e855b36b41568dae8c271bbc3788b1e8c2318fc34c460f8f621ed458f460d96122c3c2d185590ada0dec0f880d10c17021415b44fd92ae13f2303cb0b0e821f4c4094605915a0aca300cfb10b1e3eca2e5c0bb090a00bc01180251612172a2e7c44b1dcd15462a885ce8bfb2c2c42187cd102d179e41588128bc326644ca82ca8bbf15f41f345dd96c207da2edc66b102d17662aa8aa08baf125c46a45d586fe2c3a2e9cd5f1ae90a766d6829d1b5d17464f589ae8b9f0c7c1c345cd8e46170a2e5c2d5025d1726586822704c2234a2e3c51d1639171658481fb16c613122e1cad5093217065218bcb148d15760f6855c8b7f1d042dec70b0e0116ce49585b28b773e541738f968b731c2c15945b79da210b476945b59ec23d8c5318a65059516ce36b89f88b6320ac58545af85aa04b22d6cb47024d16ae7528eb88b533c641718f1a8b3b3ed42ce45a7843e086452245a5961619dc40b45a3961e15641bf42e985d23efa2cec2e91f79166e5278a4d163d16665678ac9163d165e415866b0d351656567884d15d908765838761043a1d7a10fc21f160d164e5208bdb1489086610c8b068b23199c31b421f8442087c3ae45838ada2c422bac3eb16fa0fb22b6cb090ab21312287cf610a1e3d8a2b5cfa90afe3eaa2b4cb0d11a62f3c46842e99f720ba47dd42198432086c3ae45678faa1f4c159456589322a822aac9530aa9158e586891914e223522b0c82b0cd61a62294c9bf0a5115760f0875e8aab254415941fb83f62c222a7c91712322c7a27ac4f51619152634c8baf0d2d151e26b8b7d09b10a8e6d682a31b5d150e5878909179e241a29fc82b09e513be53d84ee8a532754288c3b308bd140e5da8b0d0e160acc452887111a513fe24c83b889fb2554159438387062c3a27dc7cd162513de174859c89eb229443788d289e726fc33b869889df127c29644e989a6136c048850b056d139e58481830aa60cf2249c3490925) (ReplayFast.packedGroup 6 0x20d6158866302b520be5288a53059520760d28b070cd2179a40dc2db0ef1206618384d309b602441c04817960e080c02381d2902b2d141f6428f851e2d3414845dd96121774262457f8afe0f5a409c34301be1f8a406c8750c811c96252872485af0b3c16b8b1c901705bc2a2830706462e44268480985f61dd2403c31d0ee9200e0b581d68fff2c3402086608ffb0bfc3ba47fb907e207c3bc47f983fe080c26647f7960e15140b781cf839e2d9c0e847f583fe080c15b47ef814a0f9a330cb0d060e15141b040998172026433047e9858a17f23f3cb07008e080c3af47e3807e06c401947df8cf60caa3eec35706b20ac23edca0114060aca3ebca0111161df2133c47513822c3212fc26704be28fa3adc5b71dbd12f63ad87530e350bae4de82eb106a12f23e5c537067614b23c3cead1d8d1e167568ec08e1b3a0c74c46fb86da39b237cce571cd91bc672b8e728ab7156c37846f79b66371a37acdb31b991bb62068d9c8dc336246ce46db9b12368a1fcc3f91ae91b1e69a8d50835b06b46a544519a6a352a1fec3d10df23a121e8c36d0dee39ba1b6c36d07a20ff42288e1886db0db472c43d18d8e0f443c38dde8d8f19743c28dc88cbb16cc3868db48b67103437d8d9e881b10343768d8a881b0fe43708d7687f30fe42068d6087f306b41fc8d4c835b0f8c0d68d3687a72c2c0d281b307a62c1a171c9c905c616ca277c4ef162116464a9863d05b21f1c32a85908b9b05ec0b085cc8b7f0b7450187d30b7d16ee56e865c88172b8c37a43138626102a198c31319760cc436d8cd287c70c4c1f186c7197915ae2dd856a8ddf1bbc2b547b99ebe3dc23dacf5d1ee11ec67af8f6e8f573d747b747a99e6a3d2a3d3cf351e911e9677b84628f473b3c77247a19d9a3b923cfcecf1dc51e767668ee28f373a9475d47999cf23a3a3cbce7b1d1d1e5673d8e908f2710d4731435b9ba60d6a3c8cdd506b51e3e6d58dbe8f1b36ac6e0478b9b023652005c00b1ad911160058d6a881732ec1f1431388160c4c649440b991e329a1edcfc107b50fde7e08fc481b7036c6aa43c981b6354a005c0db0016355a194c3c91a71036e3c583f7088a102c06d832919fd1e2e1e48d3e8f130f2469d43db9f860f6a174cfb705d115ae7d2856a8e3f3e8438f45bb9efe16ea377cf7d0b7511967bc846488c73c2423144599e0e11622d4cf050b521bbc78945a98b523c8237cce6b0def0db472a44359c4610d2208ce1f0821101670d84048de3385c1fe436d88a21bc437b8e1506da38aa37bc6f71c711bc63788e4686b737941ad43f39bc60fca1eacde107a9156e6ee83d088a31e1c22886f91bb6156c6f546f98df237e23c3cdc50f0b36c4386cd9b0df7361c376cd730dc33574206cd4907f306b469943e399a20cc20d6c6db035a10341fc8cf3199e0f8a0d6c1ad1a491b6e65c86c7991e328a196cc1f065911c660e832c87b711c41ed86e11f9d0f6e1ed8fd688e311c436386e11f991b1e1ed8fd48b7716ec7c986ed1f1116ee2dd8f9c88cb11947c886ed1f0d11962dd8f9a88c7118c3778f1688c716a4792445988b21bbc78a44598b523c8a21ac43508b20db471944598dee390221ac6f11c9d1046208843506da38c221ac6f71c7d10463788e4c880b1014208836d1c5d104637b8e3c880b1bc472543fd87fa10141b68e2c880b1bdc71d43fd8de239221adc35b07fa156c6f943fd8df238021f9c46507e6156c6f843f38df237fa1eac46307aa156c6f743d58df237f21e8c45907a2156c6f643d18df237ea1e4c3c9086a036c67c8404879306b46944331866210441fe83f319e90cc60d68d26865b0f5436d832d07a20cc41e486fa8c9b3e2c1d08f8c86d3280c38687c50e010bce0008b0d06d20cd432682f28bb70b6c2ed462b85b202d4315415b85ba06bc0be815a8c830004458888d10cd18de16c86410c6d18d600086c6864b2af4192462f852e05a431a862e8b7b0b742de466185b218aa2a3c50d0a8d18963308b128c4305dc312461f949a293c310861e8c2319bc308459585b21642004c0090b291e0e20e8b83083d1e062108b490835075634d8bab0d41074e58381d316b207522aec55d160d16b62d6812a8eff205458540d385be034a3b3c767160d1df600088668ef7241c5874779902e2c2a3bbc8131615199616f8664897327a425c477580020bca32dc0bd1606196a3b9c2e313f11dc646d8b0c8edf236458644a389462c3a3b6c911161d1dae4878b0e8ecb2424587476392162c3a39cc2dd02b515be170873881270b64049436186c22c32019c2cd006507de0fb8b0886bf0d7c586419f85c2067a173c2e70add07ce0f98b0883b30764583476183a62c1a043c003010d073e0e78b068ebf075458341d783ae2c1a296c52d16211c0616e870085cb001c172475d86d22c321b3c36716190d8e1b18b0c8eb31d8c58347578eba2c1a3aac765160d1d3e4688b0c8e971d7c583474991a62c323a3c2eb15d11d1646b8b0c870b0e14587437b86f62c3a39fcaa516251cf65548b128e772a84589471b90322c2a2fdcaab16250fd65538b1287af2a8c589432b85b218da176c815161501364088b0a809701340258b0d0bf62c1a06dc3f501b633541778ccb199a335c36c8cb7197632941958c8b05e2323206dc71b07ae32dc176871b01b60cac6538c8f07aa))) (q (ReplayFast.packedGroup 6 0x29ba53fcad30c49201e255880694f717a417a4a6f937e17d434d435f84ce26fc1af45c79ec23d8c28b85c6900336b44008dae8c5b18b429b8b0c94db02dc04940d581aa035c1584a0b8a3e0adc5318a0a94d73b7c7b58ef31eb21164534c9971e89299e2ac833c905320a45398746946f029451b4a5f86020ada52ecb7907d5295e2ac87ca94970c145174a4782462d3c0924a3784ce26dc1f54a3396161a1c5084a2f87de2d041f44a2d81d20e6415b4a27860a0ada2f3cb0b10a2179a508c17502ba28445854a1d80ce168a316c62d1619286605d841c93e72c244f98a13961e2c2402f85590baa00ec2b6484b904e191c34c462d909601143164a11904a21443bb49e993d22c22507c7cd15aa2ab2505c0030595282658683070cbd223e447877c8b37166c2e049f9961207dc59c81f893ef0b0412749f380ce1832431cb0d08e6218a4f6c6690a590b26164824e820703e40818b1c93d3016c4f2c2d5067914fe2fa853e93c327ec5698aac93b300dc017875e93af1de416d81fa93ab02ec09249cf8b4a0b6c26249cb87d60fbc04e82fb0561271e093806d0245271634384fc937326e419b868b056d270e7338b0f1d0e3a241ec8e530df1270656a873a937304c40588128902b02ec20b41f1876a0bec40a81f08ccf1b44333449d860e12724d8cb0d060e14dc1b049a9961a0c043ae499f826a04dc58e499d876a0c74404499b8a6e0c8a2b2c30309a1090e5898ad50ac90906121824109a5213e33f87430c12213a1afcb0d06be2e141b3490d921a0f924b3c0a512ce15f4486cb8d07cd0b8617082ca8f4b2e24288464d9392274c58f43298c9a351c5848b071a62230c1948d4f1ac51e2648687a48b5324342d4455b8c9a1e221b6c5090ab50cb63268509065a0db473944058a12101232ec64d065a19746e644118a1210423c9c5090f250f2632683c8921f193419440db8c9a036a1e8c64d0a120cb41e846fb865a193428486fa8ddb193419686ec8b67193419685b287fb0cb4326850907fa3a620d6c32d0c9a06b23c5c32d0c9a19746e343f98c9a0cb41fc43e38c9a0cb41f142ef8c9a0cb4177440d8c9a0cb42068da28ddf002c3c5447188e21bba2b5c4710ad5119623884648f53243c3d447a7921e1e9a22cc90d08b1118e4868ef908c526664878f30932f243c79949958cde19cc159499393a61d1a39cc1810e71263e1588373063a105a018c1d10062075a4c5c30708ce0ecc1f34805853a36ea400c80510020b2a451c88d114526264a389490565261e2a9817f0679226655d889893030364094497f886203ac15b497d960e1d9c5da867892eb07cc5b581fa92df2c1c02482c10fed25a61d984cd0ae910de586803f109510c6218843716390cfe19f83450561259e052857d07c9258658987cd15ae1cea4afc46b0ae9252e66686d919950cc675485b7066125162c681830511204658587cd161617f44218bbd102124fe419874a926f0cb432683f91a8d24d61c5838d163924ce459892f93c626ba495cb110a8206942964927813e0a6412b4925830607e2491c3911ce2394472d451188d6144248fce871d120e4472886f8922711c47ad88d90f7215ac232890b85d21c7c2ce890a9213229445482b2888b12041d984168017193422289131a8a2444484800a92270f240054911918634ba487cb111e4e12a4794464d99de05c467844718c9a2c42196c90f065a17dc238490f960e243c19685f908e1243e5868471009e0cb2486cefd08ea3bea485cfc707b5242619480da920f2c1c01e853902de074202cc0590b9600ca401c1ff1005240e467885f056d23fe18a84270f0123f618f848108411a0633e86810565221636985f1110a23ee5d4869a91f31b5436b8b1e90ef029c323857480af172c02b80328ca72c1c2a28b0702de1fdc269804110ed1656329859491eb0bfc479c3190ee911d64ea8475161923b6020803291bf064c2b883ee91272c3424b8893059522664fd873e8fe322643b846598cb21fc21cbc397056d236e2978b1c91b33dac7b6850f1e9a3d5246bcd59042a356a46ac57109ed0cc675883139d8a3b6a177c31305de0cc2469ce5b1ce123466ac87af1ab5233e050842b0ae9230e6ac82071ab510e676884391da5230628384da917f3d047aa48bb8176048a45bcd851b1922d60b784d8914721bc3be435186a20d2c15848a1815e034a44fcb0f0ec62f24241489d80b607ca284ce110612384a283c5090a0d226e43e8a268e071c0c380489997421dba44bc701056522567648ede912721ec3a2444188820ada283c5071639222e6c68da0911318f419548858be21b4c34f4883961a17d453b874891031954195487f939a17d432388330d3121de17e82b090eb1c644398185147d21ce2c681830e3121b64938925163d09b61368273067921ae06e80df056121a61d085590ef5219e43b864090cb06ec3ab4863961a1504024836090c30a2c5b0828c8ec32c1c3b08b5b03b1217e182842707dd1aa631f86a90b2921760268bbd0ef1216e2f582f48c9f193c3bc4859852e05dc1474857866a133242ac1a90561214e30f882f0bde0752428c7430e820aca427c5ed05e902661e180dd0131212e1b18b7b06cd212614c80b30515211e3a085bc90831914368869c907f21c43be480d93fa203241ec58f0e750826104820f0999) (q (ReplayFast.packedGroup 6 0xbba2e9cb5f0ba510365af8b4708191bbe5af86ee80172d7c0058d811b2d0ba630082e88b3b18042ce4ba395da3a725d0cb5f1af92e765af8d7897372bb47504b998b020f5a5cbc75d066a03c43114b95857608040eb4b91939a17e434c4b8f8e4628fa352c891149112be35284af0a9d015602a8032971b02bc0924b8b88ea0d825c3c2f10ef1242e0208b1a87fb0b4409c8aca87a32d7c5768b4707a21c345bf83fc8ad718042b5890a81372c1c0b481d90136095237ac6f507a92e165898abd155117161fa8bd9108100a601480370b892e0e03d803915192e06589894315852bfe0b78afe96ff399c1d78e6887bf369c1ef4a1d943a2c3a105c2db0ef10826104820b03252de658985810afe2f6c1fa47478d3a2e7c35042b996261cf43a38598856b0ae415a82b696bf35bc1168d70900b36646d2880486c7011c1b144d789b62d7c26b4b77828604925a2cb0d139a2d125bac2fd0e612dce5348f58916322c445982b296df013c1b04a8988e62a2242ac1ab10a918be3178b6296d71bdc1b6404f8bee013c5834b69811602b41474b65860e1d725b1c623056e028c12b441f883e2d3421042a79b5a0a9c6d74b5d82de0b044934b579712117a5a1c47316852d560b5875e96a7036422f4b51961e122c0338b4f961e156419d837a82b7059c0ad4b4b961e15641a7837a9693188c14843e387c62d1e64582f11919282e6c78da1141522d641c8e748f8314e445a47bf8f7e1f04159494b82da09421f1c3e305de252c65b4b458bd61dba5a1c30712cd2d0634f869d1522013c16281d089d30adc18284e8902b163440a4b3b885602c43c146939cfa1a4c73f4b398176105a59ac3d51b6e372a599ce7d05c239fa597c3b50561106654b8f40882f106420b45478a8e2caa20ccb8d08312cb61988a969657133447f841d01620ada594c16509a501de1f3807707dd0f5657783d486db2bbc1b643f395de0fca3c8caef0f210d6e577835a87a32bbc1e846fb95de1bea1fecaef07f92c9e24283b301761e0c19b84cc964b05944ec47bb8cda1eea591c66d137e26ba590c30d0ee92c6e071806100652c6629c852c962f060c2824071884201c420b4b158bea2c1a582c9cd0bea1a62271cb131286138a581cb13129a1cea580c16d0a1a136245bcdbb07be1c1445b4aff8afa093a254c4a916211ece6ac87b31ab524a673e89291cfd282e14e8db68ecf28fc5eb8a40872f3d847b18a651415044e73e8e7f02260e5a3aac76717421d5257ec00505952bee12a8251058a029c34c4a038122136a450c09f114116f650185bc95f30a6c14a8b1c95ef39f43138e7e95eb2c3c2af806706f52bce391870090830f1439d421384262e744204af18176121420b46e98dc61ba42da4aef9bb20b146eb40db81b6351c6a74aed9d2a0f147494a0b9ec2282c7b14aeb8ce6216a44bc7db112d2ba60dd82ca95cf160455d83ea95cb0c1426847398b021cf2256c229095a1ce2571c0a505822b861278adf96e20932187c30f0ee919fe586853705fa0d8233dc67b0cfe0aca549cb0f00ce12241bd407d840a080458e406f952601f403780d295bb121419b4adb961a119c18383348efb00a401b81f2832b21bc0ca877c932f3b6c76e86ff1d7a1e12109c6450da21a7a105c20b042613323c7c3ed168a0fba3c6c78f0f1a36b46d78da516ea36623d4c9b7128626ba0e6c69b039a1a623d3c00f002a0dcc18b8481082d1bf617887768b530dcc242868b0df9118e23185a8880b118c3d343d587aa10121e4c3c91acd036e06d8d688b53265c3d44509932e3d1a21ac5a91dae3bc2208c4110a1210d473249998822398241cc4111cbd16a62d4899888b33bd422c42c5858a20e4583460d94261832542c35505621c9454248f586960eec47a4a5794ae2c423f7c57d0fdd200e4018b06914722944514987835e261a433c9fd10cd1fee3fd8b0a8faf25443eb4aa396262aec4fd8aa28f971f2c58847e386921f8a568c4a1063a1ff2479c34d11e526761a084ab13390b86490869312520b82505c521141518d625283b505fe18d24bac97516112b3625083c1063a1ad242ec85d161525063df87090e821c02406c94110191b1e2ad86c6959702bc0944ac795a617ea561cabf07e92b0656b83f4955b12ac25682b095531f0c1eb4aa795762c4a552c87d16192266589893d15a62262479c4ab11e52a867798458953f01940194a9b8bea17dc1b0412b82522ce409547898f121e9a1d5ce531cb50e6e1cd83ab163901be035806f04a52a6676d8a9793323bbc2d44a9590560bb2307cd590c1e356a10bcd59042e356a03ec07700fa094a549c07300f2094a548c69d173a1a7a450c01f003a005c31188a0951f3334665813c915f2b0c3a342ed85da2f143bb43ab9cfa0e7c73f439b9cfe39f41cd83ab11572c3c1ec8b0c875f39f45c58e7e873f0ebc1cf8b0e8a9b2c742a6820509891816457860490472c2c41d88230ef11eee4f589bb135d076658381d9166e075a026cb0b009a2ec438d43538f76195c444434786a60d1c58788ab16192a3607782b6951736846db493f960e17d449f42ad8086080c0ed42a3855a0a8c58e48a189222282311c2970c450cbe4a78657065506060c0832e951300fc1b04a878afa0c1436f48db8a6a236a18dcb0f06362dfc2ea4a85862e0ed43fe4a819066) (ReplayFast.packedGroup 6 0x19c16a8c6c906b31840d7860c82bf057c41a4c7790761c6a63acf7308c931ce106897490a7214c30f8645152131c6032831a98df14fc5864883961a18144414c6780ca0cf2037c09f00dd1efe41287bf0eed2a2e6c68a8b17a5223e24c888e81d3033c07483868e2f0a5c63347038e2e1c0a630cc6106f531b62458bc49417282c7b04c6b80be0e3c18d4c69835e0ac2633c16d0c353196032881298c7019c2448a93123a0e1a630c0c3056206c43064c5f8a6a14bc2658af90c3531763e188251765228e50288a298b70fd45ed83d69373036416a80bb090a26e25d9c77717661c6a515ca2b161d31664138c578cee1dda62acb1313f61cca1f9cdb707e52e366668ccb02862e325dcc2ef084232da5c6ca8f171a3082522ca4917722912515cf630d9a28ac48d8aec986320e46184c17961a256c4ac8467182d314e2f886d30d3530de3398c368d2b050c15b43a187422c42025c04b0d291c16745879a87532dac38283a8966f0f647294aa5954a1d2246ec87d11b90d2e1a58b3698a32c3c73383d90e19313e08982df15ed313632b898498972c3c73483911821312624287a4812b02541584c47876611ac612c48501b22d5a1edc53902de15f426e42e985d20f6a3b2c0690ec930866128ccc87ab1bd461083d4988b0c844488af098870d5c53687dc8ba31a0c2e84c419db6116261fcbc908b130f64cc8e7498772aec50741a9999a184c66541638352058a313c6270e9d1a9656986a498730b5405d8485011130de4e685eb109530d60808b1c98670bbc2284c319cea30be7458ad0981f02d4049492998022e8c49486f910022daa3c0ce510f210c5618a8780941f27ec5074c079b0a363436d8c0e97f33b2c76f4ba1890a2e7605d812a97371cc439447918de230045d183d91cd21be21d4cd850b660a745b543a395f20ea41d14195915a06240ca44118f2210421adc35b08211e4e3c8879287ef0d6c3c942e985d20fda3cdcb9b0f352e565cd8eb695a32e6c75a43c987922e8206dc0db17410fce6e883f2951335945ce4a8788d62fe2340c8a70d0127fe6038b0a930f2a2458648f5972a2c1a2e2c5c51625108e215858d07661204059831f0845213e00f801b150d10862108b0a84170bc410544a1894223d2423c8a9109d1f264c38b088def1f244ff8723108d021e1da8ad08087010c099820300b6021a1b6c6f706d9267e4cf898095df02d4158493195de3d8a3b9c9310ee50c2e185877492170d1448549d1813a18aa04ac0a9012922be4e888ae8f171e2c1b6490b8346242a5c6c51b0a320ada5acc0a301a5296e5ac8f609417296c7b1465d827a2e3214fc29f033d05360a68a0a87470e8c31143d58cba0f52520c22114812cc62e986da8def1bb414e86f686270c4c22c475f83ae2cc43af4c2d858a1d82194c32917392e8e7448ba2884319ac4218c06829b30846db411f829a047c58e407180e21082615c3b308ce117a18ac315056d30a6666814319952d6e26d8b5b09a9309e43c89150edd30966658147828a051a611c8f90e8d30863828d989827304c1b646cd9ec23d8c2da85210a3e1b3260fca51110e29225a9c48516a528662428a18983b0b540914c1b81760b545234bd19eb218043dc8f411e7218745e84c198a123d6260bc361182b013c34c43c780d20f1a609cbe70ded244e73e8e7f1252244a0dbc1b70d312fee1908416938734c45838b091a8e230c5fd43af97460ebc4e14c119ce23002607c29d1b6d1a064f586810f5130361d981930841302e6e783f29813028c3934c078f6e209c3bc407180e200ec5464c059ac62e72601c389135130067438ba297ff188c15b809f04992ff616a837c87470e8c57c4bfb88a2174a5fcc0a50e4d2fde16782e497eb3ac47624bf396e20a225f8c22902fa1c625accbcb1ec529b63988a6c84a709445ac825297df174c6c74bed816621825f5c1770a36067a5f4c68b0c452f9e2e986e097cb0ecc5f1c4cd0d1d2f8672e8e7097bf3a1c5d18eb0923f247c5d14bdd800a1b3a5ebc04103a11a3e210841d06221a3a5e9cdcb07a9025604a809297a33dac232856a828f051c58e4bcf81761ca21b3c367161900d65838203006a074a59bc3170ee90d9e3ae8b3706cd2f3607080b702452f2e28f8521056d2f267598ec50b6e3b6a3f1c0b10255035e03080d70fc51a5630482f4895f1a542574bc78e3a29945204bc58176291a5e0c03f00652efe1c88e508e1b1be4386486f90de223a5ddcb0d08de0d82554cb13157e2aa2155cdad055636ba5dbc8590d212ed6059843101a52ec605782b68bdf17bc36981d4975b2a6c34c4bab88ce28220dbc1b70d3902263458088975318fc32a87de861b0c3415b491f9cd22c3c72e8e71123d189630a89ae8b2b18fc2ca44ad8b1e18920b1c1630959026e162882b01350ad66d682b51b5d2e9e38e85c0974b0b7c1654b8b8e8e2e2c34e4b5f95221a7c2fc81d0968f0b140ea40558b96015237dc6fb0e192bbe52d8a61163d19d633a85eb0d312bb65878483174a1db2489c92105951c7e218841c8b3b1c7c2ce46018c02244a49bcb5f168e24da386caed0e190cb65af8b4715de0cb232ecb4716be19723cdcaed0f3516ae57685aa8df72d1c5af86fa8ddb2d1c5af86ec8b672d1c5af85b2835b2d1c0d6478b968e2d7c3c543f9968e2d7c1fc42ef968e)))) (q (q (ReplayFast.packedGroup 6 0xf740838b4a821b01bc2548b1301321c940328481094e12944358c6900b225fc062855910ba0b6c042810d17322a1a0cacc65161904364a1851081fb01bc25484a7094a21ac58980c50d1a08b43e980990e4a31a41668059131217ec2c08717150d01be062815b00de2c341a58c6480df01bc0628559124e1c82037cc9d02b625fc58980c50ab21cd4037858f15a62f6c1a584810132249c43582b1059a019402c803301fa2a742b383dd020e0dea07ec0c5069632740ad82b100ca12042ac885d05b6216434884c506220e1c1d9807080df1cd4297815b0b3e2c4c062855913ee1f4c3ea834b09020264493886b05620b3403280590066159c24c8989114617ec18d837b0b0216841888717073201bc15b8b3f057a03f45da410786420c440ca862310c202cc20482b708be05b4083810d04ad27de39a8c9d1626056c4bf80c510ba1a3416d8a0706960264493885910d60ac416680591312316c2c08a868e6b2c4c0ad859f12fe03142ac822d10ba0b6c4fb858f17b616841a58481124e21ac331806500b2021419e84c504de1cd45cc8a868e6b2c4c56983c50e6927de4bf822d10ba0b6c589815b018a15643468a070696249c4358663059a019402c8989010a316c2c08a86936f05bc4fb497f85e219ac0338bfc92b71f6c1eb492d9626126465449278696026463448af9406134a41ac16d09a6135428d88da8ecf126457945d58baa03441bd474f9056315a396c67710391a5616d8c7a8d0305dc6394637845a179a313c56707ad0d2e1e0834a89770e2425d45a7928630ea2c1c5ab0f39138e53a88ae89970e341d144c782ee0ada1ccc62307322be20fec1a50fea07f2260c85118f112ee1888384896f0b5439643cb921e30146a38d4e85930b1416442c792da258c2338a9b0ac109ae0c2876682bf0c844488a92818b0d3c06240c782ee0a5c14440c582be0314063825d80ce129c3988bfc84272c4c3e184e282bf0c1c0af80c5094e031c58689cd0b2e1b640f2c48100ce02ec16a8731025d057e06284bb096e129c24080c709522c4c184855901323194435872518d22c34166806500b200cc074862302be040c30d822d03ca1a0c4db885d06420b6c0ca85830b42321419e8085058a0af459f82c701fa09bc15b860701a61a04218811b0635079624084a70795057e4a18949128e0f14428845f18ba0434651410396261f0c067cabf18b501be311806f056d031624080c518c2019c5fe82d5179a02ec092882b05e22c4c39b80cf02b62dd207cc65d0d29033e071855900ce03a416a8309161a2c144e685f50c7e1a6c64c865d0286030c15b815f0e61031607c866914ae156407c85a10b3e2c4c06287d30e86262440789ed177a1f0c1168481161a0f7429784cb098e324c14b829915f228b418d838500be033c15b40f9860e03e2080c58d194903e658980c5161a040c5868b13018a1f4c4a3867b03ca2c3458980c50fa6262442382cd078a24f43e1815b045a327424085590132168415880c305f20dec1c2841f00be03e43118101098e317a0f2c82b12b62c12081c3dd04262c4c06287c302b608b464e84810ab20264081805f00ca0ac417c862303ca0402081c15b0ab203a41bd80c310d631a4158852d00b2132c2638102842720ac33585f503aa321c35841e7961a087431341e58996131c30d41038c46186a080c52d03ce079414740c589022c4c184855919562ef433487430e8227b44c4853b0b3e168462d8ab715622c643e584c10a5e132c0ad8213013225fc341881b018a32ac5de85590cd21d0c3a0859f0b4227b45898989098214bc58c87cb161a316c55f815b061214ec55b8ab1042625fc341881b08ae0264240883d0b12249c5028499057a2cfc3408b1d1426040403282b101860e140818ba9083d04065a683090ab203a44db831b106a188c1fd810101a5031631b80c500ca2a12109cb0d0e861d044c48bbd0cd627342fa885d0bde084c2cb87490c221d3c42688f910a21264135892d04ba20f41658ca50b4d25fe24083ca818b2cfc15e8099090203a42ee8085018a0ac443580590066188c15b897f01fa02cc0694637957e16044c48bff00be0194158800105f20acc311824d014e18dc4408ca697ff2afc2c080e90bba021406282b110d62ffa653c0bd0f4d03164c4800101860314159837b070e329c0384cab90562eca642c0e9190a02141588bff80b22ffa654cad30d19249e2658b0d0132056c2408559107a28143408525124e01945424927906a0cf41388926994f2b4c44089f1112219544aec95d1309056e114815a994b0c7c58b4ca3820e093264fc2b10cc6056a632c09918ca0ac264ecb130e66281c502867b1021326e4e685f50ad1323e4158c8e99332c345498c6312121fc264bc9950bcd2b0658987cd1581325645887ba9927186c12880a71609099613b82650c35324663482b100ca139a647c9950eed323610682b699170b6c6434c898e62117a561cb130f862b0a1eec8471146159a164cadf05910f2e1e583dd05fe21ac22f4a7f962624f453f4c87905619ac3bf4c858612030c17e89b698ff0adc23b805f070d26de58689b718fd320e16a84e69633069458c4c69836231a2640c53b0a5931fe586837b070e229c48e87f098fb022c05589f88fe31fc45864c7b830a0cf263cc70b0e9531b64888c0498c3) (q (ReplayFast.packedGroup 6 0x321c5854bd598b22c2a49dcc6b161d21be49d886e95572c4c39e8bd507ad24ae5558b12881b1034583483792562c4235dc2db0d75056e253815a85db0bb458544e3906e138a5d9cbb31615228e4a388a2887310e47684cd5961a119c3ff4cd381462972563cac7162517660ba818916262b4c2ec4cd18036005c46b4ccf8042007446b4cc996161f0c4138bb2998f198c5a44cc585b6210c14343018602109c3c74cc392ae22225afc69d058a2d7a5f4c2d500b926864d087f0818b13f4062429397d20a4a660c58b0b1201f2658c4cd083d2b7605c81f48c2b2c3c2a786150945017605d8adc80a3014402e8252864705bc2a28322839f073c58347818f022c3262dc9fb158d1a5e34b8b128c7f18fc2f3462788ee0e0a1d6c62716250e161d6862287072c3c1c18b3d0709277e62d8b1293230c1c2ef47bf961621443df42e39322277c1714b558afa0bfc5aa40638912018a127c09d0456093a200c40108060a2261dc46908c201f203ac07500d60a225adc30516b5161e2c38288833f0a5c0ff819e95cb2f2c57282b695ff05bc2be8adf15fd110614c8cb088733b4c21c8440813720ac04d8c3a997f1f0c55e873c93530c044d480ef0f1d32f618387ee99770bec1f34cb9869e2c3a549cb0f069e2a4a65ac05f09892a4e2ac8a92927f2c1c384893e9967122403389c684a3028c1284885910a0b2a658c0a304992e7e17b830e8e8b2e7c3a24caf85fe1352644c489191132b62ee81f900be131a064c2ff01920bca5b3c1f900560cf20f9cb6703e532ae413869b0d3a17c4321882e99530bc433b845e994f028c652c42b07d5327664e8b1299472c2c3e18a330f7d327e589894d193b2b045ec896099331f0c55e873e950f2aec5434c93891604925b2cb0d0a6e2d921b7cb0f09020dba646c0a304a51e8e76587a30f121eac23882e90b3a11947b58f5914d22a84645c5b71dbd32162c0873c8f7b0754350869b014e11d41f3447f937e221220dc3211122106a09bcb130f7a2b5424d4129826e11fc0944bd3829a2f4a63dc3210ff931e605380a50a7d31ce05d886098cb0c041b5460b91222c3a1d6c05f0b450e96634833c807700ec30543a3852e0a641d183a5075a0ada52fc267099a29741f780a314bd317e1c98af891ff2c240d2855311fe1b740bccb090fea0adc0bc89f898af060c16a829283d307a43904c5180d21dea320c499056613f43204c3b902e0ada60ec17703f910360d2840c982f07fc60b492b8ab20cec4954c1782ee07e260ac4310d1d301e29c8b2897ff2c341f38361014e30525f6c0770cbd2ed62ac8b1893c32af44a689e090772c2c40f883b0ef112e642284b897532c240d285590a0d2e6615d825496eb154c4954b5582de18a23d4c8a70f5101ee584855900ce12da036c07b00da107252eca5d07d122de6c688051b4e22da59fc01d002e02c4266841c963708345844af3960e14e40b787f5034a1d7a206c5391005018e158873100c6271a0a6c3e30ab6353c6028d8f081a05341634815863a2052552c3c501b211bc1a54a9d9ed615ae232856a950f2c4c4a183d694eb1cc44e84a2d8bea29dc3b4428b82ee0a5c1458289045a206a3f1c09913810f562d983d4826304c43f1478b9b321e2a498c9311ec102d605a8c1c8ebf1d7c5834a0385621f7458d49f7939a18424e0c725193d25fe7288c508c97192c195483f911a20fa4adc09d0125235e6ac8d5b1612235c64646bb817a1aec091408b815a022c144492782ee1c62046cb130f9a2702041c083011a27e2483cb07058a05bc0e84735961a119c4d8471b8b1e02ec34546978f9a1cea093c06705aa122c09345fb96262b4c58145f7859a1c922e9c41d091e1dea288cb070582241a283c20300be1772265cb07099a1fe45aa446d9622155c392872086fb14e458843658a16141c02d82d3027e049a1a5c943090a2d5a163c3e30ab6353c60284510ba6301c6c285b3053a1bd202cc34f00b109765868a771549016658980590f8620940818947129221443bb8b1300b2040c4a4894710a21f0c41282f118ba1c6c16d806706f9095e4288c5c832b27342fa8696821b05b428684d481fb2c4c55d895a818b159c41e405980b2019c06280fd06962ff40ad873081fb129412e405992fe2c4c062855900b220ac07e84a9094a129c5c98733021a095c11687d306ca19a43a189890b420b1c2c7806705aa079404286d9032a0752163cb0d058e17ea1b2c257045a03f4254873300b20434062897f10562e4c25384a5191621641b2858f0b4206540ea86d903c90d961b280fd095201640868b0d018a2e4c16385fa881315cc27b43dd8576076a1b2c0fd00b20434062897f10562e4c60b425781fa01640868b0d018a2e4c58982570e861d044c482c718b5095e4158bb2821b03f402c84a7094a25fc41585f503aa1b640f240fd818a04345868537193a15644f680fd045a322c42c834b14ae31a4586857d15b6119c04e8726832b2c342fb8a9b06ca11b423b84cb17d90436062834b00b2056c4bf882b0bea075436c81e4820f181459140fd905615640838b1312fe01644158b050c7e03f44b68c5a820f2c3429b89ed176503f64a385e680df18fc582405980de1294253819500de12a439984a7094a21ac58980fd0b1e120404c872518d20b340328059006604341168a9d0ace) (ReplayFast.packedGroup 6 0x1d5e4fd8c1e8cb32c1c2fa87568617210c32c42f785ee0c2a3a5c8510e221d2a5c5c87b05952dde1d08a4896cf2c4c3e985fa96bf0e8419e4b41895217ea37ac6ed053a1bd259ec58f14912b6639582b689c30a5c270409b813624a2548c48117c929764ac884a8ac317d42b04627961e0ce431347398b1e1ce23b0cb070a8a1d845834803899a29722abcb09099a2d9c02d8557041225d23b0c8030ff213340238760950f190c3a349c380b62dda4d2ca8f11a22f7446b493f8c7a1a62440c953110119862c08aaa80932c3423980490cc10f5610483d485730c9c15c492999ae2e2a431cb09040632d23ffc30706651cd61d9885e8e5b2c1c3a0893e8d7312645e142f985f20c2a353cb4116be2c32318c2f9164116c64488ad9150629222bfc2d5030625d2249c72d16150ec60508ca486bf1c4c57442ab92aa255c58588511945095e2c08307121908c660089291cfd073e5dc89c280070aac001404f84ae2c2a019c49f0e41009e58680330a6e2c24114822b09262c2c3418307004e250c39a8467009e073c58682290456124c5aa87ff0cc5073e5838059161e08c44c381ce84632c3423382290456124c29b8adb0afa0c1c392899b046a05b439341cf93761cdc41586111929009e019857d161a0c1c29b8b09045208ac2498b0b0d0608b40e7885d05b61cd456d846717e6009c0118b3d070213440bb80ab03f5073e0198b0d045208ac2498b0716aa3354331403396122c34114822b09262c2c341822d13f600cc1588a8708ce0bec23e81cf006608a423e8b0d04560ac417d846716161a0c408822d10ba00044fd8b090bf62a8c0f88301085608c45858683045608a401982b10002255c31b42318afe20f465d80a7014a20ac2f3832b017a1adc35c86a705161e9c5488cd7056e26941af83b10945073e5838541034a218c40b83f9039e160465d8077045e18c415b41cf960e2c34233878f045a0f5c4d18b3d0ff2075c162823117fd00ce5848b0b0d062c3401983c51286255c4aa8637039d00ce4fd8229045608b458583d715761604046873b00662c24030403396122c2c341858f161a119c67983b3060200cc02085cb160e0adc2d8828b017500ce58681b10926117401941cf83622c1c2a08041102e073c2668a9d960e15040ff81d2846f3d643d88a9c839f08dc0e78231045e297211bc235046e29725c2cbbd0ead2a8e4a18aa2967b08d411b890c931f16344c749f3960e1504392816f17ad23b658481b100c2305a419c48f13d62d5a0d5c1ab069223b2400cc9b1619065643f88330c8e2ebc0ca425d8bda0972153cb1313f62e12001c80100060a9c15b498d93e62c3a328c651131a2612361cb0903f22cf40fd45e1807203c436185e080f301e41444ba591a22e9446b45e1822230d221cc5e1000610e267bc485185533d64f588a7164533c62358968815302a45894af5893217ea4a3cb13128e03f202ac35900a902a63ed8abd1555024e04b80a9012524ce2a58557163911ee23d846116ad246e48d84a28a8f034417344df8b1a127c2a343b5876a0bfc43484df145d21a617f86288d0f02ec5a446098b021cf22ffcb0f09160c7c57a41a39612068c16a80610e550bd62ff82f484a725344f188b30d0e26bc1298cf100d21824584845d08a60b5405d812284a72c2c0cc826712662c34459889113c62b4c4a682cd16221d0c67a8933161a22cc5888743160e150458481a5129a066444889e310d20d0c39084a91786205c569892b0b0233bc22b82670d8a0fe4311825301461fd415b817713f133d61a18b07161215040d288690e4212a4253892b0b0226ec5f94cf38766329a678c933161a1a1c45982f5009e2c441a1873497e72c34183847d07ce01dc04e872514110a1e5f9828699df08b439d4bc395a62b1c5e1873a9253300449489211cf91a1e3438b0a99db2a5c675c5b71db524ce585894d0d0e26fc4994ce985fe27025acc0b316b12d6e15b850b16b523764e685f514ee2372673c06d056d3396374893099c704f40694ae9960e21443a540f383aa073457440eb81d603cc2684009950600223d4c9eb0f511aa64a486a899c327f42664cdf8c7a1d1a4facb0d06862b6a004c9f500112496584855312491d1658687450ee133761908891083d336e58683430e693366178848516ad335e35087471953013c5864c91890a32a214dc29b192132e658683490ffd32b641e84fd1625324628c84f6991f074c01185dc8ebf14540c9416b960e05ac0ff875e9553015c158464996262624554463b8c761924195436f99720dba128c57d04a1321e5808b7b02192dbe3bb877916120b6c033833d0cd2069c583485b9152216a322c66b0c8a273436885f510561a8a5b6c49709450f26586833b16dd0de624783790a85020e63e808309a103361e48d5901b6243c6988d2f16da356a04dc8270135032606680c887ab32b458442c787aa0b1a07cc6d901f126a66488b0887f326a4586414d87f205323b3c1610ecd280e6348a0297a70fe45e94c83991e2c2a447c187111d2b761158adc98d725341e28b3e8e372b4c38d4b7596ea2c4260bcc831611141e2838b08976b2ed458849fd982e2c2241fc9fd107d241e415890686970f141a541018abe040225dc4bb161d2c6658c8b1098bb317458544b7896e2c22340c68116111d3e3a78b0a98b3))) (q (q (ReplayFast.packedGroup 6 0xb14160869881e31fd40dc830501e21342017c7f5005e0ada654c4a9176900be01781d2951302ec4398b71128915262a485f98bf232a2177c2ef1512351c2284c9b99362c2268fc9fb162534762448d1b961e2c24659898c87ab0f545844d1996620a7459a4d1788d61fba68ac555158d3016602891102a12f462848bd0977315545dc4d138902006c1888bae87ab10ac21383d49a1f120419c8c2a93b7276c4d989ae9a1b0c9c2cc873c99df2f9c488855a841b1fd415b820d0ea9275616a89d495c7162443049038afa2b8a44dc3b3120510ce53b889a885f1fd4217843300f93366584820913f1097612e8b0c8bdb17b45854329960e29dc1944c5f93f62c4a1ccc399073a188a1cccc5f073132fe37088048bdb214437343298bda0ca21bac06706e9253e4f1894f130932c658685f5137e1c520fec55303f92eee1d9896910be01cc15b4b7b89b22dec26a4b959b320a746d083f282a305445448d4718652cce1f18bef166634ba377c6ef17751f1636d86e10f1a201468a42dd8f8a0b72568ce8d15a126667468b948f373a343cd49379d162e523cac9990f2920e64cc8e768deb20e43ca40cd819a364a005c0cd0015036e06d8d908dc3036c6c946db81b6002a363c9370db5156e49b86e087c724dc6c742ef87c61b1a0aac3e30ab5054617786c680731cc401c414d82a20552065c14d0de9032606580c898e732c458646b98d722c4a57acaf51625316e33b8cd8858f0534163435b86b62c2a58ac53716292f6e5ed8b1094cf299c58445e58bca2c22019c033162130461ab8c108cfb316c589463b8cfa18ea1b4c369162515fe2bf8b08980732fc5894257957e095a562cc0316190a6e2b9829a90532b144144947830e251a551caa3162527462c78c728ecf1f3c3b3488f81c227421e1c175111d09ee375827a80230f0c0084595929216520bcc179161101560718054925f12a4677437987420de21afc8a7125d0d6e3398a1086532c1c412835e839f351c06683291a1a370c1ad8c0b1a26073c6874c1b890a306a1a9c95306a52eee3c68bba9a2b302c1ad4bbb97760d6a689cd9310093446177855a9a1f364c6c783de97e7366414e8bf28e131edc0bd87410e121d9a686c00b1b261e32685c55512c11d663ac8b069a13214458c8b069a0f1604495498f82c6263a682c9fb1779340e058806d0249340601682b68b670bc42f343a98b660ea24bfc97f161927461de89d098a30b5462847558eaa2c1a67fc3a10aa613fa05ac4890169261e5c989870e492c7e587854f163e29f43b640eb860a03ac1f44cfd85be296a651cca3161d1e2e1d08bdb16110ea61d4878a930f2c34183898685e70bf417940b580ce02d230dc18513f1178e5478c290bc61b3a056c0ad0c3533ee6258a96962b2c3429d8539162a15a2525c427149533e65838b550a220ac2675cc7d0a4214341d08a44932f1e1c4cb45af80b616ba5fec06717f933a616d885c99af0ecc180489d9612085444e41f39612157c0c189e505aa019c0f9489d96120b5444e4cd38d061ea265ec4810f49223e0c48555111d326633c81710a76134a625cebd06612f6e29c81a50e412e8e754878719d52e16585866b10212e062fa81cc96b319a42734b3391862c221d7cc4b075e300254ac29908562d6241fc8a712aa20fa019c553006502565878a9300ce2ff418b873080730dcc04a402d805a00e42d6412b816201b40954a75961201f40d289f88df330045d18b7f0df129b62398cbc93cb2c24033855f13c9172e2e582b0938b2c4c4a98c9c8fa32c2c02c8b088b2b1f442ca48fb95a63262449cb0d14ee224a2efc09d0bbd1d665c287588ee70d5c53a87dc8ec710fc21d807c802722e446387628023004c0088a6c8bcb019c2b64179834a008400e80190aa605e217ac5e505e91b9e58586771529084e589821317b62e0234fc581026e1264589408786ae021a1f6cb0b055625044e2428391f61a7a140cccd19962a3c3738b3284fb007400b846712d1047e1f383ed01fe047a13dc28104fa09ec141864d0ee501e656580af00f132c62a283071652119c66a847d17d93296589893d1585326e0f9833c95e339a458787950f322efc41c423794d208da1cac39518bd0dee0618af081a32c3c549834f0912019c06885a2869b2c3c18b834d06f52eee45b8c0a899f163c39d44c98992133c5dd4a67834a299a628cc9b18a2291a31dc9570c7509ae2668be30b1e09aa361c4cd19a60ada20fc6c3161109ae347841f169a0c84188826b169117a658385e912f91e5e29b8b108f2b1e543cb8b7f1ce9328e033855906f511461f18450984f309c5864105820a04b264dc0670912291a4f2cb0903062792380cd4f18090d061a0877486d327ec2fd4349961a0d244c342dd85ba13941b4870105622c1c0b8886898a733a43f74c35957a27ec5de4627961e007c0108626983f2c7452a84f68443086c11085c098232c34237867e8813229c2e8415582aa2be42044bff85d6153a168c2d1133d2fce6d28dba97cb2c3c5eece6707b230422e2c3c50b892e963d98ba4975f0ecc65846278902189a0fdc17303f520c641889929167199c5d743ad91660eb25ebc477070d13e6254818509f2290a5e1c64d18a52ef62c7873c8d8705dc0ff86c29237153c55a89928c07180c48d4bb997862c4a5d7c827150d) (ReplayFast.packedGroup 6 0x12145e6882711762f144ea872b01c61c942368bdb0a96167c224811f0a362df43508bbb01da21da07fcbef07c633446678ccb0afa2eea035cb1315aa0e842a5851b19be16cc12f8242801734bc0e48b0d07b201ac03482db162209241e9840b01ea0ecc2fa8e511a8e002c65b8d111a9e3014066878d090a2f3477388271b3232fc45d8bc513aa1e4c0718dc306b61ddc3928c0b0b3e168422480ff098a27b408582090a3621dc35040ff99420ecc2db8f9f16262c342fa8f731622209c2ac854b0a3633343508cdf07c621dc2d984991b4203fc2ec82a3034d146e0a28143028e064c2c4851b0ae22eea07acb1310fe040c07a80d90695102e60b8b1084930b6c24282f1117507260e48b0705b601ac58880690a8206944858343090a2f34413872508da2c642a5859f04921ddc0cc840b16262c1c2a081a5090a2afc081816f04ae24b41e287e709321a344ea8bbd0e561c6c673440b99ee119c18380d9023d0f965888aad16e9047e1d98b13090a209c4ea872b023e029c49483e501f21c6c1d8411f876625a409f811e87cb24a426b80f90a32051a124c48505e222ea0e4cb13104e01a416d835b0392181c3bb8b11090a2f3429b83d30686209c05d88bb178a2754071872508da1c842a584550b3e1124124863d04ae0c1c494814511be051a124c53710a2126400085d90c920ac40be830712ea2a6c1048249145d0f1e3988cf684af252408142498e7210720e4c48505e222ea0dacb110a6e00cc5668c6883371264399410987a62632035cb130c2601ac583867702121adc66181b50c26066c33b81090d6e330c16d8069108601ac5838b110cee12641a388270c0e22c43028cad161e009c2ac831b12760e245db41b5961a22b402741098cee184c0358b0705b6209c0348109161a26fc2fa88a7115a2c3c24587510bcd0426588867700d62c1c15589df0a6e042404684a9064a119c1248256821301ac5838677055601a458883d312420c1c4ef8581104e181c1098613068e0b6c05d83e50a6e0c1c2c0819b068e19dc41388a71162119c31e88891362095c54d81090d3224a44da8225036a07241e386170c32102c2dd86f30cb601cc5a0865e87cb2c3c2ac848b1926021418d860d170601cc23383e48c271aac5868b130cee01ac58386130d7a0aac5914613962201a4355806b0c262c1a312c5630c49184e41382db0cee2c342fa89bf162612143a882eb07a6284430382ab09322bd44d784b1195a09e41d98bc508b627546818a6f131a158c30946ab9622217c35e86ab00d62c1c29b8307162619dc41382ab06862c8c4ef846716f226c454d8257076604243de492196262af433b82ab13bd217e034848508ba0b6c45d43a7843a175a118ce53161a32dc6978b07180208c473e8e7f05021bb41d3892117491d4631e80bb148e1a62035c213076601aa351cb0d060e32e46944621916a1eac6178a6a834f3af47548e510dea16ac3ce8f4d1cce22d46178ec91dbe2a842318bd1152e312c6008e711cb6370c59a410592ae2b5427e8499171d03d607a810480d7112c03540fb94ee32c2076c13f032501ae2be80fb161a19dc413806b01da217c3fa40ed962203ec0768b0d0bea069c2fc853903a50ec658989fb180501ae21583eb014e0b6c03483b100d601cc3a386ab090a04920d3c1a717a9076e2e08a4306422d4207dc0fb0ff20c1c3c740fb962206942a080ed0bf22f543a881d281db2c4441381db161a03b407d87f90ae903ee41381db161a03b45ea81a705b601a42b684c5161e2c3445389bf034e14e42ba8429084a15f40b783e706121d243a981d711ea0b0c49940ed937e19dc16d8069014e13cc35180ed01f61aac09641db96222f5433b82db00d2076c0d38b13054e27ec55e82ab180604dc3958301102e16bc11e86c283b715040d383070f1e1fe4191816f1322177c12387250082076a2d7c58f0c421a4200dc01b0032124406c85ae881326fc27e84088faf22943eb4855929a2cba383cb0705622154288410f8212043c3834c138a16348a4e3c9c71a011bae6cc829d18251ba637485b50dd624c2491cc2f12462b42545c29d151529ae7648a6b0ad535266d08d45853a2cd211bcec90f3e3b7c3c48aa1046d350e6c28d18932f265c54b4bc5890a2f126a0c30706d534fe1d78780960312a42fd44e9960213a2517c3ef145e0fa40538475104e1a6231dc63b009d05ae583853902d534f654788d699bf209c66f4d3b88c62cb45e84bb1961e0d3c4c642ad858205bc29c81a505591dc650f8a230ee12e8e23b88d51269175e5868b810bad2cbe4df835e8de3397437849ff908a27fa4cbc99717450ede1db8b2e962f154c58b430f856211f418747d790e21f5a57bcbb11691244e0d98b0880632c1c29c8030902f2c1c0d28541102d22ae75e8bc88d272c4c2aa8c9c87232bdc4898b0d07222c3a089c1130d2622aa2ffcb0f069e17fa69ccb0d0686012269bcb1312a225823cdc7051a561e6a69ac66b103a2c2203ec07d187610f41f54b39863e16342458b389a6730cc5f3494b852e252a646c299191934b66178ad11a572dfc7384d2985621c94603495b81720edc4ad48d581661624154828c8a370a9428d88d485370adc2c4829a9a4f05ec0c387d5190518b631683a31619349608684cc9a47127c26b490790562c1c29c89069a43)) (q (ReplayFast.packedGroup 6 0x71c1d882a7157a30d41e284fd03d615f440b848d01762744145823b1005071e5898b07020a04dc3e18213161a0c1c41385a505b62c4424986770766071c23a824b00a61d820e3c6990bf2336a0dbc28106d9014e58683070a722c4c66d89f51346071c26689df16f218a4268849d0d46014c5b4413796222c1c29c8b130f86084c2db8ebd004a3aa46e18ca102aa351c6a789e10dc2230c698845117de0f7c605810503de1e5c7648edf039e1e542d5879d104e169400582db0926399c5878677137e0f6433a84f30e8e06dc1d985f9044a04dc58788a7137e2c4c3e1882713d6102400486d70946281c48c88c9057104de05d84851386132c20e81371d7a11641988c011ce2396c728830708ce092a09bcc3508c63ce45348b11160e2c4c3e188270b4a0b6c7cf86b1017612144e182470d9a3d343d88f591ed63dcc2b54105820a2c445068137059a106a09bcb130c7a12643f281368837076c58342478a72137a0edcb550c2d041658987c30cee209c2d287ed19861fac5ea810504262c1c5068b0d060e2c4424981db059a065c26788270d3211d418384b1048e1d820edc307160e14e45898ad50d3e12640b78817101613440ed8521099a106a267c3c5076e2de42538c06848f091c4c844b1904e1a6423a878e88371a7c3ff410596222c1c58985390cee209c2fe87c310761694422800b05b6124c0128b0f137e229c33a84f30e8e0ecc24285f90962106c2c68b4d0fda270c66184cb020a090a20dcb070176133c20d410599ba0412267c7f903a512c65878b130f860e8453e84b109521c82258cb0f114e2c4c258813715721852226c2b310a229ea04bcaa11a75009658885590cee209c04b8b130f8616941558737092628cc16d802516261f0c0468243095218f43e58c6e804b009458887c3092619dc29f89bf150218f43028499076626bc65686af006d00965868a57067612a425384cf0e760094013844d07120e3c2d7444d961a119c5b2402596222c3419d8bfd006e0edc012844d136100de2ac806709160b54042856d13aa00dc5f1409796261f0c1098b07162206942ac88270b4a0b6c431841f0cee13340d2855907660d3c5488a4f17b632a4225845d107a25a443b89a3012e1a6439285f9153d1d6e46887b313790c56335818d10fd0aa675e875b03423b22152cebd0b6e1e720d0c9371a562662035c1a100d505060a082a505520c5211bc7950f2e16ac11b4a8d88a207ba535c0bb090a2e6a526c48501760b545f489c305e21d1a3cbce67161e30f452646278672011c1c78467060e1e5c1b543118622189a2e9c3c50205120e0c2828688372c3c20d85d287af128c241848f17f50a4e3318292877f0d44554412d877e0f5a014c05b005204b21d7ce5d1ce20eba37dcb370df5207e40f8c76949f344c15b4419866210621c8c021003e044a0c8c18f03220e4200cc0170032044a47dcb1313f623ea526cc2f166e0922520c851112e06141434a0f9622154c24f8bda941b2c4c56a83b093c331b417749bd95fa235a355c6f70d5522ae4558a96905326f4414427f84fe0a1464d49d997de06b46a349b586da25fa4d2cb071a5e2344699499384ae066a49fc7bf0ef10a8615082e48ee7056c3b94921962627ec2aa88fa91bf2c4c36b86d51a191d46242875091771be475848b39a9e3012456c5f914051d165068a170e8921fe0c788b290bf1764428485580d206144ba421b843629023b6c3a10ab21db23dfc7c316251e8e03487a305e219ac24287508f472c4c3e1800b104e1de23a8c2d5117507be6cc81ee8de70f8c4888bee8d7b0bbc6cc81fb0c91092e2ba824b07dd1aae27e8abd141d1a863e189e08cb7307415b400b80161f0c58946499b42351230cc731016a0ac230bc88f1381184e58984990e122ee227fcb130d7213fc0f685548b770bfc39840b1816232aa2bbcc01133115c64138ab91325157e4e489170e2911b633b88548163089405842f9856e0be43984447961e0d3c68e440b95b62a341b342a3987a248a12fc8d10d9d092672d816483f72fbc4d283e283df2fbc6a441df96f219840f7855481632934527861f0c9a20a2039c485003a02c4092801700e625a20e4c1830abe326a0d3cc7b0e610666058813d0249059641c8d2c828f1cdc085411f9ec23d8c50585b514c22f0a054cf9f1d523ac47658c8b0f462a8479c846317a202a467d400b80161afa085cb131312040a07ac5f5127e1efa076c7c9010e1cc2035c1ff03f5002e03481c9001601ac5838b11034a2c3416d8485179a209c29c80ed01c603643bb872503322f6c07a83b316222c1c2428bcd01c61c945ed854b034a14e423680d9104e2754395810b0fba111c0b289d9099a2eec43b85710aee051c3a3410b960e2c440d2872b090a27545e680e30e4a2f6c2a5853908da03642cf8449023e0bfc5be8731164a2eea07acb13104e191c12b8abf1722066c24c81d303be02ec5de828681db121416d8069117501ae16d848505e222ea005cb1117120724586848516220b6c034824907a603d41d9810b00d20b6c58881c9161a092407a85f500160df4076400b801601a416d8b1103922c3412483d3081603d41d984850fd622ec5e289d506b6167c2d0844900d612dc262873104120bfc3c7410b961e346c5d880b10856112464980730ae903b61d98b1107a6) (ReplayFast.packedGroup 6 0x167c335885d0766209c24286b10e8e337c2cb85e708ea14a40008877023a1cc4104817d13ad014e1d984811752107c5f1403796262c3401b802f01760b543e1835b016216dc75e8dc3194205540298d2f05de1f147288cbf18161bd475485ab0f3a009465b8f4d1dce3e7c7b980c705e20dd45878e6707b222d46178ec91dbe2a842318bd1152e0cc46008e711cb61af42288d46818f2c4c012802f161a3dcc5888f9f006e02ec16a87c306b602c42db8ebd1b8632840aa80531a5e0bbc3e28e51197e302c37a8ea90b561e7465b8f4d1dce20746a384510d7a396c1248ec91dbe2a842318bd1152e0cc403983d9180239c47338bfd00f618d43984073961e019c5c48485088e1834224807280a72c34588802516261f0c01b805307b200bc1ad8f7305aa02ec7288ee71942370c7cf80b1018e0bc46a38485179e2fa42db8ea90106399c588853911860b5405d8cb71e9a1f0c0aa8ebd1a9e278465f87c518161e6445a85ab185e1e747648edf1542118c5e88a97066230047388e5b03de06b45478a5b0f5615ac7b58f5914d205bc0ad857d111e3ce44e08abd1a0a1b2c04585a8818f00945898b0d006e00bc05d82d50f860d6c05883b30b6e3aa47cf80831cce2c44413805307b23dcc4618485196e39447a68ee7194205546e18ebd1a8e353c4f08cbf0f8a302c3cc88b50b5630bc3ce8ec91dbe2a842318bd1152e0cc46008e711cb607bc0d68a8f1852296c3d5856b1ed63d645348f3907622af4682871b05160ada058c5f50f86209c55f89f7012b042c24c8941177a120a017cb0d005e0c543358dc3006e32840aa8d3105de1f147288cbf18161bd45888b0711862c4c3e180251dce209c2ed8b890ef21fec7cf884d023e351c22881ef1cb620e43cd82a51ee6396c3358b11034a3d343e188271d7a121435880bb0e8e191c75485b7076609247648edf1542118c3d58bd10ad62a5c7b583311eb229a479c8abd1a0a107459f87f9021217945ee402f804a370c01b8ca102aa34c417787c51ca232fc60586f516222c1c4618b0d1e9a2c4c7738ebd1f3e014c1ec80831cce22d43828095161a2c443e18b070a72014c1ec8ca102aa34c417787c51ca232fc60586f50106399c45a87051f3e0b5405d8485196e06944618d991e9a3b9c75e8abf186e174c12b84991a8e1a345de8f7308a21c6c0f78e5b054a39c460082a91542118c5e88a97179225fc1b68ccb151e031c01740959d5216dc617879d1d923b7c55084631ee62f4454b8331180239c472d81ef08a2351a041cb110a720b5424281a50ab2019c5fe8bcd01c61c943904053961e025403d40379626209c01b866b0bf900de0128485161a020c2fa8b130e123e7c0298ad51ca21f0c7738ca102aa370c5888b890b42167c1ad8a0d1ee6351c79c8d4f13c200dc178866f132a14a424c824304c2089c2e4873d0fe229e45388ab3016200dc1788bfc81632c3c73383d9122e02c43e18753097a207c4228326816334bc0588d5b0c1e1d34422804c806f370c7288ca102aa1b6c04180251622351c6a789e10dc21e341fb8a0d1e722c347b9859f0b4232dc7cf80530b6e3aa47a68ee71d7a04145898b110f8620741d988270ab22dbc1428036820b2c3c73383d90f3216ac3ce8789020a34bc22880b103f633443d983df0d9a302c31041059622056c4478b5514d62702058c5b71d7a3aa40aa86db0dc21e341fb87990b561e743c48cb71e9a11440fd83df181602c2041cb13104e020c33585fc81073dcc65b8dc31ca232840aa86db1a620bbc370878d07ee2c1c4618f9f00a616dc7548b0d1e9a00947738b111d7a16842cf8a0d1a8e3ce42288bef07be302c37a85ab0f3a1e240418b0f1cce0f64058c8b5185e3b2476f8aa114d22f447ac8a970f720cc42b58c011ed639c47b085171cb62e345e9408396222e245838635176a129c3988bfc80a72c345898c371325009633b8827004a2c4c3e185a50426014c15589df054e160455c8ab3161e071c58887c30926020a029cb130f86084c0128b07104e16940058053014e190c09b8b130f86209c2d2800b17aa00945878677137e229c0588197050608940f583b1186a20a45678ac90a9e04120f5c0b1059a106c588413783d604dc15341eb960e2c4422d8cd50835020e58683070a6e0ecc1a1846713ea2fb41c085270105071e33b853f137e2a042fa88a7014e08944c58624826f269c5868307161e116c233898b04fa0d9c5bc82e11356128a082c61514fa02ec1eb40b18cee2c4c3e189bf07662c1c41385a505b62f545888493020a0ec41538c35159e13f405881ed01761214635841d082e23fc19085930742071a082cf3900a60ecc053810516261f0c10984671321041658987c3042616dc75e80251d52370c65081551a8e353c4f086e1160e230c698845117de0f7c605810503de1e5c7648edf161e0f647338e511cb639c4600833108b229a40e787950b561e7420280530c862c4429c8d9909263e7c33b8f73006618047a68f411eb210d43dc87850ad625fc7b585b5072e2a3c23f8136838f1b746704137996e0db2029cb130f86041441385a505b62f5433b8137038e065c34c805313460a9a029c47516261f0c58884930cee0ecc58987c304262c341838b071622268c5bc8a2f00a61d820e3c137161a041458987c3104e2f541098b110cee))))) (q (q (q (ReplayFast.packedGroup 6 0x306c0308b1300f21f0c5bc83b50fc5004e5258d2f11ae004c5f783df181600ac7648edf080a1eac2b58f6b1eb229a422c833117ca396c0f7824305b2314a041ccb71a22353c6a340798f86084a03acb1300ea27ec3e18abd025a30d40058b11160e06940b589b880eb2c440058b07034a14440ad80a516aa33e41db80d50c5501ce4d682aa805739445868b0f1cce0f6461840259cb62f92009ccb71866351a005c025162619ac00987c316222074047882700f22c4c3e1835b004a19ac041818700e62c4440e80130bfa217416d84e7124a00ac426800b032a337c07a86af13a62c442a9858d0b42060c33587c3103a0ecc24f80330a6a082447e8575161e01d428585050642150c53e8a3911bd023e0458b0c81072c440098b130f860094335881d011e009403c8b13009e2c4400987c30cd6217416d858d0b422074492884d0ff60d6c1d985f5006614dc29d85350ae2082447e8b0f114a22342af84991a1a2464041408f961a022e29b8032810729f45764079960e283c009407388ea119c07a8b0c805f0b54544402980b603b4014402580e60bc45888025005e0d0c67b402f802600bc03982f11622127c2ff848500f22c342fa8b130ce619bc24c80130f862c4456a87090486210439e89951212089c62d8ab908ea1dbc2b18b15122e00cc0d9804d103e211468640798b1a060c2d082d501762e745f48079128a142c05f83b3164e316c3c18141011e11841e683cf11b61372039cb1300261f0c588881d006614d401bc3b3090a154c0c185a1017633643c1402f8026283c5834013806e004c58987c3104e0094588802f06860ecc2338c9100e6207429b89f5060e14dc3bc846707660d0c3588cf7125216842cf811d014e21dc4b4820902ee275a039c025005e00dc588834319ee0384071859f0b423e7c2428dc30026394c65081550db62c4c3e188270766119c6488d471a9e2784370878d07ee1de416d8777103a16dc7548ee71d7a14dc66d89f500e61c9404189ed1ee6295c2a58e67011628342be8818811732fc60586f50b561e7404a81cb064a07140e5808b13f60c8a045c0bb0e7a2ef438d8b3f083a0adc0c9808b02ee0a7a041cb11004a00bc1a1803716261f0c41383b308ce32443bc82db103a01cc0098f9f196e370c7298ca102aa1b6c6a38d4f13c21b843c683f70b6e3aa47a68ee71d7a2c1c69880c71186114407f8d99197e07bc5ca80830f2a396c1248e670b5639c4764879d020a3b7c1988aa1152e118c7b98bd0812b366465b85b71d52394c7a68ebd1a5e114435e8e5b049239c476482311dbe025a01bc827006e004c58886470206336c4ac8548806f2c4c55f87c3006e0d6c4c982d5017604dc3378094806f00bc5888537090a174c5898abf0f862c1c0d2816f0fce02ec01b814705e219cc33784990b42167c3468bbd0e361074095842f056e07641198926828f004c5888cdb0bf22974081413796261f0c1ad8146820b32dc1d781b7180100de58987c3104e2b543468a07140a040c4c9899505da065c4ac884a80272c4c3d1802f00261f0c33588270ef200dc16d81a706b60414183846707661f0c5888d350ab216842cf83d50f1d041658781050d621b0409b8596834f00bc588802516261e8c00987c30cd6209c3bc803705b634d4583808308ce0ecc16d83430d621b0467b890b01c204743a3859f0e4a1cac43b85570f1605f40d38542826f231c25140b182aa353c4f081ad0de61922041c3070686189c20f8053070232a439c40378f862c4469a866b104e191c55f89cd186e174c0ca884b0e5e2e443548b070a6e232c45e86af03a6126425181ff04062ef424080370d1d004e650815516261f0c4138025162200bc1a180b10766119c6488d471a9e278440e859f0b4212146158b870416038407186fd1f3e16dc7548cb70f463d347738dc31d7a14dc18380730e4a0f64041835b13da3dcc52b83a10a96399c0098b11104e0094017834301622c4c3e1848518561bf407080e30e4a14dc04189ed0a960ecc2338c91103a295c7b983071942055436d8d471a9e2784370878d0b3e16847cf85b71d5232dc7a68ee71b863af45068f390f1e109c214842b1842235c4ec83df181610441918d2f17a608dc52d83970c862932009cd99197e1f1405d8c0b0f3216ac3ce801304f2041409b80bb16220d0c2cf85a1104e1f0c2428c2b0dfa119c1d9875306462af468283b10f1e0f5c5648193000e246a09bcd2f08a21af43cb8ec91dbe2a842318bd1152e0cc41d781371ec23d8c531851f171a042209bc2371e722af468283b10e2629dc1eb8ac90cb2088c48d40138026150c44680f482132e941b64105914a22e407a4083804a00bc2428b11068602c461580e101c61c942338ca102aa351c6a789e10dc2167c2d08f9f0b6e3aa465b8f4d1dce370c75e8b071a62073c461845117de0f7c60580c71b3207bc04187951cce1e5c2d58ec90f3a3b7c55084631ee62f6c5e8854b152e0cc41d7836d199a146c66540c7804a2c440178343160e121461580e101c61c945068322816300bc5898c37016230dc4c98b1281630b5405d80b116222c1c0d28647104e293405d85d3186e2afc24287c30a6e095c24c868d177a1c6c20e803705e2316c095835d0fea074a01bc647104e2e44265402f806e2c3458987c3005e2c4469a8b890b42) (q (ReplayFast.packedGroup 6 0x236412b42438aaa1f3412183ed0cde07f43278afe87e716dc2be8c4116e61ed411382e9042611947b588d9072e3d0467985cf15310fb62aa8657048508de72d88951ce22a846008bf5046d0f8e0bd87cf04850f5e233831087a70c24053896b07d10f460c38a84879f32643aa43cd856e1334671429999fa0a621decaef066d01be338806e856b30bc491839100320ad459a43b7808e042a11bc79f15321e2411b43b5860e119c4b68bac875f0a741f942cf859e3ac21d5c58f0d190e7e30f85c0872b250c64a436d8fb61a3211bcf41046d0a667b083970966094614c825086bb15f429b88c08693127c2be8451035a34bc5478c290a7213a21a3cb0d10fa29dc400433193f60232130ca150e7908de11b823b84760982195ce67161e1bec1e843298d9e156a192c57d18f2262a188c3bd0bbd09f6754827d06210336066880486231e5c2d580499d7a16dc02442eb965211f2173c30512cd09763cf8c010f120972047c97f011d04c6242813084bb1eac758822717f20972170c86d0ec90b3e1d7802480931e74024425d85d22a8412e42799ca23af458780251cb605ac3cd82a9046609e212bc22704ad03fe6ac8d5b042e235c10880fe857f082465a84cc854f0a9c177429f81fe0ada149cbe71a7a33ba0b5c93702d60682142c7050f3605ae1ec83aa81ff10ec21f8b1c811f1e1412340438086002c1498939020501263c4828480870a4c00580430f7e2c02021c08f160e010c58881a50a72156439040438526023c5838b0f00922c440d2816b0a72002c44889e3162625343e18b7908d61c8469c876d123a010c44d4049868e229c024408f8526002c58987c316022c4407f8559011e209458987c305260a0434187210a6a217422b85a105b602941ea895e81ff002c5898ad30526023c4a68b0f08d6224412986b90caa253c1d9829e811f2c4c149800b01fe023c4a687c316f22c34183847316222c0429b834314120284486408f811e0b54033848b0176291a15cc4b706aa2632047c29316261f0c51982d5161e229c00589e316222c04175894d11221ae405d89df0d0a2acc1e9835f10ba26cc229845b18a2291c1d08a830f1601a46408b1f0946088c46287590e1e1f84325808e855b16dc155c79f17f209e6202827884c3089c130425784ae0ba2153c9110e010a8e17f83f085432204159429f814a10b42ba42939622311a145cf63015109765b9825c850b225413c42818cd22eca13ece67161e1e6459b86f484f31eac550822716e60986174825d9ed6095e2328212849725944b587f0848f3b6c21a423b8a121ec211bc5091eb508ce76487a084631b6c3c642279f3e11c2109cf9f0b3907f6053832a83f7153458441c39a1a2c4a078c1c301e107b6407885e8337066c58941eb9a162c4a0e7cd151625054e5dc8b12829b054c0a640f581ea2c2a0e5c9ff161507260078a6a8117022c58841c78abe2c320e2c15103f506de0e48b0882bb057419441b3872a0e620d3c0211a25065e6938b0a802719cc009419586222c3a0c3c22b12b504d609a86c6828f05d44a3414182f61d9a09bc2a30f2d04d617783e28267080415f82cf02920a82096c995089904762d5879e821715146a0410588ea11bc12e4025961a394401240ff80162c4c3e18abd1a3e2aaa07ac84d0ef103b658789f10a85035658789f10ed5031e5898ad71949025e1c48c64812b1a0c421885c811f2c3c4f188a716d9020e58385f310c901e667286e50dd101d65868307069101ce0738546806f250c3dd401b80b607f2009c74314f5002e01b801300162c4400d80d9090a1e92009cb07141e004a01bc00b00f22d0c03a88251622004c58987c3001601cc5d98669006614d401b407388d60ecc586849f0b1a154c6308c1b01060b5405d85ff0b4203642428c45184a01a4286898102521e0c03988a70b3e04d42148b790326082446d84db05ce0e7c18489a10ed501e603a80131622127c2a98b13001601e429b8abf104a1f0c237834313da1bf41a589de80f301d45888059161a002c589808f002602ec16a81830b1a306c2e9848500f2018440a829281070ecc4dc4075960e283c009c07500262d0c005401381062c4c0098c5d0e861d040854083801625bc03ac0130cd6002c2358b1107663094588859f0b420ecc58987c300ea217400987fb19d2020c5878009161a0bac22982ab13d6229c4ef89db0c062acc1938b1f17fe221c4468cdd0946013c31d82090d6e21543ef82cb0fc21f6452c87ad0add020e588800b0026020c03a8b13002631743e18ce90cd20254588855900160ecc2d0859f07aa02944af40838d06020a04ac075161a004c5898b1100b2023e58788a304ae013a03ac07516220ecc005846b1849020e1788cbc80eb2c440058b13160e01d40d2816b055a02946784079817604cc02d80d9090a04ba03ac7c30425004e588800b0026036424287a4802701d405d82d5162601e4009800b16261f0c1098b4280f31f0c51986ab186a1c4c153895712aa290200dcb1301760b543e18a330d5630d44fd82a707da061414340138b6e3af40058c61161e2c341ec8e671b86394465b8d110db62c4c0418c050dc21e341fb8799162201e475485ab0f3a3e7c03a8f731e721f0c51980bb1e9a306c06c8485003611ac1d980610262296c0398b7900262c4400580bb0036) (ReplayFast.packedGroup 6 0x13e419e405d9ca232840aa8d85086a036c69782ef116e1e4c6c68b0d16122c2c5838f73105617d42be8ea91e9a3ce424283b300ba2c1c2be8b09161600d40e982f10ce619bc0ad81c9111e2fa430b872500020bfc42882b308ee17340a08bcb02e232ba02ecb9505aa02ec0ad81c9111e1dcc37a84650c2e1c942d5802b05fe1dd4590847703b201744e181d683b315f452d82b702ee0a1c20983fb00920fa463c8ee683af0bc43de41d396122c2c3e683b3090a2c1c4158b0d0bea15f416a881d171202ec0ad81c9111e0ac439282ff164211dc3de89c3056e05b44578caf0a4631f20d5cb0d160e17d41d341018c460f3201ac101161200d4587805f06de2c420cacee7022504d65888c69011504065878035084600d42858b0f16122c4424f81008243165c36c8a94822704dc11b40e78a6e304a01acb0f161200d4089822f161e00d45848135067232a458581130e66039c09085730af22c440ca8b0f09020ce42a2816f034a1f442d088f503b21fdc49a87f50082168c1c180b303ba078c18b8cc68243039c5848035032a2c3c09a81130c4605bc12a822b04522c440d287d113e6194a073cb09161e00d409a8545067232a42388b0b0cd6039c0ca81131622061c41b84a5024201442388b0b0cd6044c4e68b0f1622039c09a818703a504862ac85a1034a0aec16182c509020ce411686630756206c0328041191e2a7c20f865b040a115460a4113961200d458781210269039e5848b0f006a06ac117813516122c3c5898035067232a40d5816f15a624f4683868d045a044c2a281d704aa188c073859f162108ce6508155054e351a117cb11030e205a0ebc035162604d45848b0f067232a458584710cd606ac569868d08b22c442a2830708ce258c4b68d2108360f22073c30301ce13420d5cb09161e04d4090803481cf2c3c19c8021003e144c28c80e708f2121c58e41218672119c1db85450afa05bc18384d11622156421f859f00ca01040d5810b08aa0e341c5838900ee0fbc32d812105ad04d65878b07030e04d20dfcba50dd5061e3e88b10826b2c3c01a8ca102aa361406d8d2f05de22dc21a8d8d026a2e542088af11b32368414e8b0708e23d347348f391d520c1c2d58b0b1b8619ac4158b351a8e04dc22881871d7a069c2db84770466225446b84050dd6247c7588ec50afa262c053830706722c447b9853712521b441f94187806a0c1c23383110afa2c24588815b060e2c3c2408333150a0ffc0328b4e826b2c1c5898b8508e103c66c28d2f026a03ae14e8b34806b2c4c5848b0f161603ac5888187069e32a4238866b0fa2069458689cd01e22c2458780eb1622061c1a787d102de14e40d2855917b62b4c49e892f04a2019c24480d105aa00d432d40f183a603c411682c50756176c0294187962203ac58787d1160d044e14a8b9881d73aa465081551b0a10d47288b09161e370c1fb80db030e34c417788b718162bc42d58e69116a363412b8b110ab22f6c1a785a10b3e15f40b78869034a14e47b98471161619ac5868f3909020ecc01a829d01e20b143f480eb1b32368415a8b351cb639c40898b11161215645ed84a7069e069429c816f0afa26fc22e83d1153e01942fc81bf15f608b422641139dce044c1168663045e176c03284c507aa06fc1f58449153d07465698b0316ce1f5408341b3876615f46538735056d061e65081551b0a10d47288b09161e370c1fb8257162215f40b788691ee611c4585866b1d522c347348f3901b620446a38d9917e60a9c14e8c0b1b1a2bc445a8da10b560ad459a8e5b1ce220ac587834f034a15640b7857d0902061c11686630bb60194262860d03821102089c16f0afa3d341288299055a3ac46008e7d0722044c15781b30fea2faa078c15b0afa05bc43481a50a722c3c2ac824f03ae074422089c106aa03c46384257960e2c2c41584710cd6394465081551b0a10d406d8d2f05de22dc3c98d8d161a15f47548e69161e2c2479c8b111ee6156431a8dc31022302c6cc8af1116a0a746d085ab166a0ad472d8e7109020d3c0c3822d16e2198c2ed881d00ca284c19e80850c1a1754137839b01460f342cb41878b3e16842db879f1e9a2c3c12b834f02b618d42be845d089631e40c383d1129625a4634805684af3b9c3c4809d06363af402488951ec23d8c550852114ca2dcc62782571802106204ec15b0c6a15f4032805f13820f4404e8449129625a218dcb0f069e12042ac8b4b0636105420981b310c100d6587805f006a168a0e9cb0f161216841a78481034a14e40b7857d0b3e069c12887f503a617e457d83990709041e4f3894d020d11de2be80a308560ecc1f4439b939a11d467942af82260e6c1578b9888e722e434c43af9b0a2cc41d740e7856e039c2b243218642104c43a40e7961e11dc15b80e7070511c65848b0f1622056c447846583922a120fdc46901ee07ea226c427139d08fe2498a5681d7188c11f80ea80a32c342a2816f060e15f4233832319aa11342688b9700a21c9222cc93d158d1136586832319aa2b74392443f860e119c19183110e490ed64b183b488772eac586443581b608c2217cb0d0afa0c1c56d8a09115e3022213c2c51056075a1dbc38f076d106e2f588bd10de159a1f6cea91e720ab47b18a650a4210e43cf87891e722fe43c38aa115322dcc7a082578f6a))) (q (ReplayFast.packedGroup 6 0x20ac2fa84851b8600a44fb88a310a20b540ad80f105e219cc2b3819b093224b405d8be9179e0eac1b9812b0d16131c14340f185da0432014cca102aa361406d8d2f05de22dc60586ef090a3b9c00883430a6e2c1c4158cb716123ce42be830708ce33dc1d9898b0ffe316c18880e30b42167c212820905aa1ef439288191336090461481431386059c12282e501e2100c542802880df2c1c415832500de19dc45185ed021b078c58340f39b0a366414e81d8816f119c23e845e8067328405b40298b8e09f2008cb1300222c245078b09002200a45858b070cd620ac2fe802e80532c4458980111612283c5868b0b00522c2458385f5139a20ac3088011005e1f340198b0b161200440178035161a00a458385f5139a20ac308853b09ea21440798673033500ce019881d0ce6066a05bc0f1151e05fa014cb1300222c245078171076600442428b3b16162c2401787cd0b6e021c75e8e51194205546c2843501b634bc17788b70f263aa465b850f006a2c341ec8f391ee6370c60586f50b56351c1a4817f005206bc2498c690e620b5477380b702260dd47334029996e05c41d98011090a2cec5848dc319422c1c0178b0b1056351c1a4817f1d5239440aa8d85086a036c69782ef116e1e4c60586f50b563dcc3e685b7010e3af42a9849f0a1e00d458683d91e721c8429a8b89023200a42be849f161a12142948b150612043429a852f0b420ecc583882b046e19dc0a240298052399c33b819480530ecc2fa82d5005105fe6c28ca11a5e0bbc6c68b071a32063c0ee41198b4212141d985530e62082c0bf87c919b204643c14171961200440b881b1010e185a119c91305aa2c1c0d8882b0bea15f42a9849f103a0bb411681830c2e2bdc17f889d079d05c61d98011161200bc585824f0cde2c3401a846d046611ec0088b090aa62c1c5c484ef093e1c842cf85a1160e20ac2fa857d093e12142948b15061211dc1b284d502e2092c574418f831e1d6a127cb0b160e2c2416a8b0d006a08cc0088553093e1c845c4882b0bea00a62be849f090a14a40148b150d320c2469283d28497096469b41458bea0b5409386990d3632cc1e98143028a0a7a11bc4a10912154c5868b0709de20ac2fa857d093e0ecc294831f08f62c5463183090e2a11dc08688a506ca13540b8816715d20b6433783bf0d3213341e9423396162c1c4158b0d0bea15f40088b090aa6127c0708455089208cc489852518d20bfc03b86df079e060c44e423396162c1c1788737161220ac008802f0f9a0bb43a1855503d6126422484550b3e16842a9802f010e195c39881fd02fe33642ba421b9a5e32844d2832883bb36146508d2f05de363458380f104be34620ecc29316d504be423866b0e6e1022018c95719e9004658883b300222c4c5858b0d006a3dcc01888a319a6075c58380bb090a2c24585866b02b60b544478b5503b61cc4501806116ae17e409783e10db22d1c57f41d78cd620ac4238b050ace18fa018cb89017612140088b09161619ac0ad82d5161a223c018816f034a14e45aa81db0e62280c03085290bf204bc36c86a703b21a6a018c031053a370c6cc8d851612004458982331b1a368459a8ca102aa036c5f98c0b1ca23aa412485b70afa10d43c986f51cb620e43cd8b89161619ac01a800902b63d345868f39160e34bc41588470e6e351c20484511dce077436886d50db2047c54a82ab0eb6075a0eec82b0bea121433585970f7a16ec29441d9814e0b1457f41d79d621bac3c0405d92263162018cb111ee62c4c5848b0b0f9a0044421866b0b421de440e8b85058a2c1c206816f0a7200c4213805d036615f42668c3b08820a6a02ec0110cd62c4c3e688430ef20b145c28b09103a2c1c0b78031194205546c284351ca2370c1fb80db046622dc60586f5118634c46c68f4d161a00d479c8cd30b2a075c399805d1dce066c73384a91a8e22a445a878b08a228ac68c827880232c4c5888b0902b6004458381c903b501a62ac834f0c32129458c405d927a2b4c448837d02de2c343e6873303362b042be8823095222a455b8ab10f161f042698bc706122d1424b854f13de1942008cb0902b60b54586803500ba228c58585f5105627dc03481d9002200d45868b09161617d441589f71146077458585e70ace0b340ed4011890a02ec0e48373046e0042034cb0916162c342fa805d105627dc01a815b05aa228c0ec824f006a2c3402e8b0b0bea20ac4fb88a303ba2c245858b0d006a017445185f5105627dc569889110a227345828b8100d21f4c2b38909059a004c17a8c27059615f4447861704961c9417f88e904360f3a034cb0d0b6624b4454801300d21d42127c485017607241b9823703c500460ad81c906e6121458585f5105627dc16a8b050c6e07542f38607014e21642b389091886004400989c10e4a01a431880f913a908de1788673173a159c24c83ab00da08be14381770b51078e0ad81c906e602ec2428b0b0bea20ac4fb885105aa2c1431b81d5014e21644e18c43002227043928631056e066431f806910b6159a0eec6730ace24b20eccb0d0bea20ac4fb88a30f9a066c2d988a9002601a43a840f3939a14ec58a821d0cf221e407941d78f9a2b5402c834f160e32a4346405d961201745aa815b0392185a0e9c2d5034a1564659865b00420c1457284d30283) (q (ReplayFast.packedGroup 6 0x1f342428a77105617d45c4859f0e7a01c404340339e9a06fc596802500662e1465b4087903a021c5118119015714a42b4408396123b9c6cc8873053a36847a68b350c3a00947b981dc8077351c6508d2f08a212140708ebd02aa2c2415386e1046239446e183f71616002c6c288b718161bd41a38ea90b5616dc3ce8d8d161a20ac2fa8b13069e156403380ab0f9a01c401d89fb15aa043404189d313921de4411881d108a1a542cd40ab890a0ecc2db8ea91612002c6c28ebd1dce39445868d9910e60b5414e81a71b423d3442c861d166a3dcc72d8249112a2a8423181bf165a1e443758cd111a21ecc46b826b05be23dc4494083961a29dc2fa85690d362e042eb887b11ee23bc1658a49142e020a038c82b161a17d4178866f0ce614a4055403b970a167c1a784851612019c2a883b316760c7c2d087cd0ab220ac3bc82d5103a2dbc0c085e5010a01c408d803b0b0a13c41c98b9f163a1cc4060812681c32c4c5858b0d03222c3c3eb80e10dee265410a40eb932a2c342fa884703f903860c88b0f07662c246a38dc316262c2c43982d5017616847a689fb15a6224407581a501c22c4c5868b0f0fae0d1c5848a77105617d433588470ace07f40bd87410e1628b43bf82070d7e2c3c3eb8851108e03b411b889681c32c4c56980bb076603840ad877303920ac439287fd0f160c82075cb0b161e2c347b983471d5232840aa82a70dc208c472883f71cce0f643cc85ab019a302c01581130c3a366453b8ee71a5e057422884e11b0a36346d080eb004a3ac40958aa108c606fc09a897f0dd635646ad8cd1042e08440d9846908c22be45718b1c83232c2c11d8190848b17640284063961231a4033855905aa01ec15c8b8500c506465848b0b00ce2c3443985a1032209144398b1315a627ec58580f1046509162cf831a83fb27c458982b30aaa195444081fd0e7e26142c0842d07a60fac23a8568848304ac0898aa108c618740df423b96261bdc4fd8d37132a085211bc3a10c35064658482d5034a2c4c56989fb069e15640338ba90bca057c53381c1037a06142df8a3f032203441d8862e83232c4c56989fb0fae24144ca80f103210576589815d12a223ea119cb0d0fae27ec53b882b0bea2ba438589950322242448288eb0e8a1a92028c9c51056014410a421b96120b54447807b1351085658987cd138a179a101cd3513c90576396815d124107de12381be83eb2c3453b88710d91079e5ec83f483c70eec47941dd965a06fa0ecc8ab03af2a8423181bf983208ea08acccb151e30a408a8ad880f301e414185f1050617e42da86cd0c86080c616869c837733446678bae836b30bc12e419f8f6e1fcc38e830a832f29f43264195862a22120c8c85110b60aca0c7c3530e12061e42882b312122baa0bfcb0f19423ac47598ea912fe0d1c5b58d310ab505c648a84970cce2a1a0b3c66b1845059675e85b706250516178866d17f9050e0058b0882832c2416a806702be050209ac78719d904ae2db8bf8822716dc3cf411182d2067a086ca53174d017e02f8b0881c303840fa405f8406017c0fb40f3960e20ac58689bf14ee17d4260888281572c345838a770ad2140c4388ae880bb2c245868b0714ee28745d8866912fa08740f381bb171501462608994803f005c00f884916c22eda024c90b007100a60148b12806b2dac07980050435001e2e38007126100a65848029006a283c58340359612043400880291616163456681831622022c02e813480532c4401a801100520d0c028403580222c447b980291ca632840aa8d85086a036c0888bf30f260a746cc80ab1e9a043401a8b071a5e061c1778e671b1a2e546d086f5116a2c2c6e1866b10562cd46a386071cb60a142288e71025605ac0378ee7009101be4dd8113072901262f783430a6e3ce44fa806f076a1b3402484a908b104ae6c28c011a7e0e440c881be82272c2c33587d50d521de2088c0ab005200445888b0b0e6612a403740ab9622004405c8029161214dc4fa8cdb00de1c9401180b90e4a06c429b83070afa0e040b6817709a202ac29381f68037005c00d410d9622043458484a5094e072430b410d96220044014806f868614dc233842e80532c4408684a5005200d4584801100de2c2c0ad8cd306860f1a086c01106460432037cb090022043458883430a8a05bc21f857d060e119c02084d1021604442d0806e821b32840aa8d8501b634bc17788b71b1a2c1c0148b110b42167c6e18b850dde302c6cc8d47053a36842288b350f2a00a4585866b0e6e2e1401a812f1dce370c08688a303ad043601a8029108e20ac3358b0900223dcc2fa8f391b0a3aa42be830708ce0ecc2d587ff131633cc18887bd01fe029c36886d30dd615842da8e5d119a22e40b281b51e9a01241e1810c81730c1c1eb405d80ba02e41158cc4821b159c15040e79146075a037c1a50a8a05bc21f857d0b3e01043ff87f907ba064a014cb1116120044014890b03b500a65888b09002200a424f8b0b160e00d403780e7068614dc2a989ed032e20ac01782ed0ce6066a073cb07093e0d0c29b855313da0b5441585f50afa0c1c233884f1336321c26d83cf0622022c09a82330b42167c1dd880905e201dc65d84eb08f6039c120824506ba08543be82e481e31f544a9873a80532c240088b07006a2c2c7b98f4d00de) (ReplayFast.packedGroup 6 0x11440f7802501523d847b185c7090a2fa41fe8bca80f300cc0088b0b1612002c58980bd06a62c3407a8ad301563aa43d18f4d000606944618ca102aa351c15386e1046201a458783d91cce1f0c4138f391dce39447b980f71a6211445f783df0f26020c3cc802b0b561de46e18421039620ec65b8111161a2c3c585801100161e8c07b8b1311221f0c7b08f6314162984326807915722b0455589791452150a088c2ad1d6200945e98a8f185215f40b7853916121fac0ed82cd03462b942e140f796260d4c3098175031d02f65868b0b00660044584800b162603d456980ab1d523d3400188c3194205546a382a70dc208c40348b0f07b2399c79c8ee71ca2366406687930f3216ac2d0859f1b86302c45a802b1ee602f45868b0b162600cc00887c31612002c3d18069161e2244001835b0e6e054c2aa84a909321e2c44489830a8502f6698845117de07bc6d08025017a3ac465b82ad1ec2145c1f68b8d136903d65848a0f00072c2401980111616002c58987c3160e000c1ad80d50cde184a06acb130f860d6c00583530c25032e0b880d48007351c6508d2f08a22c1c0aa8b09054e1b84118803300222c2c0058b0d00d22c3c1ec8e671e723b9c5898e511b3203343c9879901ea32dc0e28b951b4222d43828dc31a8a396c01281a100062c2443940039e9a2b4c7b98ca51d523ac41568d47194234bc2288b0902aa0a9c066803300222c1c07a8cb7038a2e540348ea900562c2c5878b0d1ee63d341ec8e671ca21b8411887930f3222d43828d9900163b9c7b08f630196147c5328a63004a000c3678ba51d621bb41f6897f1b862daa065cd2f160e32847b08f630a3e299453186cf174a032a07acb07006600445858b0900162c4c3e1866b009d02f65848b1300660044585800b161a0c5433580690f86209c79c8ee71ca2370c07a87fb1a8a396c01281a1141e3d34569811f01563dcc7548eb10559015602a83bc80d30d3c5898b0b006600443e18b0d161201ec005855905aa019c05e853903e62ea40d28c9b176a17945698185095212940a0815f147e2aac33088410e6232241348ab9156611d403487310f86209c33580f5184623e40538283181e22b2034c06903a606e454f40bd961a2c2c019801116122c1c05e800b16261f0c335804e817b02741788bfc813b2c4c3e1835b1612019c16a8559001601ec244834f104e24fc5b7873702ee054c2aa84a9093218f44448747017a1aec32e89c308aa0be2027cb130b221cdc0278a11140a054a019cb13161603dc0198ad5076100ce04e8ebd0b6e2c3408d8b0f07b2399c7288ca102aa00cc69882ef0dc208c46c288b70f261e645838b0b1612370c60588b50e0a1e744618111162603dc56a89fb1b1a1f347738d4708a2346472d8025055204843468b2c824318747a68f7303ad046e58980f715aa27ec58587cd0d1a00cc5858b07069e167c58980f702222b544fd83b30f9a168430480c0822300cc5838a0f1611043655a8a73106103de58580f7013a002c58440f79ca232840aa80331a620bbc3708231197e1e4c6cc809d160e3b9c6c2829d1b1a2e546d086f51b862cd472d88390f360a9407b802516120aa446188731542118c086897f0dd611446a3410d8c3a3d344558f73037d03de2d08033160e02741a78b09175201ec0d2855905aa0ecc61c89fd0bca16241d98485175e30ec18b8c8881d305dc088409d961602745068b131616027464e8033160e25ec56b87cd0b3e16845c480e913f6182458987cd13f62aac64e893d078a2b5c060888f161e28543528a430b9a1e2c3f585f7048503a60198b071616027464e83c517122c242a981a50306058c47680e9111e27a455682b1173e188a04ecca102aa00cc69882ef0dc208c47288dc307ee32fc60586f5161604340318ea90b562c4c56983b1053a36646c28d8d1b422cd412481131cb618747a68b071dce2c345848d47034a230c22886eb0f223ac40958aa108c63dcc0df81350a7205bc47a897f16120b540ad8539034a0ecc2cf85a11712156431a809d0a5a079464485dd096a03dc0fd87f919820532086c033160e283c58440e98176163462b40e1826a0902060cb0900ce12242ac81a517520b5464685dd04fe299c4c6865b040208140c2826301d21d8c2e083ef08c2307a055cb13127a2b0a041cdc31815018e5898ad313f62aec49e892a80672c2c0198b09161a2c4c0418b0f15260c5c240888f00c5020e5878b0915260c5c03384810ab20d3c16a888f00f6079442c8c690e620dfc01dc4470a520482019cca102aa2c246a382a70dc208c47288dc307ee2c2c070800b1b0a22dc60586f51b1a3af45868a77105617d47738b13068e3aa42db85ab0f3a121401d802b112a2a8423180830f9a02ac5848a0f006502ae4fd8ad517121cf40608a2305e202aa060cb1315aa27ec13087790fd6170201dcb0900662c2c070800b1612019c2ac81a505aa069c5d4872b0bba07040de8b628067038475e8ca102aa2c246a382a70dc208c47288dc307ee2c2c0058d85116e302c37a83471d5216ac2db879d1b1a3b9c5898d2f08a200ec01588951542118c0418f730c3a00cc5898b0b1b86038475e8b09001632840aa8d47054e36146c6834700763b9c2db86e1116e302c754802b112a2a841188e5107ee1bd42d5879d08c6020c56a89fb161a)))) (q (q (ReplayFast.packedGroup 6 0x10d4728802900762c446e183f701b62fcc60586f50b561e7414e800304563664242861d1e9a3b9c5848d4700ce0b541538d8d1b422cd472d8249112a3dcc0eb8b2d0f02014c58485590766334466781bb17c60c5c13883a480a71bac2288d2f034a0146533827100a501365848559045609dc13a84450f4e0ddc634826c80772c4401d801b161e2ce201dc01b090a0ecc59d803116162c2400d8b13000608b40148c5f005e2b5439e8b0d090a2e242cf8b0700e217d44158a77010d006e0018029045a0da4585803b161a2c3c58980290fae006c001822d009a27ec4e28aab155e287c5118a150b9a1a942d889950d26242453e88230bd619343a4404d9612283c586803b161e2c2c58980290fae006c58385f514ee014201dc01b00062c24033803b162215640d2826c80772c4c01489fb00362c2c001822d161a2c1c2fa8a770489006e0018029045a2264584807d1186000c7b98dc3194205546c280db17e6302c14e8d991a8e0a9c6c68da1166a394472d883900762c3c012816b086a0fdc37a879b16263b9c5858029045a3aa475889fb15a60134588822d190a006a026cf4d00be25fc37584511a622c3453b882b0bea2c4c56989fb161e1f5c55580f1155e214450a8a23144a1da402686a50b6215a4111819680fb32840aa8d85086a39446e183f701b62fcc60586f5053a36645848d47054e36346d08b351cb620e43cd803b161e00940b58f7300063b9c5858029045a2c1c697834708a23aa47588083196e01f40178b0880fb3d3402f803512fd006e584818305aa08a45b8822b0fba23b42d0866308fa2ab45cf8179034a167c00d82b7124a02bc051858700f900ee5848003045a00a4114822b06a22c442ac806705aa2c4c01d81b714ce2b4c0c289fb02be290c58989fb142a2aaa01dcb0900062c2c114822b06a22c442ac806709120b545868b0700762c2c5838b13005202240148b0d160e20ac2fa8b09162215640338489000608a4115835105aa08b4476820304362d642bf847d155a0c644be86fd16360bdc4e38386811308cc4fd8ad301e100ee1a68c690e6200ec4c6408391222c4c56989fb161a1f5c58385f5105629dc1d980eb0e8215742de40739626079c39d400380062c42034c2e30329017e75480e080bb0cc458940339d663af4124889500b900c658482d50b1a23fa001cb091616000c33b8b13161a26fc0198b0f114e11b40058029021a27ec01887cd15aa12e424d8aaf1046153c3b840319ca200cc7338b0916162c4c0018b0d161e11b40058ca102aa351c15386e11b0a22dc6c68b95116a0a746cc8da1005227ec41f80311b862cd472d802505520f6411887930f321c1415282d510b221cc7a688c30c3a3af41d985b70b3e01a45898b0b161a2c3c23685b71b86187475e867719421ea40978ea91a623dcc758845100bd01a665b80730b1e16247b980690d8a06b40bf8ea900bd01ce2cf80bb16120b540d285a11872286443086dd084a152c57c4069890a16845478c2918422ebc15b82050a9614cc039405f9d8a05943758463011e06fa018cb0b1626000c586846d001600a44538677137e2c1c018882b14ee29bc0d583b3090a0b5405d87410e86270c062808880672c2458580030cee2c4c5868559069e00cc41387c30016124c2368b4100221174041893e80672c245858003162600a44fd80330f9a327c56a85a7011a124c24d884112aa255c2c080690b3e017c2cf834f0b420302041c2db088d01e658989fb15aa1f3424d8aaf161a12e42a7877080bf2c240338481069e156418f85a10aa201e4431805f073a0b4c2808c0c80f305e459d8b090ab22cac15b85010b0a0e4c53a4069961a2c1c07985f5105629dc5108ae8806700a41a78b090ab22c2c0018b13161a00cc0d285070916019c16a85dd00f22534236867d00d2263203cc20504020ecc2d08c390b12167c0d38b1d0fea04ec54a40698b02323202ecc3f0f0a1e1c23181f6806700a41a78b090ab22c2c0018677161a26fc583882b14de2e04245806705aa01ec0198b0905aa2c1c4158b0d0bea2c4c4fd89bf08da074432e805c8067069c05d885901f204940f2834d00632c1c0fa8b0d14ee2c2c41585f50cee2c4c4df88a70bae00c43a540119626002c2c8810703123424664400581f62c32001cb0d00d22c3c1ec8e67194205545848d47054e1b841188e5100062c2c03c8dc307ee1e640198011001600140638ea90b56230c33786730c2634c42288bef07be302c0158113162612640f5872319fe0bc456b87c3108211ec5558ab31572198469b8f730cd632dc0d28ee705aa1b745c485a10b3e020c58481a505aa27f436e849f11da2d6c684809305b9020e7a685cd077209a454181a917a6009405485c714b612141fe4005961a01a458783d91cce32840aa8b091a8e0a9c37082311ca2000c58580791b860fdc3cc86730cde19ac17888c3006600440058b130f863b9c0668c0b116a1c145698499125a21047548f7308f600ac08985a10b3e00145848872800b3d340418b0d161e0f647338ca102aa0a9c37082311ca20fdc3cc80cd181622d438280111616002c3398b130f8619bc4968ea9005612640a985d905aa36643358cb705e221443818941030a02ac01280b118521b3c002868681573d3449681131ee60b5405485c7174202fc14740839a62) (q (ReplayFast.packedGroup 6 0x2c2c002803b16262b4c6528ea900222c3c58683b11e7211b47738007031606342da8dc307b2399c7288ca102aa2c246a382a71ee61b8411883f70f3216ac0098f4d009a0334605802b055a3ac4012804f00762c2c589800515a6000c1168b1107623dcc6e18b09009a08a42cf85a1171200c403e8d2f0392076a027cb071a62230c546404d9616001458487a300762c4c5698b0d00222c3c001822d000e0b5458883b1112209cc13a819f009a0d6c038404d960e2c240ed80e300c21ca41bc8c9a80270014585803b16262b4c58883b1171201e2003cb1300762b4c5858b09000a000c1168b110b42167c5c483b11b8601b45868011161e0f647338ca102aa2c246a382a70dc208c47288b0b000608b401d8b111b860fdc3cc8ad3000a329475485ab05aa167c2d0846d1dce230c0d2804f1e9a1e8c00988a91ee6013425480810a4e12944978aab108203c44fe8ab9000e00145598b0b00060044587803b112208b4586866b001203b43fd8a7d0c9a01a41934007996e1b7439885e3035a2ccc23d83df181600ac0898051150623c400381530c2601544a040079a622f4c01280a9000e1b344b9827a80a32c3c44889790a8501360088b0f161a2c2c0028b090f4600ec569800316220ec429c81a505aa2e24448878b0a5a03b41bc805e80272c2c0028b09161a000c116801100762c3c5888ad307620b5402787a31e9a069446183d91cce32840aa8d47054e1b841188e511b860fdc3cc8ca51d5216ac79c859f0b4211b4773804d196e3dcc02884a90102149c252892f1556210439889fd0dba2ae423d84390bc606b459983df181622d4015811300a601fc56980f10bb232945878b0d08da3b9c009818710a2184c02a84e480ff34c45e98e5b1ce206d452d85c702722e82028cb0d0006004401d8b0f16162c440028ad307622c2416a87a3009a1e2c44f8485092e0b7c028406d960e34bc1ad80311ee601f403680d480fb004401d8ad3000a2c2c6528ea9194205545848d47054e1b8465b8451038a0f7c605802b161a2c3c1ec8e67046239441fb87990b563ce42368ee71b3236846a280251d6201e47a682ad1ec23d8c28b8b8d07da147c531810912fd01e600280031622127c4768239045211f411e86630ffa13b4657407181ee01b6337861280bf2c241148b5503b6014439880af0e5101560f78a31004a0a2a029cb0f1122150c44f89ef13ba25dc4b88919092e070c25786430dc61992028c5391612069411e823904522d540ed84d30e6201540d18a26809f283c584404d80222c3c01d8891000a2c2c4138b0d0cd6032a01dc0051616002c584401180222c42019cb0b0285006e75e85b7112900460028b0b104e006c1a78b13000608b45868b090ab20044583835b0062122403382d5013a0bc433785ad016a32cc09186b9093209bc1e2855503da0cf44ba877d128207842958c6905ee0832018cb0b0cd6013a008cb090ab2006c008834f1626000c1168ba9034a16842cf8ad3195221043048bdb0102129403382d5028232242ee8a67187609c412d851d09ee1d8c221865a80370014585800b161100461a78b13000a000c1168b0d00362c2c33b882708da2d045ea87791612244c16d855900221174223401b800a2c2c0058b08800b2c4c002803b0052000c1168aa2800b2c44585804d161200ec001822d161a00a40868677161e229c4df8d471ee6001446180311e9a006c411807880370134587803b00522c3441f861d003616dc75e8ea907b2399c7288ca102aa361421a80db16120a9c45b87930f3216ac3ce8d8d1616043433b88a7137e000c1168d99172a0a746d08dc3166a0094019897f0dd6114469885f5105629dc2b1885d0bce071c537822512ae1664039403180362c2c00283b3090a2cec0184005809a2c2401d8003045a124c58680290cee2c3c45389bf160e17d44158a7703ea001416a81ab0bae087c42882190e22255c3ac89af0f5e239447089250b2501365888b09009a2c1c01d8003045a124c00d8b0900ce0b54028404d96162c2401d8003045a124c2ac867700ce122c58689bf005217d441581f505aa179c42e869b16de0b644ab86b100fe0d540cc898d114e001447389ae80772c4400d8b0900762c3c1d985590902000c1158a9300ce0b5418b8c6917620cf41388b3e80772c4c01d80291ca232840aa8d85086a036c02683471a620bbc45b87931b1a2c1c5868b0b07b23d34773801b1612351c461845116620ebc37a805300522c445848559003612040268347160e2aec001822d04522ea468283b300ce02ec16a87a70d16196c03681e480a7399c45a870518aa394473388b50c3a366414e8be71b862cd45b58f731cb60094152897f05520762026cb13003616dc75e804d1d52000c014803b161a370c65081551b0a036c5848d47054e22dc605802b112a27ec0298ad51b1a0f6473384351ca20fdc3cc85ab0f3a18747a68ee71ee6075c596802500be2c440d2859f076608b413b82730b4209846228a19148a0e8466c405f876634bc2288d4319a2333c26682771431014e00d85b71d7a3aa458683d9009a399c7288ca102aa361421a80db16120a9c45b87930f3216ac3ce8d8d005200ec30e8f4d1dce36645ca829d1b4200ac6e18b35112a00945968f7303ad013600d8b110006013400d85b71d7a3aa465081551b0a) (ReplayFast.packedGroup 6 0x2534183853716022de45f6401d97c2006604a8bbf17bd005e05d812880173d847b18517072e1474050842b0016034c0a48b1c8017028421e814b01a5001e58989430016094c003401184a61262005cb131286033a003c7c70d710016588800316260014587833b09162c242ac893b194612ec18b800715aa2c2c05587cd005217144fd8c55190a1b0c00e800b015600a458980031616001c56a87cd0b8a2c440028b0f1612156419d893b091612ec62a89fb190a1b0c651831700ce15040d281ff02d2109c4e78d0f078e082c029400b960e20ac05a8d0f078e0bc40b98b6e800f001458780031622122c19d8b09143a02ac589802913f6001c005814505aa328c2ac84bb00ce24ec585873700b200441168493008e0214548401185aa2edc42c858b080e0adc3618a95027215ec5d14007800a000c5878b0909162c4419d8ca3062e2c1c2ac893b0976019c16a80070cb5002e05d8b0905aa001458780031622122c19d8a1d071a0e2c65183171a1e0f1c2d0859f01c605f457c86630521001e05d82d51216198c663817d00910016588800316162c4c0058007006600a402e895712aa17b458385410f9a2c24249881713f62b5439e8ab50b02315442084b90cee119c2cf89a319e600ec66b80050c6607fc54e82c5057617e434d8699073e029c0c28ae713f210942148932800f2c2416a800b16162c4c019802913f6004433b873700b6011c1168859005e351c01b85b71d7a3aa465081551b0a036c5f984351b86302c208829d1b3200b469782ef11162cd43ca85831e9a223c01c8cd1003230a4037806b002e2c440018559000e01ec18b804c80d701e40358e6701262254762816508c601fc123878506561c3465b812f1ca500e601b800308ce335c1d98b0905aa002c5858b13006600a44fd80110cee1cdc02d8047045a21643ea80bb099a2d2415b878f03e205f41848039059a1902037cdc31942334437584511a8d016e58482d501760a1c0bb8bf11626002c58580111622000c1a185a1090a0ecc233888f167e1a2c20e82b7084a10a402d804d001e0bec03785310a7a18e457c813f051a2754097802680df2c2c19a812f08ba16a2026c5cb140500b658482d500162c2c5898033005227ec00886770e6e00b4023822d10b2162c58880030a8200dc05d882b068612141d98467111e167c4858301009a31e40978a6f13860402026c859011a0a3c0be82b103e20bec42b404796161d3c3a18cac805b2c2416a80bb050e05dc5f88b1100061504589800b161600441a184850766119c447890b082e2cfc34582b1056e030c023833506d604bc22e802c806f2c240178b131616002c33b80110e6e20ac019802900de26ec4a186c515462034271800d095a2b3c11687d517e21c64429804d11620dcc0c289af188a24042c9401180222c1c5848b11034a000c40b85410b42167c06340119622000c58488171626002c01980291616250c5518037095a08b405f400b81822c2c584800b005203144158b1116261f3456a89fb00060d0c39e8cf700222e1c3f58a150b8103160018b09160e242c5888817017612140608b0b001600a458987cd07662b544fd834318aa1cf42c08467111e00ec648898f01d2031452a87eb0b8103165888003160e150440b8467190a193c319803a8183032c5858b0901822c444478003068633dc07183b308ce324441580c5019318d44e040c5911e02ec24282d50006119c1d98b11068614dc183857d13222704392833308ee2a6c1a080a707f61ef434c828702ee06cc06489c3009e22e435986ad094503065848b0b001600a416a8b13000602ec55d80a916220d0c1d984671922032c39b882b19ee038c44784850a6e0c1c2be89c10e4a2a6c1a081d5018a000c58885371626045c0608a950191031606289c318120322065cb0916222c1c0d280030a82205c2cf85a1018e000c5858b0900162c445838817068633dc071888f162602ec24282d5076600a44fd8abb015213345d78a19075608b44e0816f04a20c32063cb0708ce0c1c2be816f03660ccc47a875f01d10316585882b01762c24017848505aa2c4c005802913f6273445185f513ee265431b81cd03aa242442882b3030e270c46e82f511d2238c61c882f167903060738b0a817f003461c8bf106e500de58989fb12862aec40683ad006d02f6183872507b502ae585800b161101fe60c87b500e20ba4109807d80fa01fc05588be816b000c5888b0f06761f3424982d5131901be336860700dd02c655080af96e601f2055c61d1e71023e44a812b0dfe023a054c17709c20a1c1168d04809f013c00140a3966e234a035ce67161e2f84035409d8006119c19c8a9a812b1bc445d40939cce0b3a035c577166e01aa047cea917bd023631183a306c5022616383a91cba0cb2043cb1302c20f8a041c155054e2c22040cb091a2222ca03fcf6d18e901f67b58c7480f3397441c40719ee6089a036c7050f3901ae37c899880d30afc584405f81e22c4a02ac095161500960128b0c801b00340e4405380d62c22028c18516bd013e46588c70d310136458812c806b328469784511b32361401a403b99ae1b0a015cb1312a228044954025868a3352009c2fb03c5004600183431612119c1d9899d19ee316c2cf881d0231001e245806706762f5a002cb07161205e440b82b68007))) (q (q (ReplayFast.packedGroup 6 0x1b2c333823501350196587855914ae12fc39280650bba03c40148b1116160b340158a25143e2c3c5848003000a29fc2338343000e15f41838537045a094404b8b07013a1d6458d80a881e3021c42085e700ee2c1c04bc03d012e1fd2015c02900fe001424a802b01222aaa054c00308ce2c442ac833b000a335c2408cf306660ffc63f407d9622037c624405181522c4a020c005112200a403f849501860144521403d807a0104001407198321ed403e8070811f399c5878b0d1ca20f64469808e81db10c44504045954e0112040cd2f121e2c1c040870101da32da077c16f05822b7c4db40ed8c8a1d6a047c577011d03ae0188b0881c33aa42db811c8163366454540438776010a056c29517ed006e035801b0f1202b2057c7ab015d02b63d580ac815f02bc03840478aee011c4698ea900b2399a056c0b100e301c4075400b8016038201ac007006900ce0198028813f34145894039878200e2047c08f003501360268b66810f027c2ec40198032024a00ec01d012501260248087015a027c33d40cf82a232dc5858843019e214462c40eb84260ba2073c0071b0a32840aa80da81c3187401440d786da2c4a06acad51625034e3eb8b12819f165458940cd8eae2c4a004c0091625032e5528b12818f0d2c58940c591462c4a061c6a51625030644b8b12817f16f458940b593122c4a056c811162502ae39b8b128147181c58940a195922c4a04fca05162502164a48b1280ff27ec5894073956a2c4a026ca071625012e3e98b12808b2c4c3ea894913bd005e1a1846f01ae0dcc5a94011800a018c014400f8022116c007822d002e0b5442c8027801a02643928072802f2c2c589800f0fa61f544588017128617441338cd3161a116c042806d160e14dc0138b0b1626003c3e987d51162005c4a185d104ce334c586845b059a00fc1b083090c81009e3f180010cfe159c428804a802f003c1168031013211ac1d9857d0086270438b80370365003e589803100222c2c0368b07010a33a404c845b0182250c55189df0b02056c007859f0022168458984a9004e05b442c829702ee02ac06c84850176005c144807f0b12236c4cf851509b1009e008815b0b3e2c4c58585a10132116c0398cd3161a009c23785370c5a115c14780a1009a19fc35a82fd008a197c3ae84d70d22027c05988d50bc2028a026c537138231a40f48812801f1a341d585fb015a334c0558b0d0e2e013429b80b5001e00dc05f40c1876600c4052846b00da2c1c0428ce90b4202642cf82e712be15f402188cf0852109410489c118d200dc15b862302da05dc0fc824d057a24ca05fc057056d02d6586853708de056c04c83730fc61c9417940ad801a036405d8131045d02ae5858cd3004d028e1fd80d2814318c402b407382b6003402a83730c621f8a02ac0d909222e82008cb1300222c2c3e6806d160e2b54039895512ae21443734011962600c4042806d160e167c0ad845b0132168458587cd19d2015400680d9090a02ec1b989c10e4a2e8400b807f002218c4248857d02da20d4132837a802302145898b0b0f9a2b544a689e312c215f4560801113c6253456a835f146e10b40504011961a29b444880110cae257419740a19122313400840918ace2c4a046c3c10c61021633b8b0a80ff05640ab82d080db01b4584406f82de240a01bc0df006d01b6018806d0582029457f405d80ba057a027c04f162501b60018005000e00a41a18b1313f62b4c4a68b0916160da4495822d0b02119c646806d00de15640d2894d0a82094c2368567158a219c3fa836706e21772037c559068612240688a1d00ce0b541c7865a80db00a458989fb000a2b4c4a68b0b12561604031800706d208b464f8c8d0006119c584854106862c3c129846d0ace0004433833506c201041d983f9056e05dc16a80bb198d01ae5868b0f07b2399c7288ebd116a16dc036405d8ab2182a02dcaaf1625015e586846f05620cfc01f868880a72534589404f929a19f2026c58f15aa007a019c03302da2dea024cb1315aa1a5a023cc2f15a22dfc05140318062001a021c2ff1a2d00e61ab8806806f0d640d88056806702440564029800e00a2018c043161500b6340897c800f00b4001800716220d0c1788cf6805b2c2c0028b13005a24f4081402d96261f0c4138b11000600b43bb8b091226022a016cb130f86001456988271622000c1d88777161214dc18387a300622c1c485802d0006001c4138b1316222c240188b071216001456983070a6e1f0c3bb89130ef20b6c2338343006612a429384a7094a210430486dd13fa1cc405b807707de0f9c15b848f0816029c077804f0216128c2fc8472805b1e2c01b8b7905d600b201bc03316260014587889112a613fc0ce89790ef500b658880330f16000c2338b130f860014569882706860fd45bc849d18e6029c027802d113e22f434c403180062c44589800515a60ec418385370f86209c3bb89130ef20b6c233834300662a6c50886070062054c0ef84a9093214b431e83a112521a64016843b17da04f422a844f159500b60028003009e22e444f400780662c3c0028007161600cc58780051622000c589846d0686112c22b802c8067000c588833b0c6a2c240198b0b16261f0c0018b09000a2c445a0823e80670f1c0d784a714ad00be09b8b7f185d00b658687c30d42) (ReplayFast.packedGroup 6 0x2c4400b80190fc6001c017802b005234bc48780db1b86302c5f988b7018a033a003c0071e9a23b2003c02f005600b400a8025006200141ec8dc3001e394400b8d2f121e036c11883f70f32001c79c806b116a1e240578aa1004a000c0188b1100321f8c00682cd02b6005c005800f0b3e3af40478035006500662be8b110b42167c00c8003078211ac05282ff04120fc200cc02f01d6000c1e08b11002e34bc48780db0b42370c2cf8d59079622dc6058019005e00b40018b0b0056009400a800f1ca222d458884a5006200141ec8dc3002e34bc48780db04620fdc3cc809902b61f7400580070b3e3ce40b68027108e00d4019804700363d342c68039063a130c58b4019803214bc23580a505fe2b8401183f080332c4425282ff09a5005e0758018801703ac00c8b06800f2c445848f611ec6147c29085170b3e168400580030b420ecc2be80a508d6167c003801103260a8a005c2b70c460b7c059800a801f003c0018b111612056c00b4035961600a4024808503350016588800301d62c3429b834308de0264052857d060e261c03a89f5000a1c9a019c02f001e2c2c01480031b8602c42d08d2f0796351c6ac8d5b042e005c1088b0d01da0202018cb11001e000c0198b09006202641d987a500fa1f74392840f0ffa1f8a018c0030afa029423580308067056c584403181ba037c43587dd08fa1c943fe82ff07fe0fc2014c00f00062c446248b090006037c06e8b1100522702017c0eb1b0900b60128e6680572c3c012c025161100a60218002804b2c4400180990006003c06480df1979008e15e8192803b04cc001401980de000a00acee7001f003c58540138006036406380cb016a2c34454810480230044001400f9612000c588801900da2c1c0078b0f00b2007417f857d014a004c00a8cf0803b000c23584570fdd003e001800f162100660018b1118c2003c587401580062c442ac803101de2c1c0bb816d0e2e0b24116866305020b54633401380062c44007800316222c3c31a8011806e1f8a003c003057a083c0a780ac800b22bc01982fd0cc5000e0018b110052008c1a18b091616119c003806d08ba114c58382d51056004c014802316122c2c0028007009e160403f8495160608b433b82d5193e114c22e804d08ae014c02f80030022278c45880bb135e0cdc2708a5e80272c3c0688447143a019c02d89130a4a271c17d8a9b0059001e447803d16222c2401182d5161600a400382cd11da038c0d880610056111c50a8040800f2c24008803b05aa00140018467000e05dc14b801307760bec200878e80272c44584888f1381001e0098ee700322a845888023000e2c240088d8501ce32846a380831b861bbc45b8c0b007602c43ca8ea9053a32dc01a8079005e0384231888f002a2c44447807b150900564e08b1116160194001846706860eec00a8c91015500565888023000e2c2458580110776000c23382fb0f1e00a403f8005092a017c6cc8d851942351c6e18065000221445878d2f10560a742d0859f1d5232dc01282b3045a17a400e800316222c2417d801505aa223c1a185530956060c187889d15ed00767a6822100e215f42f1899700ee03fc19540139622008c0038b09161600446c28ca11a8e020c6e1803b01623aa414e8cb7006a0194415802900fe001424a805f00060d0c02e801d01260254734848900f6394c05b861901a617d453b82f100262ba40518a1b030e241452440199622008c0038b09161600ec6cc8d851942351c0418dc30162019441582d5053a039c45b8c0b005201fc002849500be000c00884671d5232dc00c8b09004600ec16a8b11000e00444478d851942351c0418dc30162039c45b8c0b0006119c75480050686017465b802900fe125448588c3034a0f940398b111612069446180030046242c16a80071b0a32846a380831b8602c407388b7181616842cf801108ce3aa465b802914a2295452986cf01d206b43758079005e04ac049855900f601a40f8861880e7292452183a1030a0cf40338e670f2e04ac00e86eb19ae33dc08a81ac803334bc01a8079005e04ac00e809300320254734806700f6394c06985f514ee2144574897d043a1c2c34085e3056602241668cd10c3213340f84065911e2c1c01ec0031612242c588834307ca001402e802900fe1254392803d163229545bb403b96222c24008800500060d0c02e802900fe0194583890b034a00ec05c8ceb007900ee588806516122c2c0088003102e00a403f8005092a13ec304884108ce00ea032cb0b005201fc0028d3709f6125402f86f7192d016e5848023162201ec24486190e6202ec394403d962202f40014025800a021c641402396122c440ad8029000a29fc2be80030686119c05c8023036214ac634847d13960ffc4044023805201fc002849516222c2c02f866b000629fc05c8467068615f41838537161201940018b0901162c44585866b0052001453f80b908ce0d0c0ad857d060e14dc03f84951122025c5888b0b001200a403f8005092a017c335800314fe119c01282cd16222c2c0148005161201fc24a804b0122073c0698a1519b6030c2e080230742061419e82d4804b021c55588410bce016c0398a1513222c1c06180a7004a00f453e890702cd025e4e0872508fa272c65d852d101201dc05383a101ca29240668a5514a6)) (q (ReplayFast.packedGroup 4 0x1401580291616001c005800100420264584815b0fba01fc04680270fc60b34022800d018a0244009873c801b000c00080991612056c3ee808d161a14dc02b400b8016056c584400b8006000404c87dd0e0e1294046400196122c2c015800301d602642cf815b0b421f740058001001e08b427d8091001a00544238b0d182211bc316810e801f001458580290016000400880d5090a011400a800f10a220ac5d9400f80520014001800b001e018c1e084a50b42167c5838af317b60074059854b0e3d00560018005000e015416a80bb00a1004e585802b000a01fc4288015108e286c0094015961600ac0148007000a211c2dc8432802728d406040118052001403f868c801f00a4002807f0b1e1a340038029000a2c2c015807f0b1e24ac116804b0026003600180eb160e2d74579400b80060014003802916161f8c166800d095a002c04f400d800600140148b0b0fc60034008815b10d6026463487070fba011462a800f161600ac01480eb00060014166822d0122007c06282b7161a1c5c01f84c8801f051c004400b809602d2004c851161600a40038005000600ac012800900fe0114166814701ae03f45d982b301420f14410882d017e1c2c51d8a35147a10cc586846f178210dc41982e0800f00145538028800b2c24001800b000a) (ReplayFast.packedGroup 1 0x2c440158003000a00a4585809900020084005800717261294253872500ae21ac3ee82cd161203140138c690122011400440078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004800000000000004000200000000804002008a0000004a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004800000000000004000200000000804002008a0000004a0000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004800000000000004000200000000804002008a0000004a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 58, 85, 87, 91, 101, 114, 123, 157, 174, 231, 234, 250] 0x40004800000000000004000200000000804002008a0000004a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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

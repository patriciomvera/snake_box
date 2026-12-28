import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe15c29817) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4e891) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e27c4b893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc31853) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x1da2f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b61742d81b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x118629450))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc738e3)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea35469895)) (.fork (leaf 0x1ca1b432863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xee1cc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x122894)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15224444809) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61bc35863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1c22844e891) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe61ac32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762744d88b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d439865) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc8589310)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca324628c3)) (.fork (leaf 0xba16c2681d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5)) (.fork (leaf 0x16224446889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021c43786d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb8569236)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ca1d432845) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f81f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ae15c23817) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043c861) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a432829) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1c22844f891) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1de37c678c7)) (.fork (leaf 0x1021842c851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc4d82302)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1b61ec2d853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb4561234)) (leaf 0x34c2d8570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1a432825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14227c4d897) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021e43b875) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x123896)) (leaf 0x17a2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1b21642b819) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19623c45883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ea1d432835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x121812)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2d84f) (leaf 0x12c828))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5b036)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239462865)) (.fork (leaf 0xf61d439853) (leaf 0x13a844))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x1622b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23646a899)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c4778b1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1ae15c29817) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21a432849) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844f899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x18620c21803)) (.fork (leaf 0x16e27c4b817) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f23c)) (leaf 0x17a2b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2444788b) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb255d2b8)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0x1ca19431845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1d632c5586b)) (.fork (leaf 0xee19c2b837) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd1d9c336)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xf21642b849) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de39c678c7)) (.fork (leaf 0x16629c51883) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b635469893)) (.fork (leaf 0xe619431843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13e25c0f817)) (.fork (leaf 0x17627c4d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1cc32835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xca58d240)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xfa1742681d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x4e01c)) (.fork (leaf 0x1a62cc49883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba56d236)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xbe15c27847)) (.fork (leaf 0x17e27c4b81f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12781e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14624c41803) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61bc3686b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1822844e899) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1341680d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19631461883)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023fc60881)) (.fork (leaf 0x12223c46889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb6565234)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae34c63857)) (.fork (leaf 0xea1b432825) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2844f88f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e434859) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd5da4246)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15a2444688b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1d239c728e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69893)) (.fork (leaf 0xd219431825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de3b4758cb)) (.fork (leaf 0xf21dc33857) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xce595242)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d232462889)) (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da39452865)) (.fork (leaf 0xf61dc39853) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x17a2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a859)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdc5b1360)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45a899)) (.fork (leaf 0xae14c23817) (leaf 0x12689c))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be36c6585b)) (.fork (leaf 0xd219c32829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844f89d) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b633c6588b)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61ec39863) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e88c)) (leaf 0x1622b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1b617c2d853) (leaf 0x129822))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x10e18d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x2023846f8a1)) (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb155b2b4)) (leaf 0x10e1a5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ca1d432863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0xee1cc2b837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd159b244)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21642b819) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15226444809) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d61ec35863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822844e821) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b6354698c3)) (.fork (leaf 0xd619431823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x120890)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742d81d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7)) (.fork (leaf 0x16625c49883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021c437851) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb956b236)) (leaf 0x1d62b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca19422825) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b88f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14622c41803) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822844f821) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6384f)) (.fork (leaf 0x10218428821) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x13e2744d88b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11f88e)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x10d18f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3646b897)) (.fork (leaf 0xd219422825) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x720dc1a833)) (.fork (leaf 0x1be2844f897) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1021e43b859) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd4da2246)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x104159) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1ac3282d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xda1a432863) (leaf 0x130830))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39857) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d232463889)) (.fork (leaf 0xc217c2b84f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x79072)) (.fork (leaf 0x1aa2744c895) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d80a)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ce1a433827) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4748b1)) (.fork (leaf 0xf61cc3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xdbdb035e)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xee15c23817) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2022043e879) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21c434865) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4c821) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c6584b)) (.fork (leaf 0x1be17c2781f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e61cc31853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc3d802fe)) (leaf 0x1da2f45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10d1bf)) (.fork (leaf 0xf616c2984b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x110a1f)) (.fork (leaf 0x19e27c4788b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e639c728e3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb355f2bc)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1a432825) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd2d9e33a)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21642b819) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13623445883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1be36c678cb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe619c31843) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x105139) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcb58f240)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10315d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x5602c)) (.fork (leaf 0x16a2744a893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1d439863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbc5712e0)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23646b899)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee19c2b847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3ac7386f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x141852))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12581a)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d89d)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18628c41803) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xce19431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d893) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1822c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742d84d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c470881)) (.fork (leaf 0x16224447889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11b806)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1ca1b432845) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e42c839) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd65a5348)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b61742d84b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc728e3)) (leaf 0x1ca2d4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69893)) (.fork (leaf 0xda19431845) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1dc39857) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcf597242)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4c897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc31833) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc05792f0)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd219c32863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdcdb2362)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45a899)) (.fork (leaf 0xee15c29847) (leaf 0x12681c))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd219c32849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844f89d) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d636c678cb)) (.fork (leaf 0xbe15c2781f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf61cc31833) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1da2c45688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xbe16c2981b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1b42682d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb0d5a2b2)) (leaf 0x3483905a0a814a28842024)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea19431845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xea1941a825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de3ac5586b)) (.fork (leaf 0xee1cc33837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd0d9a244)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 2 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc21642b849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19224444809) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x14227448821) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae35469893)) (.fork (leaf 0xd619431843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf21d439835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xde14427847) (leaf 0x120810)) (leaf 0x1822c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x85)) (.fork (leaf 0x16625449883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d639c71863)) (.fork (leaf 0x1021c437869) (leaf 0x139842))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8d6a236)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ca1d432825) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c48821) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021842c821) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2744d893) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11f80e)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0x1b616c2981b) (leaf 0x12a824))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x1101a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ca1d434865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f897) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021e43b869) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd45a1246)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15626c45883) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23a473869)) (.fork (leaf 0xf21dc39867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x121892)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a232463889)) (.fork (leaf 0xc217c2d81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x6a054)) (.fork (leaf 0x16a2744c895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbdd742e6)) (leaf 0x17a2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646a859)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4768e9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043f879) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21a432829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844f899) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe17c2781f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12222408809)) (.fork (leaf 0x1722644b889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61ec39833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc357f2fc)) (leaf 0x15a2944682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x10ea1b)) (.fork (leaf 0x19e2444788b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d639c728e3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca19431825) (leaf 0x131832))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x620bc1682b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd259d338)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1b21642b849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11e23445883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1662ac51883) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469853)) (.fork (leaf 0xe619431823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xee15c1b817)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d439865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcad8e240)) (leaf 0x3603c0600b115c2a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4f01e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x1d62b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4b81f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18624c41803) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c22844e899) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be33c4784f)) (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13e2744d81b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a632c61883)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f460881)) (.fork (leaf 0x14224447889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb6d66234)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c63857)) (.fork (leaf 0x1ca1d436865) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f88f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e434839) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1b61742d853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b42682d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ca1a432863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744d895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3b47586b)) (.fork (leaf 0xf21dc2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xced96242)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d234464889)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a815) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbfd782ee)) (leaf 0x17a2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b23544c859)) (.fork (leaf 0x1ce19c23827) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x104a07) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ae15c29847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3783f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4e821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1da2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x10f18d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x2023846c8a1)) (.fork (leaf 0xe21bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb1d5c2b6)) (leaf 0x16e2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xca18c22825) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd1d9c244)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b21842c857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19226444809) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1c22844e821) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1c61ac32863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc9d8c240)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce324638c3)) (.fork (leaf 0xc21742681d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x87)) (.fork (leaf 0x16626c49883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c434851) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb9d6c236)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c6a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xda19426845)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd8daa248)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18622c41803) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1c22844f821) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc658523e)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18e31461883)) (.fork (leaf 0x1b616c2581b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x11018f) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb5d64234)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b857)) (.fork (leaf 0x1ca1a432825) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14227c4b81f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43a859) (leaf 0x140850))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd55a3246)) (leaf 0x1ee2e45b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x105159) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13a2444688b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xd219431845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcdd94242)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b232462889)) (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da39462865)) (.fork (leaf 0xf61dc39863) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d88a)) (leaf 0x1da2c4568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235464859)) (.fork (leaf 0xce18c23827) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdc5b124a)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043c871) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x110619430))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822844f891) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e32c6384f)) (.fork (leaf 0x1021842e821) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x1b22844c889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de39c63867)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc4581300)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045f8b1)) (.fork (leaf 0x1b616c2984b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023f47a8dd)) (.fork (leaf 0x13e23c4580f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11a804)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ca1b434865) (leaf 0x105603262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x106a0b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x123816)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45689d)) (.fork (leaf 0x1b21e42c857) (leaf 0x128820))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15623445883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x115623444))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac678cb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635469893)) (.fork (leaf 0xe619c31823) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e26c4581b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d432835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10c15d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x5702e)) (.fork (leaf 0x1aa2744a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3a472865)) (.fork (leaf 0xf61d439863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbcd722e2)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xa213c2684b)) (.fork (leaf 0x1be27c4781f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12589a)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13224444809) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61bc35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1822844e891) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc7d8830e)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1aa324628c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c460881)) (.fork (leaf 0x14224446889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d639c718c3)) (.fork (leaf 0x10c16f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb7d68236)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ca1b432825) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2844f81f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x124818)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2744680d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xda1942682d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738e3)) (leaf 0x1ca2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235469895)) (.fork (leaf 0xda19431825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xda19416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfe1dc39837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x122814)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0xbe16c2781f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae27c4c897) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e61dc39863) (leaf 0x126645274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc0d7a2f2)) (leaf 0x1622b45288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xe21a433865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c4e899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021f42e83d) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xdd5b324a)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x922237c8bd0f961a7c335446d917608f2235c3bd15d60ee2232c2790bbd118e18882d888a70dd41b7821c889f09ac3df87330e5911363ce87a30815112e13587330eca1cb2223c22305b1111616c8add05a5110e0fb8a6e887f200c3d28854887b20ac4198a80886f25944b3823c886b1b245344433925a24dc540440b91c6102a210c91f12362a0220ec3ed07de0872205c8e70491100e3668a688803027c13b43fb8236047412343f994e21714051827687ef2b7c3ea43f3913e228c11e43eb87d20f9c10e41dd94e623340ee88ce87cb11fc24683db913a244a1ecc3c30792091a1e8cf291e710c9e1938d6e879f0c9c6b643ab864e35aa1d2c3271ad10e4e1938d66852b0a5463e4391852a31ea1c7c29518f10e3614a8c7687170a5463a42c1858231ba1c4c2c118d90e161608c6a87070b0463443818582319a163c2c718a10dfe1638c4e86f30b1c6264377858e312a1b5c2c718910da60058c4086cf0c1c5f44365860e2f9a1b1c30717c90d861838be286bf0b145e342ed85da2eda1aec2ed17690bce1798ba886130bcc5d342bf97320c2415f8b8a86b70c245c3435994ce194a1a6ca670ca10d1e53186428677298c3204337921e2cb44894335814a0cce241810c86631ac440b432f87c60872196c2690ce222a433543299b0a0d5c6c343279ac600046b2432583e629ba191c04f077a011c0884027821a009c089432180b229ba18fc96912d608f20e3c63f038e1e6a016c397005a0e7a18aca6d0f322c343cb42fd977e2f04170c67b14e50b1e622826b188d0b066318c65030329bc0c0874f14e10ab66298ac118a90aae63f8c81053306d4537429598e209bc6394109986230bc6018ab91809041e0838c1a8017002c6158c1b0322002c1818307185604245ec8be917f6002c18382c5185604246168c111826300c6028bf717ce0c545eb419197da2ad45f7410998362f3c5548bd080170c7c084830717d60c0c5ee82fd179a0bb45de819105320aac15682c1052a002c79b8f351699002e0058b5a852b0a545b442c1858e2dca156c2c117010aae1568b9085330a645d0419185c22eba084c30706060b1417682f317fe30045f68bef17d22f645ed8bcf17922edc5d48109057e0aac5c48b8b170a2de40c88b7682132e645c98108863f0c1c18182c5182a305c6018c05061e2fec5f48bdb062b2f1c5df8aa317810c3e6028c0317da2ac45f7430986122dd412d8b7686130aac5bc430797be09b45f04303858a0bf45e542c586060c1c16282bf05562e6c5ce8b9517122e2c5c28b79031e2dda183c2f317550c0e1768bb885fb0bf417982e117590bf61768bba85e72e8c0018ba485db2ec41348bb285c30a641628b9e85330ab414c8b8e855b0b041568b7e85830b1c1608b70858f0b1c1708f351e662d2a170c00b16b10b1e14a8b66858b0a6415f8b8c85330ab414c8b7c855b0b041568b6e85830b041628f331e622d22162c00b16ad0b0614a8b64857f0a641558b7a85330ab414c8b6c855b0ab415f8f311e5e2d1a15fc00b16a90ab614a8b6285570a645b582ab055a3cb47958b42855b002c5a842ab852a2d7a14cc29905563cbc7968b448557002c5a9429996c20a565328b5c801729845a7400980122c2c005429180122c24005427980122c1c005427380122c14005427180122bec005400780122b940054005800a2a44003426f800a2a3c003426d800a2a340034003800a2a2c003400180022a24001426b80022a1c001426980022a14001425b80022a0c001424994ce298c53e424794ca298453d423d94c6299c53c421d94c2299453b421b8016297c00442118016296400441ff948e002a0f6c9470015078e43d800683bb21dc00341c990e6001a0e2c85900050706429800a837f214400541bd909e002a0ddc68f000d06e63318002836f198400341a98cbe001a0cbc65b000d065632c8006832718c400141918c5a000a0c7c62b0005063600386290009062e00386270009062600386230009061e003861f00090616001861d0001060e001861b000105f60018619000105c600186170001056600186150001055600186130001054e303800882a31814004414f8c0600220a6c5ff0011052e2fe80088293176c00441478ba600220a2c5d10011050e2b1800882831584004413f86d6001209ec369000904ee1b38004826b0d8c002412386c20012077c35f000903ae1ae800481d30d6c00240e786b20012069c333000102f6194800881770c9400440b98646002205bc321001102d60ca80048167064c00240b183220012057c18f000902b60c680048157062c00240a983120012049c187000902460c280048107060c002408182a6000203fc14b000101f60a4800080f702f400240798176001203bc0b9000901ce05b800480e302d4002406f81660012036c0b1000901ae057800480d302b4002406781560012032c0810001018e03e800080c301ec000405f80f2000202ec077000101260398004808f01c4002404580de0012016c06d000900ae0358004805301a4002402780c60012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x175a280c26b0a01164613480a30109158e13485908abb29c40b985628aaf268c4d2855d0aad055e13581ad02f6055a264c269098511be134846e8013002426446af862e212a34dc2e5088d1a5635b87b906591a4620f8aa70831100e53486c71622100a347c90f1636245a0e8c2d1159e0b520e7ca6d039e2af40e8468d8b362be42cb468b8b3a2b742cb40bf84da02fa344c7e514e119fe3f08a708cfb1f8c538467b8fbe29c2339c00710a919ae000885c8cd309e45244601800a21f2148c2910c01199e3628a688ccb1b1c534466391a229ca330c18114ce1d4219cc0010671197e4678a7284e309c44a4465d84d6055a24bc271092d196e13787608cb309a404240f981f229a207dc0fb14d103fe07f8a688ca7096c01741f983f229ba1b6c00506d915a6139856883eb07d453741d583aa29b2328c1cf14d901d600180748397072c536464f83a229b20e9c1d314d91916135872c84f709ec538427d84fa29c2195c007065509fe13f8a708c571e6453646098f2629b21bcc29114a10d8e0048a5685e709a4335419180121822064c379019230e46188c2f0322032461c8109185e30c461d87071836307c60482f317da037c5f7419194d20482064c62b06c6306c0c886450c5603241798c0b17e20d842f682fd06ba0c24306835b17062a5c5c246458c5629a46028c0901920bca0c8cc031812064417940c997da03245f74643861a0b6a0e6c1cd14d9190649086a5066d18d606d80d7043918ce53488210cf210d2318ca6f02e608040fe44a5894a0872317c3b507720d24023c047048d18363068b9686c70d8c61145ab8b563bf2316c5ab1df518ae1b18c2485fb0bf45e145ed8bda2f4a314c9e513a5189e01e80490731189653880a5063209da311c26115860992310ced713da3b6230fc169016a098a30ecdd70796376230dcd070fe6342230cce2911d238aa30bcd070ff23422244c31709121bc40874615872e048c1cc46139a920c5c6a346119a2a345c6838d0919f62b84679460f91e62a021e9c7dd14e103de53480f9155a03da03fc39f152a0e6a03ec07f00fa0c921b4c0dd0bee0b6a0fdc1fb14dd0d965098a0d15010d7e2108912820323944708a8081fb29a40808a9501f90c3e2a9819f0a5d0c1e3b2876b04790c0e5258644858f0914121821c858b1db43b7823c8583128429984e8855b096c31a42959152229411e410782222a9c08b41059bae0f4c6ec40e592222cc4486400b855a183c14a82c105da3184163836506be002c1628303060e31046178c4317da0c3c0828bef17da30c46178bbf1782039435d8a68820b2f1c5ed810717da30bc5e78104820f2fa45eb8be717fa30440838c2686bf0d7c5fb8369021230321b2c36902120d946088c290016310a307c2ab19150ab664f8c9d0c1e32341568c8e8c1f0bb462e838907220dfe1558c8885db0dfc307836318520bb41b28c128c1f30fc1b18c23183630f46188abb185d0d8e1768c0f181a0c3c179c2bf17e50bb615f835f17f10afe1b1860f0c220bb4179860d057d184617e8bc48c1f17b45ea460d94de2e5402d8b928c1735540038d568c0f364c0028d948c0b36844468da28c07398c2428e648bff3b342a08ece8b573be42d58ef68bfb3c641488f1a86cf3c840048f2286cb0d7c5fe83670bda0c0c5ec435f86ca17f417e835e8bfb17b45eb42fd977e0bf4534808f178117ee0468a73124229a213bc27714e117c65378205009a110a2f7cd07055234222f6cbcf014e2f422f3cc2f18621c8c38e82488bcb34c41748d3283ef18ec36241f394de07cc04881f68bbf09b412345dd93c227322edc9d3165e27322ecc6730fa91436758850d1d65175e34a863b0c691756457866f0cd50f76349869504790f5e1ee83d7048d174e53885610ba3027412343df9c5238ac47c8a72865f0f7c1974281850229c22e7c06700d6097a235c3d9048e013c23540eb882a03ac20d45cb86420cca2e3c95512ae08f22dcc701049116ce3658a688b5f29b40b2820103a5040e1fd82470076040a2c8c2270109141644088870479140e2818505048d160e06580cd043915ce24283be8adb29cc4678b2711a1159e16882db15c6205a2b2c8cd14e5158e143827e8ac309dc13e80930abf0a24123455d8e3e1c845404557935226944d189a704921c6438d8a808a9f3ac44d58eb28a9b23dc47d82488a8f0f641de453b92c6272a29ac25f1542098a298c31103361112258c5c5096114b63928727150114ae33786c48a531e943d48a8088db22f423645279dfe17347804525958a07e2290c96112be08f228fccbb19a11476683828d1a11146e2898a7e8a1329bc0fe8ac70885141e18881168a031cd439644ff9dc209cc77144fd8616124a27bceb11d6626d44db824889eb37ec70844e39ce209c473944d59e061352270c5a90b2d1376188811089b71f9c53844d98aa60ee2253c4a71e1913562538f0a89a726944d18a8089a328c45148a8085a70b4c56b82ce899f29a441286970d8d132e3f687e6899328c44228a56898b1da44e944c38d2619aa25ec2290b3112ee5378553088512de75885071d6512c6114859e894f3c1c13c8f08893b1f3c3e6823c89331f2c3e4823c891b123453444958ed2274a249c23b059d07f60fe8a6e89231a6449e8910891f08bc168448d8d8a2c54361447d8376)) (q (ReplayFast.packedGroup 6 0x91a1e6c3cd048d1fce18587f290b73ae475d84b71d423a9242cc85f0cd5215e65a8217196d215668387fd1a110c2666082bf99460e4a084c2bf02120c22429cca306b629bc6618cc5109632ac64682ec90a33784427cdb71b951e8665a87a1196d212e65a8209196d212671484311c5520d653682470eaa00e43d4482b9d2a3a92414c0a50219208e1bf8390902b3374672481382d60972407c5a90b3d1cbe183872e900f341c3ff8d088a9b38a42a68e2a846f08dc11c821c900b08ac116821c8fe335c41a08d728e5f1cbc32247eb8fd61fc2401c3fb023104ce6188c2f026604e412347fb862204323f8c7f115011fde7108e368feb235432f4087810e19623f9c1b3059d033e02b80ce89270c3424941b78c1206dc31547ef93b6278454047e9860e27323f3ce990fcb3aa475c47e38c1a180c25386f306fe13541c847e185d614c23efc7ef04911f761898a7e8fb3339467d47d78cda0bca3eac2cf159a0b523e9c68305e51f4653486791062199a3e7ca710b9205fc31247cd84f62b1413e47ad8e961a223a8c23b0ea11ea65368651157e07523d2ca6d0c2a1d5432847a394e20a1c0b98760834b069410e479b88f6031c22d479986160b6a3cbc7670ec608f23cac15f02f619723c9c15f033219723c8c39915ce0e723c6ca7105121e2604e827a8a031d8c280478794d219d437f8434899729c43a584ca8f0b253c4a8823c8f07207c3bcc769102d136e26d8b1d0cf91d4606887508eef269c4d4824885c30b84534477594da08143b8c03d039d1d86538827f15560a02292ca6f0a4a110a252c76913be275a251c4a30949033e01980cf033a194a3afc81704761d764208a708eb70cf410e8161095608fc3acc1790cb912b625784ad04391d5e536853f02d6072e0e58acb03991d561008205048d1d4e06e847b08b51d4618582eb03360b6a3a7c0a30116158a3a4ca6d007a081432746a98d520bca37cc92314e51bc671c8e1d1bfe3822373ce911d450e967428e5907491b8e7178e4286530ca470f46d19c0a387a366ce051c311b2e6ee8df28c1736cc6e346058c161812364cd0d1a411b1e6868d2687170e2c67b46c599c233da309cce119f90e061c08cd08c0f324c65643939926329a1c1c35d0de238c21aec3290dce386a194c3290dc6381a194c3290da237d2194c3290c26377a194c3290c0e3722194c32906ba0e0c1c98d7886530ca46da435d8d8a0d743668d388d8b1b0c3658d228d87195c3648d0e8caf0e2c3638cf887170e2c3628ce287170e043618cd287030aac1c58cbc85570aac1c08ca885570dac1558c94805f003c006825b00aa114c017443f9056001c21f44c3917219b413487c10d06130a2ffca4d0ea517f652686568b57292c3d642bf857e1be2184c2bf183e0c242ff8c3686d70afc1b585fd184113fe27f85aa8deb13fc37a460d8c1a1bd23a2ceaf1d7d1d0e7568ebe8e833abc75e473b9d5a3af239ace8d1d3d1cc67468e9c8e5b393c1e7472b9c4e38f2394ce251c791c9e7138e3a8e43389471d471f9bf6384a38dcdd31bd11c666ea8de88e2f37546f54715871e36fa193cd2d064d1c4e69783268e23341468c470f9a063462386cd051a351bf666c8cec8017002c66446fb8016331a37ccc1f06d50afe37c82bf17e91be65f88c0a86cf3c441b343919e1e0d9a1c4cf111e290dfe7878f1481930324658435b819232ba005c0c9001632ca176c35b192d032637c837f07220e2406482ed18bd1be61ad8c9a8def0d6c64c43679e260d9a253cf05094d16ae77a85aa8deb3bcc2d5462d9de218b2379ceef0c5913fe76584fe8c1b3b2427f46039d8a18322f6cec30bd90f3e73083ce8757397c1d544e39cba138c3018e6a89c7138c73c46f19c2e1b9e70186e39be21b466ed86139b8a181e1948db0871f36041c7438d9afe0e321c2cd7b070918166bb838286530e4c30286071aea0ca46c446078c0e365a302c6051b490c9e6a1832686ef34fc1bb43619a760d82305cd3706b90e4e36683930c1634d43098d4a8c17182c6ac46cd9a3e1b2e68586c999ea1b1e66f86c5999e1b0e65c838b994a0e061558c9086d730d418442ab8bfe0aac1c5838118ae30cc1b542ab8556320a2ffcc1d0bfb2fc460342fd970a0bf21e8cb8305f90d9e1e883670bfa3c7a1b3c3671e4d0f461e885ff0bfa3c722ffc3671e4913fe27f8edf0bfe3b5227fc4ff1dd118363068edd0bfe3b4a306c4ff1dcd17b62f68edb0bfe3b422f6c4ff1dc90f3e1e786031cdd0f3e2718e7c87570eac3018e6c8757138c73d43a5874a180c73443a589c639da1c7c38f074a0ca46c843a58c0e367a1c7c6051b590e361c6838f0652363a1c7c6071b390e363028daa870b0e141c683291b190e363038d9a870b18146d4438387060e141948d8a870b181c6cc43838c0a369a193c3270706184c6a943838c1635821bbc3cf06ee184c6a843778c16357a1b0c3ab06c2184c6a743618c1635721aec3a506ba184c6a6435d8c16356a1adc35b071e032462d838486b70aac643430986120e341c1837718b10c261558c8485fb0d842f682fd06ba0c241ad860c8c7f18fc0208a688d773954729892314e515862b08a708d6b0b8c0b582628c1f38a471583df0c1d0216134808b01091ace13480c1013e0212349ca6d13be1d043cc45d584d21a4c2ea45d784b6) (q (ReplayFast.packedGroup 6 0x58c0b689391c2a0f9c1f58e211c6e392c1d589330e6a0cac14c844501b10cae2428a690d262c342d9870114de13dc48088cb088a3a3c01284e509ae137c4ef846507360cac18a4693890a29a421a86670e0218fc53784f711963a3c27284d709be1a4c232832b0735297e08980d907d529761888a6e86572384109832a94b31da44128a5894b7008400c8d1d13de1da415e8825022615844208a5994a2205a500c5870ae209840358a0094af210440b48cb9c523bfc70a84171c420d5471b8ea11195280657c8a490bf6244c038816307d6015406c8a57062229ba2fdc5710b0e17ec52d82e514b229a22fdc5fb00ee2964500826094b701c40b185fb14b229a407e80cd07d529664908a7294a31f143e1823c855f30c4617812480e301c42c38571142e173c5228a5105ca2be452482b5055e29a452b8913124229ca52bc48502312956524890f124229ca529c883127a2432522c06f1489294602c8a6e8d4f28841bc40718ae2161c2e786a70ae2161c2e7807700e2097417282b5055e29a434c8a508d4f098c29a825f14d201bc3538699055e294608b8a9d0225293e4418a04949b171c431866a9497375c5798dd88dc71b8c1d24a49915629ca464ca7f0a92081c221487799961bf43968cd719d21c4419387150e3613d439086bb0dee181c77f8a7119e61f3467f8ca11a2a0e4c6948cc106ee33541c68ce51b7633ec6e78d111bca34946fc83611c1a0e147108db71c6e372c7258de1075637dc4998e090e6a387439d8e330c1a391c25384e31192250426a8e9b10ed291e44482c4948b01dc12f459b8b2a2bdc2cd4a438d721adc2904a3b8eda25844e54a39927a28ce490891883ab29b40ea8a9903a528b6458823d111224323ebc7b30d0a1f5a336c69f0cda1ecc40041a38346069c10e4a2b94e622ac3204a1b8276091a50bc25d00e2098a509ca7119e2186c507ccfb1a2125265348c0512911f9e30189330fcd21de7548876807300e4506c20503ad282619f8754940b245c58c890c809728640254a03809629ca18fc31f111219aa2afc2870abd28061728a68916322c445a823c93ff2224458890e900322d434282f28c2f341c684861710022a02308cd170c2233c467d49fd87762ba41dc49fb94e20c3414585bb014a09f24fcc63b055927de42a8807049127d645389f39242243a4f8c0d513b127be1668d1c8a373ac4759850d0a3527b653682eb0ca108864908a72843f087c1108a7e93b3028432c49d78182030c10e498f8a2a091c4da898e93a3119c53f46278c2a189c12349c992663a6207ac0f501e609724e3c08f04bd271628a824693871ae435b823c93830434556810e93771f1c51c8a069373106c574841887a721041e944d980b213624d5c0a508350b8641086790ccd023e04782e0934b244c19b857293471eec50c8a0693431f1c51b8a069327000c21582469323058c12e498f800609224c6c86f0cd509ee538827f154a09ea0fcca6f03f22a6c0fd498b85ee09724c4c16309d1261e18c8324930305b4327497b814a043a4b5c11100d20432236c6b908d91f4e35587d292d3120c05284148b731bfc2dc496784ba02b41304965827e091a4adca6d0e7e277c3044959867e139a4a9ca6d02d6253601b81a7039925261b588b8928f0e54578839c9197392c39d83ab0c1a24cc2538e9911923aa426a88779d72180c379485384de09223f1ca73143221da176c3d1194629bc5368c8f10960bb46558cbe8e5b0f4442946218c421f8a35dc6bb0e590e9646586bb074917b631085ec89c71aec27146f787a21bda302c7f10c090e163f883848d870f4417e86c31a4d0e363f8838c8e2b1fc438a435b87a20d6a4a2c3d105d903261e880c887170f4417e838a8caf0f4417e865686bb0bf43f883d106b9250e17e83d10d863482155c3d105fa0aaa1b5c3d105fa0daa084c3d105fa042237ec00b0df90ca61e887f105fa0ca2306c6210c1913fe31084fe8deb188437a46038c42180a39ac8cb0e691cc6465873087571aec1d543cf8d7639441e7494191963a22499c8cb1d1524ae34e86a10479241e186869a86a70d4c20a402b839a00ac0e94901835a06c410e48ff85ae2adc16c48f98a3a345247ac9d913ba2a02478ca6d007e0bdc3ab404b9242012a476c0350f2110b668382a71a111096212842d14fd23ae17281d0897b171425e48e998621c1c61748e586160b5a471c30d018a0b521c0c2fd07a2328c1c048e1878a0f1c53f40ff926a246207dca6901f62a8407f46498c9218e415648d582d600fc29f81d691a718746f248d18c3a3782467c6211d56216c3a286f50c06231e25386f309aa232237dc0d105ca17dc0e8400b87a21bec4678ca1119a231c00548cf86b6002a466c84b1919232e73f89631d010f46629816d18a90bf646582fd0c7e0f42465ca6d07a2010c17e48c99e2e0d9a463c2ed01911a06355868105e523160b581cc8fc303143f048bd946e257450348b99862048461748b78d561ab411e4893847a14843a6844a90fb015443e488792a6281a43ec0330ca521ee587866490f31c0c3828a8090ef29cc1a0804b8cf21592018c0310096194a264c681099121d60d9887386220b4a434ca6f00ae29bc2aa817f03620c92430c92b14e5217e01b8652810f025c043470b8b6a16842cf47098e161c24540485d8166) (ReplayFast.packedGroup 6 0x59c3274b0b847a22c43354b098b8a18924a4c55f05010dae583836b12912c1e5f68bef01bd2ae66738cfb15712c1614a868e955b02945564b039072373a57fc08f04b92bf610e8afb8146105257bcb010b312bd63db87b9047923a625087e8853b0f6414e88e086d70dac08488e918352bce1a48481077d2bc64cd8b2b13392bb62d984350656010c17d81cc94ef117453b4853885623dc4294aeb86aa17244b443d79bae0f5c6ec4ae986c234446924ae5845e17dc1684ae3838e3a52223c2e3088d23fe11188fe8a0729b4171816b0d6a00ac0e98a170162140c4ac82468097012c5394ae182c213a21b0ca9b06c1181654d860486ef2a6c1bb471395361c4a193ca9b064d28e634c8a3890a7214c1234adf868a0ce256dc9eb13a92b6623b812902310246048808303a52b5e18582ce8ca7036c029865295ab0fac2cb4ad1915629ca567c93901c901b620f806d08292b36171879893031ccc4c04ac780b21fea560c6971042205a55fc9570e6d2af611a83e90142021255dc6191c29205668a86110c3620520a3c059020d05160a3814509dd1e9e65a87a7196d2ae628e8d108b4f169c148498f932a2ce44cb46e79d6a3adc2a78e8f0dcd0f367588eb3136e263a082cdd71bb204141e648279036209c5404ab5800a0922559ca71061a09f4049827695630a1c1314aaf815e13c2556c30d04ed2aae1718a1689af026426b4aa985160a1453f4aa7836a13f2552c099022d09ee0c0844a82ef29c4143817704f52a761df8a9d07752a8e2aa80590769274623489d09543285c30f82468c8b1d3432247b58f6a22f228cc2ff0a32274a53aca6914ea2c343c34a9b9a660bec69840c98192328c6554a979bde37b44558a72931f3ac44c78eb2952b1a7c196413b8692107c09d83bc8177097405d825e8ebb0c5c16d82d304461d724adca6d103e256a548c05908fe0ed2547c207040629fa546c66f05e52a2e4ea8b1f13952a2616385e50cb927ce14a89f2947b29244f98a7286c728f41b14a87948217044ca479984461e623bcc8410d2e1de2542c697102d2a0e0e38a7d9c6638d430c8e150d9929ee1318a1701620f6253cc3210649299e0b88a6694ef117c53f4a7594d219d437f85b294d7037443a4a67860e175a4a0cd070546342224cc88911161262168c2d115660b5a3f4c5a90b351c464ef87e88e1b1c443868d071a1233fc6798ae119e124ce44589cc8e6b0b94398c22f05b5055e0b181568d771aec39a43cf879e1cd21c2c3cf0e610d861b0838486b70d6c66140c98192331239ac9330e69138e4998e9a871f138c7178e48871b0e343f8838f1b81249e1c68dbc90730e346dd44e389c625021d5ce4d0755156e070892685ff156c53742fb85f629b417f883914d11ef63de8769103e1d7a526c1831499299645389a290ef060c43b4a2b87c228aa46ac2f711a921f6061887c8ea317dc3a848b58f7219c4354479583321e52272c18509c91f4e45a87d2931f145c4c74239847203841f185908ec71edc39987630c89181e37b860688df19bc342846e905b248434c89128227026408945878f66161a2abc4d30aae20b421a4a639116222411e4a618a7a14e453f4a5f9c960eaa52ec96312ba165252dc1b100af015c3294a018a860a424d3c0dd018a037c1ed8a68924f038c10e48cb94da18ec4ad47378e6e1912449c9a710d6266243bc171113e21bc526480191c20e7a3e6c5f70b3109c649382708e5b28941bc46938bee28122fdc4e50479179625484ab0439161e33888008a5311fc22d42198432084c53f44e582fa05643d8889287b724841ed44a581aa036410e411582262a6c08a40718d761cc2033c06714da05ac038405b80b629ba184c9211225045e0898a9d022d03f6534808d01f90ba6445888914a109564a589eb0949092e71981c79282391c27141c180420064538855f01321f320a5ccb50a5232da05fccb5043232da033caf9149217ec48788890612019c0a580710496095444681630bd60ba417282dd056a0ac453480bf060e29bc1f58a7300ae19bc329863f0ccd02fe524890f12260cdc0b180bf024a199431f802f07d502fe5348485111a05ac0b1816d017e29bc26e893f12620fac2028057077a194c470863f038e09e4332860903821fba26ec05909b90c26033814b00e22be452485fb1226121419b890f111a058c2f582dd07e20fac21283c7077a015c537424f8f9a29c2033c5710b0e137c2c3857100de2be45008a490bf6161c038857912261214033816309ca17d476085fb1402023c046832b0b0e15e457c8a4912261214487888b1112019c5348a5b17de0abc601836b1bfe01c412783370c3a36bc7148dc302d63234216826d0bca33746f78e3f0b123bb449c86dd0e02385420b830909ee0d54750887689cb135c1848317022603641f544df80e601ec130406f80de01dc13044d780420064538830d0ac10cae5348435161a16ca184c5f51d8217ac2f185870af22be452485fb12261214487888b11122804033808d14d2296c03882af1bfe093c030808f066e2234216826d1c7e1624776857114b229746e18ccb090a058c52f8e29149237bc30e8daf0bca337437e816b191a1cb466b8ce90e2225145f78c0306d6181c1848cd519ca340430887130e2a1c6c27a8d2906ee0e346dd8dcf1bca37e470687270d76)))) (q (q (ReplayFast.packedGroup 6 0x29b418c80a50ba609f408784d38eea0a1414581290a8629fa04bc1e5012d0cde1a483c307790a2601285c5045229bc2b38a69124229b4171819b0616111406f83370982244c4468485012e05ac0ea4097953e08140f0820105120a0c04e84d2804b29bc5368097103a025c5368bb914e229bc5cb82e314da066c117831105b60354012481d85c629b40b58757006e2ebc11a8a6d033607540f282db01a9134e1ec8a2f048d025e5388a690ace2ee45b1864114de248435280971225034e5ad800513ed025e5368ba9111622245288a9f090a223417f82e3033608bc16682bd10be034c42084c909a60b14560816b0b522d3429f874909d22d442bb809681a729b40cd888d10be0b8c44486a5158e25ac05380a1151a0b1453189d304d6150410e85af07b20ef41f580d31339134e445888914a21a94420893f126213241628a6313a6205c3a6881d09a52ee65378b4d0ace29bc1178a6d03360b8c534892102d61d5c0ea803703ca078422280df121e223406a85e5133a19742524b4d87ce0fa4536819b05c605ac3ab81d5006e078454483ea8983243c260433792420cdc260c0df0a61009653682e302d62c942f284c10049284e6738a1292a729b41718952953327247768a98929b25345364a1399e2284c67d8b4c8ba3107c20d83490ba12ede6928360976b091c1ec836c9767147c6738cfa812f2ebc2d484e712ca0d2404b82468cb3022432c4965883e01b44b24bb1869e10525d5c03d07920e6a54ccea90deb3ae430186f485130a242af83d9145f0d241de412f825e29fa04bc089012e1962270c96312ba13822d6c2230b5a0a2c35a499d869e0ce2400c5b50b4616622d3c37110010be617c85a690a311041cb456794de2eac5368b7c873f156c16d415390a22dca05cc22f14da0b8c5aa85a902d6254c2f284e703a603840a182db0ace116c0a980b90d6a052453b439d873e2a641ce48f58bca203a269c9dd11ea134c517899c975f16a40b5853f0bca13a25d6c5b500d92eae536819b14dd2ea64b1894b174f14fc5aa4ba584522c223f2c0d701420432310c73b13921f943104ba392c625745924b7d85c608bc5be4ba18a2a145c123487381ba21ca572c2e315c92e7e2f287e894fb382c70e8dff14f90bd617a8650973b1d3439b4b9b813604525cbc94b172d2c6e11f8b1a8bfb17f43234b9994321ed2017c035005d2e5e50a89a081a30f8423080d108b5289605289c0931316a44c44a1f944a287c54048b5847a1a0e34188b48d97257451a89a28c17182c3654b9588c20e5a5c9c55314dd0d764b5824685fb0bf41ae8e150c321b8a5c8c7a30ba52e3e00285b8971b02641234b8b8aa629ba5c4c1630cb92e1e53189f4955b2ab453848678c7a1c04201485990ce21623cdc3e108c21e6a016c28b050a00b23bcc7c70ef100b653b802c970b1f145bf4a3d87c228f22b3c82115ea0b8c2b341a9835210d25c1c0eb0ac121466e18daf0c3a21425c0c9210ccd2dfe3428a8c96fb0c441b44b7b955209fa5bcc66f0d061aa2373c4ff0c5a1b9a5bbc849048e10ae714842b1c5523466e18db91b96234207fc89d01fd264e7148e2b1092264c2a644c98cde13225bac15f04392d9e17d882516a12d6e68382a31a112c1e04c828095ef298c49c891895371d2c1244a9784da092251cc8831471280e201863f16b610d24d7c8ad1179009601281cc922b38a42138e2a919f26bc4d98a8090472d9c11e47f190c6280a379c89d126a2452373c4a709aa208a2d0cea11d4a1b9a1e8c6f309a90e962d085a514fd0e0e44e893910590bf654b8b0715ee2a6c1d287f105fa0f441c18e428a4f149c467438195ee2c1c1c046218a4e1882365ca970d951b0e5838af70d851c7e54b871e89eb2a5c27a438b960e2bdc1c54657960e2bdc32b435d952e2bdc5838a9b06b9250e5838af712850aae58382aa82132c1c084451f95ee147a37ecaf70df9002e57b800b19b233ba194ca9715ee2c1c54d8328894f149c25344d58a4e13525b9ca971bed2dc657b8cd696df2bdc66a4b6d952e37e2016c39f005a04f42af4b6b85e2080c0e94b1396260e7a07fc88301fd13ce0b585a909e52da633c882116ba06a43334b5d904218cc5ae840296cf14843a689948b3b16842da859c96cb16e43674b1390c22c4a400ca7710011f7e3f687de96c72484352890e96c300dc0174b5f8132043a5aec63f16b721841cb4b5982c219725abc0370ca52d560b585a909d103fe49086a501fd231e35288168deb149c37a88c696a714746784b5194da05940ea80b104c52d3e0038a7e969b344c66e86c49697277c3b489cc969324f44418910968f0a7c53f48279262209a363c6c706c12d16536803f16812d0e5778394968329b40b08b3d8a7e073259cc9df13a52cde09f80b5048d2cce4208b2f8f5e1e0a595c36f0f212ca62408190964f292c6e145278a4e3bfc5208f008a4f149c53842a79a021842151c2a70546091a592c22f0fd12c860d08a6e963705843ac4af7999608c466648f994e233cc67f88f895870f842e2859395ee164a278c4f1158613b258cc12b021d2b8e7198ae2910b2724754487f90fe221411e41ab861a129416a41a58356069258ac6c90c0918fe31f804314d92c4e02186668f1317143c44b1199ba14746728a0e8fab0c3406e87d4961f16a41314b0d8eaa) (q (ReplayFast.packedGroup 6 0xbe41b88bab14d228fc17187570c7e00dc5d78235138a187c5878a1704ba052412383d9011e017402f85a7000a14541ce80bd016e2bc44cf8923022e1d2c43783dc8177110405c8a6d14de15242ac81eb087629c417f89030a7e0be41148b0102d616a4047825f01760a2c2d34441804a29bc0f5843b03721dbc3b68a6d164229c411485490ab20dc454f82ff1206298c2208a690cde29b43e98809086a12343c3870100861ddc19d8af10c8e17fc330826f0a7e2c1a220c47f103910ee53481b9004a0bfc21d896d13a510ee5348b85148d02e605c81ea88731fb47584281824a2d7a05cca690372208433c837114de2a7c0128a6d05fe242c4818889111610d4333804301720dc459082c50d061a542c380a714e211fc18c8631021a043c220812517f502e64e9853f0bee2b9422b819b087210ec05c819b12da29c4171879883d729a45378a9f0372009453682ff16c60e0c352888d1112222c5e58c190a7e2eac0f58a6d0372009453483830d4a2d8c446888911162f2c53783db183a0bfc4e985490ab22a7c4b68a7104520a040f48b08850329a446d88dd183e20720f5c16b0b52139c5e3819d03d607a45d78269046a298c4e28a710146043c1408a45050e157c1ec8c10978f29b429f85a902d6139c5d586a5153e0bfc5e385a914da05ac51f8b8505c6208c0e685af06ae00dc1de8baf07b208d450b4bc794e20c643188229160e00dc5d780a3021e29141ec8bc6938b05ac171874d0c3e285c4e28af0960f29c418c8a6d17560e6c0e783c307b207842af8b0692db222c44486a5170a294453186450e9a25b45784c1f970a208a60eca6914de15242ac8a9f14da06e40128b21058a2e1440ec81d14e1306653486a5124229b4170804305c61d5a60bc88313952f4e3d7881684ef09dc035827e96272c4c1cd41519a221b1a0a1c1430a7e0be4114837102a216dc01685a705e22c3a432cbd30abd1b0e205877710ca09221b0c6c306c1305611d830d06d10b861708a68982725ac1ec4c099272244a47fc5a90bca1652428c2e311fd115e22b885095cb0bfc4e5853f111a0e5a0dcc1b914da29bc0cd8ae496ff29b40cd82d702d607944fb41b994da06e453787e0898317145c841b9804a29a45368a6f03362dfc18582d71812152454f8383088e0b8c49084c1111a269c242814f103a29bc0128a6914da066c5bf830b088e036406a8baf05c62484260888b134e037c4ff82ff0371304607783bc978f2f1c1de481d866e2072607c69f0d4608f2606c3d9048e0d0c1de4b7f94de23c45bf4a4f926a293a5bfca7114de0094534892114da066c17f8b6105c614c426080df01aa269c444888b175e06e651f88db11ae208c5bf81b90ad90b5e171822f05ad204e2d4881291cf17945aa466391ce198a605c51f0c25302649a88830d25301e34f8a628aaf155c53447d58bee1f52600c121020d1b9e30185ed0dcd2bde490869915ed2ffe30184d4969f022c2f247d584761f52549c36f1339263e46e88db131d2196435860190ca1802327c915169e183a321c1d31526193a176c2ed16dd03462fb80d08347068c3214bfd8d6e298a20fcdb717c10126024841e87bb16e41ee85b297f70f641ce462d986204ac61744d589fe17b4253862d071213541b34ba189062e823d9c17d0f652d8606c8b6097f30c4416d4bf7840a01d25facc2f025f04b40974bf3951a08f25f8ca41146e2fba196c0a706592fbe1f085928d931b2430245df9d623acc27b85170a2a177a1d9c3b313392fb606a80d9094a05845444b1b83322c6a5f5c1e504ed2fa618c810c8e8b08ec2fb85928deb00dc1cd4527838e138c75485270e8a3a54747854f0de92f9e4418b3a85eb080c17a4b9d89c63aa2068c47906e203421acc05b06b11b265dc86c89603252c2b289d28f631ec45ce44ed89da2c04273460b9b5e370c30e860a935b26b443c41a98352199a5f2c36b0fc2300a5f1cc8f14da2f465378ca310962f425f0cdcb16e52f7e186844697bb284c28e8d10884f38a47158427085e29fa59eca6d007e2cf25edc54109e12f26536853f12992e5669483768ee329b45e4877116ed214e47083bc886310c442942f98bc2117c17c4b0f82d62c3a50dc03f17290d4e2e0821d07d60d4a024c06d0092286a5ecccbf16dd0e861d083969677273c59d89ca95fb0cbc57e4025804a15545374ba187d22e8257dc3e915f51a0629f84f28ce319c43404b739bc22dca4f6c03f13d92f5e18c8334804b00944788a6e87430e841ca4bd5845217142704bd387aa2aa25e8c3930a3d2f3e119823504392f36035807b13712eb63aa8bad151d2f2e24283a912261be41ce47b38d3e27ca042c0a301091a063d98680920f0314483432d8f660cb25e4ce291c562ddc2178427043d2f1e07782469743028420a49a982f218923f6cba11d651cf63a589a90e7a196e3f6865a978b18d44ec4bc3830207f25e0c51f19cd2efe12780eb0abd2ef61ab899497772b64554456592ee25d42b24bb98a3e1b125cbce291c5621244294b518c5a135247ac5c511e92d366dc8dca90a723ec4294a2f8d8a2c52468cdcb1c3a159e6f08b731c110a264688b72812f1344503402594d229b4490856714de009411485c505121a943208b6312262234242809702d627de53682e30336075240ec5c5045220740b98b08903b) (ReplayFast.packedGroup 6 0x5cc141479584661e5244cc2bf119a2f6239ac05906321cd208fc11f092d225644c8895075121ae33d867f164629c2205c687081621ac51f88de8c93192411e4255910609524c0c5bd14fd04de09b8074915308a42e2859690ef16f459444c1898229c23f2cce5141e2eda187c537061d0afe30382bf0f0d1dc62e28ad4837307cc0dc45ff8bea03142ff412382362a92073c0e702460eda39ac48314491aee2e9861180a20f244fe445b88f2116a2ffc1b306221cd22fecd1106ed169e3fe8ab5054502f66188c2f025602f229dc963139502f615780bd14050ea64cf8b1d13350e8e5388a3f07510e862fe835880c7018c29f8a6c839b0c443f2414d914a22a4162853a80c729c443b8b8b05fe018c45288a9058a053459d894b1116298c4e98a5112f219120a6ca6f153e018c43b88a511520b145388a6d0bfe2234441888b14c62eac2908a510c8a05b42768483066e18442ff888314de2a7c4468877113a29c403185a714d2229445482c5111629442908a630c8a05b424183370ab21a9459888ab14da208433c82e1017618fc0cd83c507460e844c081cd029a2eb2308c2e30b521d5c01b8baf046a2a822ffc2ff00c621dc4528b8b11520b14536853b16a916be095824689b7136c53845a791e229ba291ce1d1b72293224dca5f0d750ece6f2871e87172c5430d87d284cf126c2e0859683cb1f4c1c58a8880c729bc55c8abd113a22ac4538063191e25140648a6d1096328c6558bd919d62f945f18ce71a021844005870d19e2169c1bb838d1a3a2edc49385f71c7e178c7768e1505c6148c760814f033614fc0b589530b5e2a0c3b881e103ca1de42228267094a12a41d942679b86155430e8dcf1d421c64469854f0e3e1c846d78db714fa1ec471086f114be0f3c39d860d06ce0f443018eb91d52138c0e38e331c3a37fc704406395ba29b4171819b174e14fc0b585a912a615dc2f28a830eea13b40f2844500be018c13385ff13712af62918a6f0aaa00b2248c10906d6306c2488c0495732dfc5374a898c362c52541ca6d05c62a0a4f6c9ed14d92a0e0b581d28f370dec3cd464f9c5610bc32746f586ea1bd253ecdc30c3a2f82533c0950439231617b88c485a30b8c40282d091a336dc4684a4d9b96159a1c4c00316b50d9e1c48366948320844634a138b8a0fac2cf4793886e26820afca6d02be1e4a501cbf518610eae71983aa82bf057c0f081d293e308bc4a1c0c5128521562ad84fc90a30c2c428452990aa179a063c0c70a5127664938dce93570fac4ec487d87d227c233ac87d01820872331c6750cc526a62e289aa90ef2e4c43b423f94e2171411f89a88f0b1ae435b89c30f0a0e46431898c86ff0dfc1c849c58632029423d8b82932b171457d496d86e214a24a1c2eb03362fe2494c1090725242e6f28788883f107c70448e58336239247ac10906d6237660d838318090b1e1638368919f1ebc5604877805a155453742d783360b5a433c19b16f9219674b8ea51d76180c27f838906ce2d442f684b71d6920763688a829013013c03a47ed99ba33943098bdc8faf388c71b44d59d6a13523e9ccdd0cae2c545a980b6853b24e4358891285370a7414d88e08ac302642b0469d8d3a2e123d9cd071a1217bc5a34779802e004c5444713904a1de218fc17103060c7a24fc1550f65055e24f822b02ad0e36389838c864f0c9c1c647158e261c52253c3270e290e26253838886ff129c1bf471f96da1c7a3d8cb6d1c1d1e265b68e0c86b70d6c5b840c981922dc21bbcd2b06ed1e1e6608b6e8b9b29042e68a708ebf08a447a46ff84621d7a361c86714d11ace4538a388d4f2c24538467196d629b2330c935090a01641dc465982aa299a323c171149918c645486708a8712ac58d42f992a21ec2061c54305f100be061802e8183030455e45198a821462280c7c312a21d34280434d80b60d32302ca7d14e517fe03d8b368b4f2ae450941a7834e2d820d1c23b03450ea63a683a888af08d4045825c8877022c35943dd85ee204a1e9c8cf1d650446027812b02210ea6538868707a50e762d4859483730fec088402d94da00b45d4414386fa050a016c02d11e229ba016c1b9004a00b407f8a68812b025432c41eb92521a9a08bc19b159902e60ce8199043902de4a18604805b00b44788a6e808721dc162402d837229a4352839d03d629bc2a48559004a29b417f802d03720bfc05c89cb14da2c8451d81eb06e227542a08a6914de2a7c012867910422d7405d83a9008629b41b88a6916420bfc51f87d7058a21bc42c89950e9624841ee404394e2045c0c1885914da0dc453488210cf202ec4908af70cce0f74021826f063210ea016c0b7005911066e78de48877115c60943dd94da29a4410867901760f0c3338b69008609241368b0d07b10e7653481b90d4a29bc2ac854903d60bfc0dc80b913aa1504536802510ee0dc44e582c5073a29a45c28a71045219bc17c837117562de440480bb14060f2c43287010dfe1ddc3618af104de06043c483d8873b11fc60e4143833a2d5a08bc9cb16420b14341830b0c620a041ec40bb962629a205cca6903721a9405c81eb14de15242ac8a6d004a0bfc05d80b7005b14fc2d4816b09ce0be41b88bab0a9215645388229028600b4587824f05e2173c2d380bd8a22143c12340b794da14fc2d4816b09ce))) (q (ReplayFast.packedGroup 6 0x31453482c905760adc1b485a9133a284c538892101aa036406f8a1704ba023c53781d5104a199c31d8bab124209ac5c4815713e60a540c088831112298c4898a5914a22a3424283d900b21f6c1dc855d17460bfc5de41d585860b2415d82b706d20b344ce8a13018a29a449080d501be29b43ab81d506722fb431f875503c2199c19f8b07101a1a04077813d17522a744f58c1697c30b345098a71058616a42cd88a717312bc62908644867329b429f833d0d02018c015824701de04f45788338933b0b244ce815d14dd267606c80d5043a0cf41f3899c97bb14cc5c5852e94270b0c16680d90b52284c2a58a6e8f5b29c43fe87ac971f2e3c123475f87c21d7a506c03d14192f4e1a7855c979720f41984b6991062da2156c88b05592f1e17f89eb13f91e5e53881790d4d10de0c08179043a09a43cb823d086e113a5dfcbe30a3d2eb60b18017179e16a450b4bab8bca08741f58ba5867a26725cdca6d05c6072a39cc2230ec1196e39c865a914703241ad89450dee32845f28c8c83fb033401a88a283f729bc0fd8a9f03f92e4e1148534970b1da40f14b5996fe0c1c5ac888b03c52dfe4af888913a92d66183852113a5294e5298dc31b5e2c0a54bc7a1152e215a37dc22f0df5295e3e38a5691df17ac43b42ef8ed20a6456b8a6e85230bbc148427191de09c25aac04d020d2d1e2a2855114fd128e10e84a316b12ce6100816703ad16be61885af185d13f648084fc8c97150429981e28c7318e432582ac80d301a41274b2993d6272a57bc4a10bea2c92569c1810e9a29c45d28a6e959b1714052831901d6043c03c82468e630b8c39844c1959a13024c0c135027e139a2dac5b5130117462e285d08c8729b40b382010c85217653489210cde2a1220bc355082d201e28e880714e11ad62d4822f0d691fce3f9885c86b70d6c65a80c9128a323c6468ad3196d0cee31f833a868f29a40208346957b20845aa447d838211f24e2c9c514e1233e5df8a70818f0dc406345af8e0e16ba3c2c89d0f0922ee44e8af68e5f05f439748a380222ca2447c159157921964f58b3882bb003c0ae46638cc629ca3ffc865168d1de642088ce8d97228436546e9801e1de22d3c88d111d021e1f482450196021a1c3c3170dd1033e1c380ce83d720dc0f5443b8ffe169a113c22708751a76451869c8d07228c341431f91760c7a553c01d0032215a2e4c023003e215a20bc5c9082d21765538c16801324fc4f4800886cb13bc42e81d2812f0d9404b41cb839629b2510c9e51501287650e8a2115012df617f89d296f30f645b8c3bd153e0efa5b3c83706f10c3e446830e96ab20945b38b5490bb00ac42e4b6f94de0c442f84b6d851a097a3a3c47f00b225aa397c7470e5d085e1238755042e0c525b5c9eb12962a2a438c95d10e12da6358893d01c92d864f58a43182d078e0f189ce88cb11945afcacb03e92d764ef803f14d92cde2aa8059166e2a8a4a4c94914e12d5e241810e911f0d5c44783b48e8b0f843a2499b94e21fac3d784da90e327ac4418a8a8ae7005c00883eb0b8a10522aec4850ae62a7c1de454b844606b40b187588a53121423d891083cb07942948b1488330d5c4388418869705dc1a544d99c6a071a23eca7106e60c6423e4343953a0ee40278055048e0d0c10e434b86e6152c235801d069511f62ae83d909b10a1e143899a835306a423e40bb80fe02ea1a5c177048e0f641a58a9c83f3229c416417594de1d54123817503f12d563ba824696a7229c320404b94e6229c02542f185e2098a5a3cea11d2e3a942d08ebb17fd25a62e2896896730bfc19083b5166f2bbc1db41e3967e27320e4c1c903c62662599c19b14dd149e3c48e211c6e1c8452f83cf1c123874719852680f301e4034841a960b298c5824b31843a114c594c90100ad226637b8a6f194632ac44c4b2399ca23e46808814963b29a433c892108692c6e14c8b3896271a6460442f585ea29b2584c9df13992b8e23f80dd158d28be4c98ae28c9f193c714498b82362e6a05bccf3016d0f4e1e98eb091c7027c5f446438c8629b245ac08b1315215e65a8cb714de215c45a46e9814e1ba4086462594e205cc31248c5918a29b23f6c2e50446238a3e9cc0514d2306c45c87d28a3f33745388cf30a3a28ba1b0c36b0dee32ac5ec83930a3e1fb466e865706c22d4c3634b07834a14dc297479394321e4a580c6b115412abe1b98aae8d771e8c4a786ba931705ac4c54afb9156229c4544af191562692572c1630a692b5630586cc955f06cc25085530bea14cc29744e9955e13a255ccab904392b361148a70957b10dc3224ab9979e275c04a42c786220b1a552c3b901d20ed2232c31708c92a864208bd295131ac45994a858b720caa4a7c3c3129d278e114824e83d7278c0f54a838cde0caa526c55d07b128962af899a8fbb29c411485b70fb9283e242847f01c91f76145827c818f118420e80c685370f0c1e4829a8c571e843d38248860b207c39f862a85430c143ee429b85420a6a4a7c349077d0e464a7839094071a5c60245af850216ba4cfc825150922d6107824688030c64200415d82ba05bc3bc487f86ae19aa147c28f11c1161e49e887f01c915a612383d900a20f02288c6b70b0d0fce1f988b480cb0194086446583020c92152c51108c90a8615282a1048d142e28585689337) (q (ReplayFast.packedGroup 6 0x11aa23ec235179e11ae19e8bae88b31f2c2644449925a2472220c37b0be614ba1f8c1d508b50ed61b981b301550d2e00a801317890c9653486a505c10c564538792851b21ec2d9414183aa0502129c7fd051a29c20ecce2911e638aa0d1ca6d13be0c520a0c5f7022d04d65af8324821729c42e2822902161894537410b8696370c33a8c0306d6042c4128b171042337467981d914e22c4437b80c919d623e41bb83b504a6373c005870d071a11246ff8a730906171411482fb0c3a379409a847d14dd04d610f84f518060dac5388141034604d47508ec11c2a120c53885c504523bb41f88a710a3a3374601836b19e61b1c5f186c487e3054c2938e2910922ddc02785a911521a3452a83f108d5094e538851d19e6249c3638be30d89087e6e1861d0e3504d65388aeb07c22b4452a88fd0269068e11487e8828329c42b981a31d8238542418a710b8a02941148eed0ade16044dc8aeb01d6137c7508247020a000c02784f504a629c42e280a5045227bc18682cb13f6178c2f5811904fa2b6410f8aa9005219440a08b6e84a72edc22c89270a8e38ac22087b111f6388427b872b0de2297c1e7873b0c1a0d9c1e886031d723aa427181c70c0a182c5f1851e834729c42e280a504520c340ea827d03460fa42b182530b3111667608bb7124e151c2208526876b178453883710696120c085882104520bec5618b0f08b20a2c1da8a6e8bc30e0c5394547977e0a221a5ca7302162da41f08a71069617cc2a344499c7e11242a3ca7104522b0a22ac33f048d1126538810b1c7e29cc2f98af9069611642248455014a29bc18c87dd076b29c42e280a504520c6402c824f02321aec19b82850abe04a42a485e08697220c4f58a39029a16a445440e985fe27ac1908525076a29bc1dc80e90ea9042e17d834b0a8e29c411d85c5014a042c06c80d514de1e5c34845478a6229ba235c88d0a8d105e4418ada869729c43ea838314e505de0628a71061a08ec4b480a50b8a120c1a48ab318322f94123413594e21714052848304522bac20b817706aa29240338a55111a0f64235834b026a269233aca71018a0c3411486bd0d821afc17d8675033629ba33ac907182a202c5358675070629ca33ac483014a17145f28b8315a229545248a730dd6223444586a9160a09ac33a4be5823a013c08c4a6b8ae60e0c53941d994de07646478825191a22645f241d9857e0dac60181d914d60bb2611c2bf06d6300c0ec82ed14d7209437d8a6e8ee7066c23141db83b6328c3b947818bf229aa3b9ccb517f504d609a802514e507664a281d917b2328c65541d9857e0dac60186bd0d820bec65a8cb714de0bb44128c230f021dcc06080c5045e118c0ec890103b62d24241834f03c622341da4c238bea0afc1b58c03104a031443a8a6e98432c8c5ca48d394de066c4694c1f94d21a944cc4ad788f21aea132c90115ad05560b8815504c924f6446837113e90596242893d138102b65368165015a098a36dc6db099d30762ac8876983329c404e806b04f92ec64698a6e83a7074c53649af942a26ba585c2c513951e564378b0a895f12bc3ca4adf8b2a258c2508b288e3318c44908b048e2f1c5c38c8b271b9d1a4610e83eb176115ce24180a5069e15ca1a2c34515be04d4348439386d60e4a078c0f1020d17862f085e914fd304e08d809b0231261e537817f130d28ce44e8a3297f732ac5ec4a8394d2248434f8a82970304241b58c1b0d32301259fc88b0cb128d6010802317f5228651a88a1140d26665c08a68932f266459f89968de724843794c1199fe34522e3c62d01a501ee2e38b0880d701ac03d841a82eb2dbc0ba4c09877a0edc17f8b42952f1e9c54b4bff88f2253a5fdc479086d2fe649086cf8cf21b3a174cb4b05d20e723b0ca730df2229c4894091815a02443b04bf5914e0c225f6c48310c92fa6072892111160a544894aad94e217145564ba9969614045314ad195a22ea25f0c77707512f2e4f5888313a92ea64168a72892b277c24a4b79914e2de25d1c48114fd2de64908912923b24744894b43911a0dcc59d44c585fe154c262481990322f2a469c173040207ea1cbcb5d0a820e5a0e9c03d040a1942056c0ad0162074a3edcdc3124e373c38b88d309ea1e24710872b00e21cec71b8a5f13923aa475c860309fe0dfc5a885ed1d6a3a9474a81c71c661f6c70e4b3d8a8214dc4e944d789ae29c2551c35115452cd64128b198ed2231a583c66d058a290234ec9210d3a298c455417b94de0164537817b0aaa0c921cbcb43072d2ac64208a58951b008c00f8a6d02ca1d544fb4a7993ee08145364a138ab20642132c2c50ab9024e2a089df0ee9020e0418265012602c40fd43978a822d741cb41059b86041438d44419b860414220499d93960bfc19247db9b6e1f6a455c911166a243a17cc76d05f1203617f8a788fb729f470441d583aa12a425584a489733ac41e684b9142d1a06444888b15ea2944538866782d22ac22aec9eb182d10de1b88b78873b1da44cf433994da05ac59e42c3886e0fe20eac0df05860b340ea888d018a03745398a69124227d448788ab07390b260268b1883ab075453942bb8fde1312059c5410a66274a055c5330aa614ba041c0ab010607ea054c0b3015207ea15bc39b0c7e01fc33241d597c2035406c81d502c62eaa0eac2c3059a) (ReplayFast.packedGroup 6 0x29b417582cb0671031e0298c8f128a032417685fe80a7014c651835a80a7031c00582bf018e03d466e8237094e1c5468e8227046e129c68e805314de0592113ccf1044e1ada07aca710d8e129c38a8d1d03b633ac07a889902120dac60d8251180903d607a84910212226215fcce90e1a129c38a8d1d164615c42fb857903b608bc15f876918361a5c420899f0f861f14282836914b229bc00082e506fa0b1c0608900857f042415f8a6f128632321bec03503620df43294579980a0dac44c45718ae2042444c45719a3a306c5b48a728923306c5b48a7281eb03d453742518d6629ca113c769113204241b58c1b0ef230120b2c1b305ca17d40ea879880a708dc2538d1d0ed21c5466e80c7092229bc07a8a891836163c11380c7094e347412880531492220c18680a502ca2d8448642518af216042b882cb061a088c05282510ee1089e11385b101ea220c186876900a602940b28a7316c203922d8c5a90bca22a22c7c109018a22e411182e50f32045c0d88c8d057e33ac1538ce707023014515822711fd09460bc875904a20a0a07ac0c504460b942fb8c1501ea06c420e822711fd124666e8a731432229c3da423799ba031c2ff858f046e29bc3f685f711061f8464682bf06d61244602892114e50da63268658846f2a2460d81091131076e5388cf30a3a304207ac1ad0f31031e07a8945019216c41728675046e03d44a280c9001616c406382370bae29b4544823703aa03d44a280c91836042415f85ff0e2a1adc678865114dd031e66e8ce90e1a1c5459182bf02120dac60d8c051846032466e8ce916460b9411781db19fe33c418680c70d7a0bb20edc0c919ba33a4591822f0212306c420836b180a2e041728d15085a25041ec82ed14de2c6402c83110f861f14531865706e211fc1b481db077119d65388cf30d8e0c34111851d0e2a345467f8ceb057e031c537867511ea29ca360ca7119e2186c60846bd8212306c420836b180a2e0458c87c30f8a298c32b40c78bee0da406381ad14dd195e1b58c050212306c35f8a728baf08dc07a89450192175c0848c1b10820dac6028b810f5e0b94520878316420ce22ebc2bf0bfe33ac38a82a717a2339a228c33f00fd08de07a8945019216c468e84a70bfe163c15f8657046e29bc0ed81ad0fda175c2288a91044e0d3c10e45d7835a175c2b988f514e5175e480822707d508de1b58c05111a0dc41b78b8114de24041138a49121e248453940f581ea0dbc11b8c8f0d7a0dc44468c8d0d82323c44c83710ed22234084836b1702306c6028841133e1f0c53980e513e61bbc2eb46c18d821bdc1b58b81180a29540bb88f514e51b06537884b17b2328c65546bd8d7a1b0467585ff0e2a1adc5918cf119ba2a2439a8a6e8d7b1af4651835a846f1bac68e84a70b62163c11b8c8d05d603143b98a6e81eb03d453746eb99460d6a363ccf314e2002c28e870e8d83328c1ad46bf81ca27cc37786588d7b33ac2ff88f90e2917fe0058ceb0e1903d607a86f7019217fc5388cf10b1e1c5444c86b799d633fc40a46a9941223522ffc5ff191e03d437b80c900162264675870d0e2a2c8c47c8cdd15121cd234ec6a50d3917fe07a86f70192002c68e84a70e1a226467545b38eb62eba07ac5b30d5203d4651835a81eb042460d8c8f0ed22e041b58c05104a1bfc646803f14de17fc4f885eb0bc603d45378059062203144698483014a0cdc40140f594e233c42c7884115421c5440b8cdd0f861f146748a6319fe2e1468a85411a0e0a6c0b585a901ea0e62354c8a30cad19d60bb879707d5195e68e84a7018a163c186869a8b6732340cd8a6e8b630dd400681fd14dd163e6788a7100161c3c386861b19ba33a2274c09b00f2043a251c47908ba1aec2a481e916f5123e171848e891706043a68a6f14e20c2c1fc40b78cae02da1b2c47f06c911b619082ff14de07d4565880c88cb29bc18b818108c90c7618e848b14250e2e2558988816f0e2c05b436580b2238a18fc015001a2f3c45a431593b618a20c8c83b133500ce352803314d229bc4e1826b0182114c0fe8baa82bf0c742de85e9032100ce33a87c7006626bc539403382be1da4536853f02be1da45368b2114de1a94019418380ea091a0afca6f02be0bfc3548183030a120c251895d0cea037c5f6835706921ac4352846d14c6268418f8a69139a16c41a08973131615041b2831514e50d96060836509d205a42c780b509cd0d96123861106ea114c2f28988816b02d429a415f8306061453184a312ba1a945348a8b11e100ce53686a900b20004241895d0cea16cc5348a73115a268c4d085b10182231417b816b00662f3c2f288e7043a285c1b2815f01cd1aa6251895d13d629bc35b88810d521a9453446b7894625744f586b711062c2a354ca8b11e1128e25186a514d1128e2ff8a6e862b1adc35c8314834b069425146758d62037c538865114dd16ce2d986a514d1194602c8bd68bc3306412345b394de1ac451b873514e112ce417867282df29bc2aa817f09920c6402c8b5e82b7056c0b784b30cb915be020803f0c11158e53e8a4b16e50cbe1978a668a8f037c35282ce8a4f0f843e6451f87860f24260431b86363072180c4690602280226fcaa70f4e034a264ca6f00b215544c342678b52099a01bc21d006e2cc21cfc015002617dc1cf446b802a))))) (q (q (q (ReplayFast.packedGroup 6 0x105613c852c87ef0fdc0c0873887630c64414433586320cd2120c37107921baa07ac7df088100462a18459002200da009c453001a004c1f58a6f111a29c412080a306e2093c4868bcd090a105407583af076203d2244c7b70eda2902076c81101d90d9631a83650439083e137820f0f5511062ec824887432dcc300435b932e0604236412d9b6e04b21acc9eb0ded0d361358b3086772f04605433588f629c411f863510510c3e4538b988327026c092810e825b16c430340ed862e016c0768a6d025a064c444830f0db221043728335152a29ca19ac521047a09ac3b181810d4a1ef41fc86a5104211640fe8b1d14e50c3e0ea8889066a0ccc53880a70bf62a54539419782ba1162096c12d14e5063e4f389db139d04b63528921025a21043768a7101ca24644538758825b0c5c0768a6d025a1a94490852900b607540838829021a0e1c4b5812114e2028454a818f0c7e089c0cb85f709ca27ca0cbc121031e02840cb8901000217ea0cbc121031e1a9449085290ed2016c0cb85210aba2a2c1b886fc844f12a42558b30832f27d4592412d90421a942fa81b3147a2484294805b094214cc0ea810710520484538818f025a14cc25089f517161102096c59d09ca27cc113837b0ea6110458e845d08be04b45a3419594e202942e289e281e327ac51d40ed81da03c4376835a81e30e8407686a5147903b653989210d4a208402d819701e21b6442086ed0dca1b3c3198a71152a063c076846101e60654446819b160a291c42f826b0dfe164422c419588c22484352891081e30e844108a730cf2016c18b819701e2307c0c786a5124206541ac865506060cec1878b85033e17d418b81d50e61065e4108a730cf21fb43528921032a065c36c88410dda1b94367863314e22a540c784bb111a220c531834d04d6075452d86550606148419d81af0ec5065e1d0848906e2065c3528a731242065418b805b093e2d8c45282c503c60c3c19281210e6d122624485f70ea5122653989210d4a065c294819b104219e43f6831700b6127c0728b630912229416281e30a8218543aa844305fe28ec4f9818f03aa0c946008bf8835f06bc22c44bb92421a943a8891087431a945398921032a016c0c983590caa0c0c1d08483062e0cec3be81d50f1620a41c38a71152a1c7a1d0c48302421e5a187c18f0f1e0e82090c9210d4a20840908324832f29cc49086a509761b6442086ed0c6629c40cb84a10bea0c3a0cbc9210d4a1d444884195832e065436744bb89e6223429b882114e619e43f686a5062e016c24184bb04021ff431344bb862e016c25d47fd813627043fe810e89e713cc1bd85f30ea513ce53989210d4a14a441086790fda016c072880309121d5429b84a1067e251c09e84f29007016c18b84ba89130c5c04d89c109121ff60928b1c8fdb00fc31f8c1e81e303b407847e589562b821d0c3a106751f761aa8483166d1cde062810689f7254439b44bb833e12ea27cc4f909f604d23eac1d51a391f36421883b143d07de0ac817103ed1f2e4538a068d9329c4679851d0d9104860908bf88f6b187448547b18a3a1f92395c51d15d10a266dc8dc30512372c70486011c461cac1c28e371c721e6e30c8e151c3910062008a7080ef121449a80a501d501a603b8068855f0abc42b4799840a014403a479783aa13722c0cdb70b011b3e41086ce815712840554645847a0b1432247938622051a3c4ca7107b209f447043638bee1bba116c9e906c5025606a822d01291e1e5388b8d12911dd6536819f0a6e1dd23c1c53708811d8670a86048dd7118437546079216181c3adcb271b9516ee0fe821c804f029401344518786114214bca6f155d09f604e85bb052e09f224bc3c3067e0e6a098c131092d1d662e287448a5f17d4250852e877f0f1423a83be8e5f248c230868e8e3f222c5788a628e2f04745aa470f94e60a542b646fd85fe07cc31742a591c20a6c15246f78a0a2a2a1b5c36b0f0e328c1c946ef81ba0c441674135826a29ba2dbc5b70b7e2382375c03b0f211b1e58a885717711b166058ae90af21af628e84ea8d6f29bc02c831103e51aae5dc88cd0a491a0618c897a8ceb066c428465986e22ffa32bc2ff0aa6274a329c755084610a454745978b820d545d041f7925620940fb4305860a29b2277c2950c810cce02c833289d733c45dc43fd89de2b9c27543f587ea0ff42cb464d94e233cc28e8cfb0bf9184e2d48afa821304243c38ca31251031e37e80c68c0f379c3c446019bce1ec22ffcde70e3d175e6f287b08b63249c6e8458f90721c5a2c0c8391ba10dde68983768af3344c5db40c9819233a22b8c0c919d5002e064800a87030e04309452587021b12248c38119cd0dae1b5860689170dac37b41098212181a197c635065d10c60c484310c01121e118868088d71ebc58340ab86e602aa22cc45317550f8e355885c835f0914245415f890e057a0adc1af02b50e7e122839e8723229c5cc437d86de2e921b4c4610ec10d6e1f08ad083fb0dd40fe434b830a1cba19cc7c9111d0c9e1f1834a85db22bc22c428d851a29a2163c01108d50afe4f0892516cd003e0078bac84a3227c1c8415d835a057210cccb5043232da11bc93911622462113c5f30f3505965018c1a81eb1d5429240c78e1a3084193405380a6031c25380f514da29bc4f840f59a3a) (q (ReplayFast.packedGroup 6 0x117c1b884a283fb23245374191842206420fbc7950479072e290864480d701ac538400d801a26aa0dec6a104ed06de0fb8a6882b708cc0ad410382060e020c1c00d03f9048e0be833882070dac24840f7858e2ebc05c86a881cf022c08140998a22298a025c4f50e4d01060688297002201043b6876f14e6026449c86b10d0628b2020caaf052e29c40258041129600fc18c888911162bd400882eb01ce29cc44e838307e60a7455f86f9030203dc2368495167a09640e540e7852e026639a8a7080830a5c53880410d621cd2020caaf00220a5c025888d1112222c53689df060a252c24a89e90cae0c5440f873f036e2bd40ea895b102e29cc02083f315a62afa020c1bd0d5e010442683c3060619841ed8346808306f4020805914e20c6409186af109a0c0c2d58347041e085c1fd83d90305012e557894b161229b459d89eb03c60bfc14b8a7100220c64190846d030205cc0258a73051e1edc27d404b86322d7445586f9072e29cc0728a0f12722704073809900950a5e00882bf052e29ca15fc2f900220afc531851114e50afe5578b3b00220be402c8a73051e039450783111272219420889c080970fec02542978a22010a147cbfd0f0906460c88a7082ef29b429f849702ed09f65348921064909ee2f485bf06390046008829684ef1d9c4fc42278906016460941c781420cca0d7cc1b194624a20bbcb0d048d025e7508e150c0a1b340e38e951d4a216c30184ff06fe2d442f68eb50b423ac475980970dc501b623b811e80270b2412340118026004403689df170a22243b4894b12662bd444681d5103e1cfc2b78a5b02ee277c5c2894b03aa13945d48bfd165e01642418a73070e1a520bbca71061608ec13985e50a961162036c013002201b4538817707ce0fa42dd81fd0bca152a0bbc013002201b40bb412183fa1162036c1d509ca2a243c9805909060c444e080a7014207f453984590d2a057453183fb170a0cfc2a0838a8027004c008812114e217143a281d50ca208ec1858a690d4a1da440f81af0a8201b44468889111626f457a8a4104e629cc58e892105c2089c36e863f067a0d345f4406d802629c42e2874503aa19440088a7314d21a9440f806d163a039436e8488835f004c008812114e217143a281d50ca229a43528769103e2e14446888911162bd45208a73163a248417086d30dba18fc34a8be914b6148413581af089509ce13483f904f6298a113ca690d4a2484170863f0a3e0e6a090ca6903aa1a9459784e504e629a43b4877903aa1a945978317066602843c985f714e6048431f8227164909ce2418059070e09cc0368a7284e7298c34a8a72838b0a3c1ec409d8f421e9c2d84011802229ca039ce1504e50046536819b038a004c11d81d50b8a004429f80a307d216444dc8593011e01cc2f585e30572194c4f687a914d220843f6406b813a01ac12741c591e207145398a7114d21de43b788410912208435887af0c622c7414a8921148e0b142908701123221643ef86d509b509ce37881e11c41096e70a87291c4237fc09641e18bae1d6c30041df8bd230720e2ca7314da120c02c81d50ff6066c05081c514d229b417581a7168a11620e2ca6d03360754188873109061e5c090863f00b207543fd80a114da066c15c81a709e506666188723185d0506290823f04b60faa067c76913c2078a04bc9b70a2e264a048cc31185e18b43918b9680db29a433c892103ee27ca009c06d0c4e004c536876912ba0c540688a7312ba1eec50c87cb146229a43b4881f03aa1a9452088a7163a0afc328883d0e0a025a036c627002629b40ea865114e61da43dd881f0662211430a86b11432257418a8a650c421084514893109a21fbc1bc40138c4e004c0a0405798321c1c31f804b87b21e641234015869228d2009c62700da033c539830f0f76171445386b100262fd40258921127a066c5b1848306160714445822f002a29cc4538013045e012c1a0862700da033c358830b090624f418785c50ed2009435d401595821b7431982eb0029004e0cd895d14e6189c06786b100ae12141178a6906d2120423a8013007e1eec50c87cb14620c3c2e2809114d21da4478409186160bac30a862104e60c5429f809105ea0e643d283a50f120274180824f0b122f3202bc19b074e29a4009806d0c4e033c53987bb061e171402b8a690ed223c202bc2eb0c2a0664444888b045e005601f853f08a2077c0ea801100ae005416141df8a7e2ec401f88350f520bd404e8c1904ee09f40f081df0b1215d44fe8c1d06020f144644199914e28644ae87cb1462066434743a78616189a009c627019e1ac453988a712ba1eec50c87cb14620c3c2e2888d0d1e150c00981a10c2a06664e589e50841033e0ea865080db189c53986d90d6621c453686270db22da453486e507c2171401f8461019e11e429f8791143611441d683a7067a01b42b48afd0332190a372c6270db20dc45b446d983aa1942367c54307d5195638381188c4f29c41878a728ac736e46e585628ba3174421286528c43229c21089128c2b1eec40c42539a12094c68346078032006c1eb442194321f2c51484208bb336bc09645b1956a215a2cec761038d14de52f8eed0c4100be0ce802e83c307845f544f396821162021ca47008512ee0cf8782888318fc3d4433594e20cd21abc35717c1) (ReplayFast.packedGroup 6 0xd8421383d3080a0c8c6ff835887a7167c385840d07a509d60b4861f07f907fe2418b85133a04341c387ef030209d40ff867e8817102c2428bf514e5102e0ea831100b225ac0f982ff0576282c53943fb94de0fec0d881ad038e1162032c1ad06220f9c252806512010fee5378a6907f60c44117854713ea29ca1fdca6f14da0c444ae8a37038e0c0416983fb090622345378311045e016416980d501b21164135815d1712298c0c083f907b229cc0c98a8287f703642f2430183620c020e3c31101aa071a1fccbc7177a2dc21f9cbf514e50f4e4708b7087a312145fa8a7283e707cc1ec83b8878f12841da43ad9b5e3a3c12d80711c2a370c6d78b031d423a3c6db8153060a01cc7048eb11d66297c70e89b70a2e28bc04c43619836300c5348151016e0d82027ca6909ee1b0c417883707a5009e5388223061a02942418a690af616242b98b83004e013c06f84a5150609ac5c343898192002a0ccc199172d0846342821084372c541c4821a822704a4554411182260444123404f809e04ac5ab43a7871e0922092c2fb15fd044e0928112874b0e3c2dc43a385ce23821cdc46f11750e660b6871e86db04a453f436989ee12e417d86c2803f29c41868223003e008426b8ac90f0d0d6621c87da864b0c94539421b99ba177c27b8aa704350d3666e884908560c9436343398c3a0eca0c5ccdd18060e4c5dc818b14d10c96129894113250b0e44e8a4e857f17f435e83768523282c3e54227929a201428140b78332171a048cc1b180629a43fb82591c3a38242b18091016d079606f8ab717ea2cb44fa418b83ca06240c5421b9772201c58a420d8bce1492100c7430ffd062e66e8b150b8e02da0c3c3110e8d05ee1ea836c8207306c45c810282730c440bd41378afa15dc0e84131840a080410382030ba1001e00388f0819b021c22c40758b4a0a42017c8851d72180c393824b00e23a541618ea509a9001e0178007030601d4065808508b101d60c1823b061601d2042c5e50a9501d634d81ad07d6021422c400794e629c41c88af714e21394539802f06d20c9468e8ec106b2370c06685f70bd6178c71f8631045a298c1cc8e8f1b5e187403a8053030e000c19c871b02e222944af8719160a2a2c602891b123e0bfc4f2834d0ae20e6c3608b9516060ecc00381310e4e01c41d18e8f0fee297c15f823306ce085c3018eb9110a3a843ee407586b201d475087dc82632ddc3278539078e0832003ceb11d660f4c2898007026101d630e802f14e603342fb8a71064a18c42728a6307323a3c1168e3f0bc617ac1ac8dc31d820da468e813902e222944af8719160a2a2c602891b123e36bc4f2813700a601d4651871b066215c43608b9516060ecc1cd872700e21cec1198367042e180c75c888514be0e8c3fb4139805e29cc06685f714e20c9431884e514c60e64747822d1c7e178c2f583591b863b041b48d1d116e0c1c2fd80e503c624e449889e113b6385403a813702721c84038873b04660d9c10b86031d72221452f87f719460e6c5fd87a1018a00bc1b4822717f6062c10d43a39c2a24e43438a3f131a21bc46188de873736bc30e8dc30ae21b045ca8b031bfe242a10dc0050c55062e192802f031619dc1a68c05124220c431d8b64827318746d780530e3637fc27a41379d623acc27b85df07a626cc02883c90076001c41f821b026e146a03ac7eb064a0f7c2a68b970c9e183c21e8051079200ec10a879d073604e403a439992961cfc51389df0e22218c4be8a8b114a260c335413191c214341e6851b13a2109423a8130819b08bc01783a3019a0e621d1c02f11d50e3e49c889d08150d6653884e514e60c941c785f70c620d621c7c38f005e060c1cc435986b2161c3568520873720fc339439991d6032c5cf422797f6215c1888226845b211c49f822c869b0dac1a64397818a118a1c7c245048604821c0c8a510fd0da64a2834d991a1f82198c33106d50d1e76086028527220c59441c585260712106c20d0a150ce62728a63060e0ce2182cdaf025a0c120dac1b3036a078a19ec83f108e2a02157cbb9055e1aaa19cc8b70c910c9601780c506220ccc050818306020b942224301835a116214bc91f10661cb2139c15d07f503de4ec8db704b6372c0388b730e7601cc180402f805e2aba04cce8f052d01066ff8566805f23c45398011005e24e435880d101ca22244458af50d06298c1d1830b0a4209ac54487bd030609cc22c402f805e046c02c809b064900be01781d506220cca017c099008200bc05080f681331cd404c430582a60c120c8c7690aba2d8431c8520813301645368a73002229c43d78511147e13940ea8099019e2e144ed80d10672121449689370ff61fac053886b0cfa06443e68433020219a44c2897f15150ce60ea8a3f00b2227407289170d72290c4e181f710de230c46f8483014e1fea17ac86b09b6060418b81fa8437086c384843e852f0a5c42d8603042e0bd41b34331919a2fea182ce0904ee3874038828f06090c960ea8506861f1fdc182c73b14be2a62181c7210fee01c429b43018466297c1bf87e7042d0bd627f82f38e860afc25b8ea085d73a5414b42e19c660e3a161c4e30e810afe4e48740852f2724755428f9c4638e213bce210e5109667108e388017002c38642339dda183210bceed07a1084604782f2841f))) (q (ReplayFast.packedGroup 6 0x145ad862d0a49019606c8084808f035c06d8bcf11fd0116188822f038e2e7c06c81b105a500a601480270b5229bc571822f0bee0842014c483005100ce17187728053020453486a500522234455892114e500a65348a6f01020a24536882503aa0164188810d014e08bc3cb86a50b520ac412982cb0572178c2f5888b111200cc1e4812b0052049c094804507721e442a4886114fe10d4047826115520aa45388a3f14a20bd2019c059062207544b58065051229b41298769104a06bc08680a7045e1e5c35285a914e62274490830900660cfc12381690cce121c1318a71054602c451f82f4806709d449b8a6d00b20f640198c0d008e15241528963062a146432b82b713c2105409742a594da13c41fe854102da058c5ac860904d20a92158ca6f004e0164040831103aa16a4117821102190a9631f8b3084eb05a413a861f09ce258c059428983360a92129c6a5115624845394211882610242cc41af8bea0f1a040c22f14de0c442d48059010225ac08780d501b2058c22c408194de0c4401385a900b229a4040888d06ea06bc06f88ab124229ca0d7c2530219020604083c914de009c1008b71035e009c2d480d501b21794203840f0d1502060138a6f062216a402c8081111a0dd41088a6901be22ac4908a728423094c086408194de084404081ae84a7071c20984090bca1a2a0d7c31100b204342f585e30b52071c18081af05ba1112040c22f0b52016406a80d9056a179413a8c0d00660202108ca6f004e0802042c0d5010a1292106c10919ca300c5348cfb15d215e4129820c840308bc18881c7060207865cf80d905a5020611785a901aa036425289010bca02045c4419d8bea21d204bc24712b200ce1ec824701de2dc2017c3370f46091a013c02714de00cc53881d50ca1009e537803314e2009c0528ae2804f120c5378097035a00cc5388059005e29bc04b819b004d00be1b7802e812f120c0198a7114de025c5ef81a701aa16ca04bc21112ba29bc0198a71063201645368027111a0dbc545880d02f200be0ce8452804f00cc538822314de0c643d1803314e229bc18c805914d229cc6ff83370b5e300c2458cdd019200cc0ed83891a3a2e541c6821f1b8629c428e8cf3183632340848ce519f62ba44ec83391d1e149458a82891d4238fc1088a6d1b5e36dc0a981e11c12182c368828f14be22143a18ec10c3a00bc30c8027012d00be750888519e6306c125802f04023ac475989b5152e328c17e421194de06cc53785330aa60dcc297419d894a238a019ca6f006608440b580590b520b1c24182a5033a02e423e831105c6097402e805f02190a962d4853f02d60754171822f158e069c506825d00ba07fa087c5cf148a043a108ca6f00660b8c2988a6f006605ac29f819b05c628340d380d503ff0b8c0b585a9045e17945d78a1703e709d422a41af88260842040c16301020ff2054c34f10c9019617f81f2808f19845528046806729b4537805914d216a4032857b0b0a162c2c485f5035e00cc18885f7059a0ae416580a90f8e20940198769102e210c41d831112ba28dc02c88b3137611240ff85a904ea0c442418059021a25ac1ec82a48153120c0a384e9015222344fa8a72835f29a45378a6d0b5201942c285890bea25742bd8a3700b20c441588483035d0ac624181c709d20c0415885850b120df424185f712ba162c2d48059056a037c252827517120f640c083f9111a27d453942b189ba02a444684531516057417f8865069204ee1238045088502a609d82b102d202a41fe42b192ba28dc1ec824707f201145e141af80ca29bc53685a90b0a162c2fa831112ba01640d7810d12d60acc158827507b20a94545841110c90ace537831100b206bc086806514da162c2fa895d08c60b74159831100b204344b585e30bd616a42bd888d04210ace545841110c90a9644684110779084620883ff16e20a941ec41af80ca17dc53480df042216a4032858b056a22cc06f80d901aa12640d78458842327d453941af84d6058c531821104b901962d48a6d146e29bc02c8a6912ba01941b8847f035e1f1c01988250ed20c441178817078e0374571879710860c5453987cb1422282c29684030c7e296c60e83e1039a1d4c18085e508be0b6c16e83d2835f11fc537805910e60734180406594de16a4601848b19ba032460d8c8d02122c8c6728a6d00b23a84747838914d238fc1178311078e3b041fd803303aa06bc6518daf0e2a01942c6857f095212ac18e83230ed207543e3831100b222cc19982b3120209a41f98485021a0174110825d0732243a199c8b3089225744dd87c7166a210c41d876903aa0c4451b805903fe223420543239c2a120c0e3865112d60c042f2845319e20b6c01881f3027633ec17382dd08722d6c2a48857055e17f421383611bfe1f6a032ca6d14de29a41e383fb1b5e32340d7803303aa3b04188822f1c7e3a84191833303aa08bc2d484830622016408680650826167a199c8b3006611244ae89bb0f8e2cd4421883b078e1da40ea8311146e01640ff888d116611240ea83c7062201641e8896b03e60bfc15d8a0b14e50c8e70a81c706020b6c17382dd064622344fa8a728647337460d810919ca29bc3288cf119f60164241896b06663074601848b01922c8c1c48715194616a4747833703e6215c1578549057e) (q (ReplayFast.packedGroup 6 0x17dc0d78a73004e1a646d78b030766248453a83831c2a38fc760822f19ca16a47508e8f19e233ec6ff890b04ee01c405183ad15d20c942168072814729c41168a6912421a644ae89f503f20bb44538a37111212644988b87060e045c45e4073879a0c3a027ca69004e1a640278a6f1806122c66e80c9191a0dac5918ce514da16a430e8ea11b863a3c1c480730ed2209437f859b11d212ac7608daf0e2a1c6c53980d70d8602dc28e8ac3097a38fc1c18089149228f41f58dff1c2a33cc3268a53111a13d467d830512162ba418187d501462e5a05bca69004e1a645368073104a3a3c5378cdd180632341b58ce509160324591804f0c3a370c1c487690dfe23a46d787150e3629cc36185a90b36035c76089631d4229c4678884119f60e7465187c50f860e4c45d8a631c2a2a2c51e82ff1002164c2de808906e200541f8861108ba117c6ff8b5b172e13d42fe87211606242c3fb83850e7608cc1b382170c063ae444283ab1c3a38240a9815104322ee2051c1b1006102265348841073a1f0c3e289210d322fa4582863b0db62cfa039c04f14de16a41178b25095212ac03984bd07d2099425240738b52013c592822f095612a45378cf100e60dc41f085270ab620042de81d108b60b9c16e845d0b6a23842a489fd00b101ce66e8c03191a0dac6728cfb004e16a40278b25045e29b453980d70c3a370c24580c91a3a031c38d8a6f035e3b045918b9514d23a847478e3f070636bc58183b3017a37fc485404f809e29bc5348a6d004e1da43898a7106161a5c41286ff00e60dc453883e1002a03dc2e2831b0982152406e845b08ba117c1078aa90062093c051875e80e7009c537804f001229a453687690e2629c41858697104a1bfc4ae8a73155e27d40fc8315111a222c4448485126212742e286bb166a0bfc262883d057627842688290809f29bc070830b045e25742d485c50636013c1b880b708f212c425484ab10aa156c48081d108b608e4051824d041e02241438283146e0f640c081e707f1013e07085c514de0c2c28e8a69004e1a6430e8dc31806122c66e80c9191a0dac59183891b5e1c5438d8d1d172a2c0c1d981af1d8208bc6728a6d0b523a847478e3f01c629cc49089f5090629d449e81f9127e24c4027809919e6147c67d8b7115d20d240a98db704b62e440398071154e297c39d88851d721b9c75a8ea51d2a167430586c919460e4a04cc88914d2248434c895d146e0bb424c83070f961c7c18a8a11141605b443c833d15020264195877f011e2db425940e3870629ca070ca69004e1a641178a6f14da16a40918a7312420424380863d0d86026417d816303a203840718458821318746e18c03091633740648c8d06d62c8c1c48daf0e2a1c6c68e8b9516060ecc537802714da042470a895d024637fc485827714e229a453989210d3229d445383e106e233946788cfb045a06bc760822f0b523a8474784f7024a29bc14c86ee824b0c540928a7114d20bb4490869914ea08b451b895d120a126453187cb06961c7c3a68a11141609240b6887903920cac138808f067a2a0412f87f90d11049654589190bba0bfc49886111946185c5cb839315d21fdc0a983851c121cec70e83ab110a3ae43738eb51d4a3a5417086cd0c162c545dc8cb5196e02fc0a580dd12da057c109827914ed048e537802714da29c41168a3714d21a6411781af12ba16a4539892113ea0bb40fc888909322e1c49883070f96045e091874d062a2844505816d067a21e4540868906561fe44e3410994e229a434c822f12ba04245398921073629d43e480dd0696074417d86c3074d04264598221162503de1b88a710b8a2b5a06dc33f0175035e5348699124229d41b440bd9c2a03dc181832515d102de2c6854b07ce0fbc2ad84fc81630a1417840ad90161eb2015ca1714d202b40158b8f15d902662018125065502160ea8116808b38743038566804f29bc2418045004e0a22040c03d05c61d5a022c02714de071c171853101b200a60cd82e302d614fc50681fe804f00a453780270ae601943284027804e29bc040804506e20f8424185a900b20c440ea8ae3045e17dc0e6830107e2149c0ef82db1002117c20682dd10a50206646809919ba306c0848ce519e233ec30e8c030916032459180290906385401385a914de01647508dc31d1e0e245348e3f010206bc7608daf045e0c440ea8797038e0c0438a810d12d61c6c05885e30bd6021458183b314e637fc1d6890b04ee01c439d823306ce085c3018eb9110a297c3fb8e29064a0fd40a884ab0bca14942298031033102c630e8dc31806122c66e80c9183632340848b23071233c40408a6f004e29c40d78daf0e2a1c6c02c802909060c440ea896b038e0c041178ec11c7e339467d8ea11d1e2e7c651837500620e4c19b843916b60abc42b85fd06c22c0c19c80f6808b17dc022409999ba306c0848ce519e233ec5388c03091603245918a690bfa0ddc05b8524810b3ac4759850d0872144c093836c810338fc30e8c03091633740648c1b191a04245918029004e3a846e18a6f1d1e347410081af0bc617ac0638b951d821c6c6d78b03076602040a98db704b601cc0388a5f110a02643a18e95046616741b3860b042e180c75c8eb11d66143428a80bd0556149410d408199ba306c0848ce519f6300c1068ae90af2) (ReplayFast.packedGroup 6 0x12bc050803307ca243c252888d154503de4448a7301de303c46b83da81df222c539892114c619bc387407b9106277c2fb85f5093e01ec18388a512aa2814323889113a901ee441849f00f618ec441849f13be273c2ed807b12ae1a8c156889717d1038e5398a27114a1fc2070c01114dd035e06e80df11061bca069c5f7058502f64958bf2803f006400f402b94e20c3453784c910d2155402c817f035a00ac200821c816f29b441880b6817718ec3e8403794de066c09c84a5006d02de3b588ca816329bc2aa819b030e05d2056c66d00b6061433686a500b605c411b40a181be1a94298409d86b60ea204cc4a502310176539810100b901ce189887680c30c4448082ce80bf037c34c865080bb287c32f405b858a1de2026c8db11b2244a014c0190051011e2528492801b08bc006402994e200843c68ac51721003602d8a6914de0034014804d00be29b4023808100c227ac2f9805d14e5018617180b680bf29a4537800d00e6016c014804713d616a4474859b14e60176441814d147101360238b6914e5011e53682c70a7e05ac2d4822f12a62a34171819b14f207fc50b8813044e02dc02f805d048e01844b1813705b20cfc4c089eb061613b420c8a710a2a0ea2014c22f00b629b41638a6f001a29a401480ad0176030c0a183e108f629cc02385f30bd202644b184ab0aee179419783270142023c20d80eb0ca601340d082928133016c5368a6f01020b8c05b404d94da14fc2d481cf157a1fb2023c07314de02ec00680ad00b629b40a189eb07c20134539847b00520b1c29f816b0b5229a405886a517de011c52e8b9f01320554134832701421db40d08921052a0b140478115013a21b4576871d0e462a6c54340bb94de016c0068a690052220c4f58a6d010229cc320849f114a0b1417180b7094214ea05bc16b0b52285c0f98ba6815b29a4537805b001a02b401440b194da050c06182c70a7e05ac2d4877509420b040cf84bb0d1a165419f86710a8a15440a283ef083a29fc0d2815b08e607bc0f8810f048d02b607f8a72805329b429f803312a60354014405b845e016a051c3ed07de24041b1404d94e216a42e288a9138a12a40268334813b08f42828858813327ac2d4859514ba128460b405b801a01cc02d89eb0b5217dc57b83e114ba220c545405b80e600345378a6900b629cc57b89eb110629c4545849f02822f5202dca6900b61a640068a7312422d22042c5b91362021202dc0730b5200345378a69110627ac04c86a5104a1da45158adf062207542fa82b91476033c545818f0a7613842e68a7312422d8c072849f09de184c242893b032218ec0de81b70cca016c04788bf1182041c0868623025614b4053843b0cd225fc4354099801a27ac4418a6914e6248404c85f5093e2a2c5ac8521163e1a8c31d82ad1136244204cca6f040201ca04bc55b04c902164d685b880e700345348073010a29cc5a98a6f10cd02160068a6d010a1284438408594d200340398a7314de02145364089889a0402042cb5310e206cc2fc837b17b901ce5348a6f001a01cc171831105ae14c40f28a7280e729a4539800d00e607945368a6f10e20672039ca7314da29bc0068a6900e61e044384073910621c403989f480f3058c115865c80e7037c43a40658bee0212006ca6f001a1f72027c2dd074500be2578597043900ae1a8836f0775009e50b8abc801b00bc539800d0a7e05ac2d4802714de08bc171819b0d6a2f245468a7913ee204c50b8029048e081c047806100be017419f8981174e139c0a480ef0056030c1cf843708e20a82015ca69173618fc0cd82e3045e0e0c34c8921133226e401585cd0aee171409b875d015900be539800d0a7e29bc0b585a9004e29a40d7822f05c6066c35a8813142e2834047802f0d2e20940ea804f0bee0dc4061873106260a6c05d833f0eaa1fb40eb404f94d2209429f8089183e1fb4538878f0abe2e144468496805f29bc006802f02d614fc171819b141a08bc40986b50b5223942d6830b0162157c2f185eb11c2111c19f86f500be00a2017ca7102d614fc171819b141a16a41178a17035e36bc6ff8a73058e18740138ea11b86013c2fb837108f2123c0178096809f08bc1718813011e29a4027869912422e5c380832a809f16a4117816b05c6285c21c8e8f1c7e29a41c18e151806122c66e83891a3a129c38d84f50e4201c439d89211026023c34c832b0e021c147608a6f0192034c027822d14d21a644fa80990145013e1198367042e180c75c888514be1fdc4858b03172a30446788543094a14c2017c15d0ab500360178a69004e1a5c536882514de29cc3b486ff009e17dc0ea82bd070602244908a7100b2120c2b980a5047e046438384cf065618fc047800d166100be539804f1806122c66e80c9191a0dac5918a6d0c3a29a40138dc314de34740d785f7018e2e547608e3f07061c6c34c8daf16060ecc039830b0b8a00bc6ff83ad00b2120c2b980a500ca046404e806700f102765348699124229d466e8c0306d6339404e86c519460e4a017ca7314d2009c02785f7070601cc2e28a6f061629b40d786990bd6178c11785a90b0a16244fa81f9127a0df4242893f1262026460c86bb153e152401780a500ca2eec0ca40738c3a370c601848b19ba0324646836b1a3a031c38d8b23172a29a45368a6f009e)))) (q (q (ReplayFast.packedGroup 6 0x240c00b40438016004405d809f0f72010c539409f813e004400580bb0eda1dbc53488b10d4a29cc07186791242289c1ed87f50179027e04f8a70817729c40058a690d4a004405d87b70f72298c04f88ab124229ca05dc00b14d2208446380bb01a503a629f8a690d4a208433c8921163a1fb41f284970221034e534800b104204344a586a5002229cc33c8921113a2c7451383db0aca197c0df89370c52040205dca71013f29bc032403d879200f45fb409980b20c6423f8a690a86050c31a821d06ca248404f86550c650046005801114dd025e12280d5059d02261e78024810b29c41ec807702e616dc10581fb03ea0bfc58d407d85fe0d0a03bca7107b205cc0e2827e80d70c2c0d6817900fa1ba201bca710ca215cc11f84a4804b06347478152802f29cc33c856d0112068a005ca690016005c01b8a7109ca009406f869f0d46303c2908a6300020186537831115160bfc2e5832117da071c0a3809b0692240435b813a80af12a41f3837c804b29cc537800b002e00dc53884e514d219e4490832b004a02ec14a890f14d229cc490800b0fa218fc00b8a6f0bee03741f081c706e2296c0db85e506fa0182012c025065a298a01bc0a5002e002c5378a6914e6248433c8057065601ac01280370eb222aa035c311014a29a4539867912420cac01280bb0b8a08ec01b8759147a14a44f982c909ca18941908acc80af017c5344025911a220c01240498b8a08ec2c983e907ce129427e4037814a29a4438893d004b120c0e38196802f002c5378a6914e6248433c86990322005c05d832b0e0e1b8436b86df004a012453884e50c620a540de81c90a42298c4898859006e1f7c265874b034219ea024c3110eb20294489829504d601642418573013100de53486991509005e5348a730cf2248434c832b0e061c1408b819f113a0e0c00b875914e208b4092879f00b900965348a730cf224840058699065602ec537895d072229c418581cb004a17dc04b8a70804b2de458286d50331005e534867912421a64195811707061d64538822d02be0494042874b0cb5002e09a8add14da29bc00580df0065002e09a85f714da29a4539892114de19e41888059034e120c00b8063070638545378a73004a04d400b8ca31806323c1c9815b091615c4536884b0256002c68e8b95071a087c6e181a700b21874188853f0bee38fc2f185eb15ba066c53489210cf237fc02b861b006e33c45d98ae913b21ed40a080491c2a37fc6518c03191e0e4c0ad848b0ae229bc536884b0256002c68e8b95071a29cc0128135002e087c6e1819b15ba069c18880570c3617ac2f1803719e22ecc57489d90f6a05043ee8ea10c3a17dc71f8a69124219e4035861b1806328c0ad8a6f10960e4c6788bb315d236bc427406b8ace38741478a5f079e0634097824a80933a3c03880491c5238ac0b38915085e074c16f81fc80c729b429f819b038e11642a1815d02c22bb43a48193048e0f641a4833f00c60eda01bc48314da069c02c8311033629a42a180a50ae61b3c252813102321c1c0d24017890629b40d38a6f00b20c4429f85e30bd617dc56e819b14d2248433c888301a62d2451e8115038e01ac22c8037002e05740b08aed0e92064c1238349067e043c276856b12c901ae1888a6d033629c455685c5014a26a40b9807700d6194c12382c9034901263fb8a5f02a6092c70e85671b5e213a01bc94b14de066c53489210cf2220c20b8a3d022a2774497893b0aae225401b836f009101a60e38483034e01640cd8a71047e1f3c55686510b8a0294340845303021a4403480e9131e269a02bc48314d22484537867914e208fc08585c5014a2ec41f5848d163a03ac02b40498b82012209aca6f14da0b5c188412f94da14fc0b3803d040a073a024c35514de1554188805909060122016c12f15760512012ca6f14da066c5348a7312420e4445387e314e2088c18581cd0bee2ec401688a7072229a41c186990d6620b4012819d0c2212144a785890af61782016c05902de00b409a8179072229c42c4858500b2120c1d88a93094907361c88a7104460b8c47241cb9062286453886790eca1ccc22787bf07ed025e2e2823b07c2203c25584a9012e156c11c825703a107262728a691242303c05d85fa83471cfc0d141978622016456382c9066e064c06c8197048d06a653489210d3e06a454141bd8bee1a4c6038308836f090c122845882a70bac179814b02a60d9a0bfc3cd02fd059e5348b9716ee1c040b38aec834b29a44908b1d051a0bec22041a184622fc20a9c217029a054c25b8ea11055067e50c895d14d2130c45087bf11750676534888d06e227d20ccc7c10ba9064653488310d850436511810c830f242c0c3418f90820ba20c6cb9d0e86052c1b382170a9e05320c4cdaf083d061e39d87f70296297c1bf888502ff053410b415f831206341c7415b89160cc453741539d760d1a0a6ceb9068d052e760823282930ecc13b41458bfe09da0a0c4f504ed04e61d98720826f0ecc393412f8bfe1c9a095cbc1054d04a65b98e0a824f1a5c5584081810229b2092c701074901960328674824729440e540e188d6038208bc9e1052d04562fb80e4821f069c29f87e504390256171809516ea285a024c6b70a1201241e0410d924a27741bc41098d4627e205dc0bb14d1041e171889d1242) (q (ReplayFast.packedGroup 6 0x3bc4df8a8303761b840c983d9048e005c5b84025800200340088ca3180629cc5378311004e00ac02c8033191a0e4c02d8483066e1f74750861d09163374064815b164634745ca80c7043e370c71f8e1513be37fc4a589d316122df45e38daf0c22169c1e583d916062ddc5ad826d121604e43fb8a5f079e00941258e1d0ace213c57487d9067633c43d3862b00d61ddc218804900ce26a201ec33b0079010e34f896b09ba2d6417f862e806729bc534892105ae178c2f580330ed61d943bd877d13e614ac531403380020b8c00689df12962ccc1178a6f13a62df45e38443078a070c54785a314f500ae000800d14de29a4188822f129627ac438807b1636025c0f0402780020034008822f14de252c1b1847b163606b40d8832110ca2f1c1a7832f07b100460008a69002229cc019804314de0164241833714da1a940cd82e3045e29a42d4816b0a7e009c0154043800200344a58a691106055407884ee806729bc5368866802329b45348a73045e069c171804314de00cc05080d50022035c083804c8023010c5348a6d00020b8c53780a1045e00cc06a8059034e0044241819b034e00bc2aa84af06a612b42e083e7068a026c0ba40118906011c19b8010809b29a453989211156222c1f289ff001628fc000800d009a03dc0be826b104602a410e405b801600040068a69146e229c50a8887093227d2023c001001a002c5398a691242252c4418417122225bc44a404394da219c537403d8e5600f200ace151c3a0054147849a802b385470e828f14be0054012403d89d615e2015c5a905c6066c409816b0a7e00ac506808f07b2036c1234037962a148a015c22f1555005e0018356802b092c0408b768023020422c800f048d002e0058a6f00b229c418c8001045200344a585c50f4607041ec802b14de29c411486a7032a08fc2e28a730016005453486a51242004400b888d08a628f4455848314e202942e283190452265446783af033617c2015ca6d092a2d2c4468bc6803f297c0444017800229bc0e08a7106321e8c1ec848300b200344a589fd066e2f1c2a4855903d2174c24a84d300790046538827b0186004200aca690d4a29c4000822914de00344a589eb1106095451580ff17ce2f2c0aa80f114da2c8404989f30b8a2712005c02b0bd6178c000800d129629bc00a8a6d14e6010c00b801f14e20c2c1148a691242171411f86a700be1e8c24181c100ee0604005838307b622ac0e3898f111a01f2005ca7114de0c2c539801514da010c01585eb0bc6000411485c5038201dc24180a514d2017c11f800d1296005c71f801f1d4237fc30e8daf0a3a347466e8cf3180632341b587d915d2370c4278567091603240ed8b95025a0e2438a858f0b0200b402c8ca30726277c70a80370ae6002c70e8259094a297c08c83cf0e0e0094541893d178e2d62015c001001a252c537801514da29cc021801714e20c2c1148a690b8a08fc0ca805f0f4607041ec80470ae60dbc5e983da803f29c418582290b86007c526802a808f08a402381ab1202093443e401780b2277c538830b0452028c2fb837108fe037413d896d002e0b5422f83b9154a0b741e480850b6e1582021c001001a29c4537830b045229a44a589eb10e201ec58d87f3012e03645cf40178cae0374177401594e229bc185822914e619d4171819b05b2035406c8a71000208a4537800d14d2171411f80a5090601a41c186908027300c651815a802301641b88a71063208a42e28195002a1e8c56b85d30a92044c01e400b9b8638546d78a710a3a33cc57488d1000b385412584d9069a2b52000ca690016004400287af0cda29bc009801715121da40ea8b3501da04242fd85210002018200bca6900160014537801100261a94539867901fe248451980ad11561214188805914da050c031401394d229bc336888d111622242fd80e10246016c0ea8a6d062e05b429f819b0e9229cc02c8a6d14d21a94410867912421fb41f2896b02ed0016005800514da005c3db87b90025005e0058a69000a29b43b48821118e00440ea80170d4a29cc33c827d1242227458e83db0706045c31d89ff089206fc242893700ba0c544b080bd014e2b1c5374017801600445388a730d961d62009c00b0ed2298c0f189db019e29a43528011104229cc33c8921113a2c7451988bb090a24dc496805d14de1c943cb400594e20014008800b002e1db43b78b21002601945384013802629ca00bc011001629a4352801700861edc3dc8a6311562484539404394e2005c0088a69001620840ea88c7062e234c0218a72802729a435288b114de14fc410867912422c741ed838313e61fb44ff8485111a125c57a80bd063201640538bb10502004a032ca6914e629bc35282c70131010e53486a512420e0c455888d01d1005e538806514dd0016005801114d2252c00b8a3f0cda0be4537831114c62d2c53680050ede0b1445881f710de25dc4b8809d16fe0c8427c8865090a11fc502400594d2002c00b8a6f0f5e252c008866d05f2298c5a58a6d03360c4451f86a510422c040ea88c71676078c07682ff064225e44bb8975088611940fb8209055a18dc39e80f5000a224c058869d14e5005e534800b1042252c0218a6d016e1da45a5888915ea231c069800b1296010c536849513d22d2c3b4831514d2208408680111212) (ReplayFast.packedGroup 6 0x2df402783bf15e62aa4034404f88a214f429c854100d616a41a483c304522df402789a5077e2bcc37c8aa911da14d425f807680c71da41a480910786023c539806b0b52114430985410a7214f44b184b5097e2df40318b9315e62aa2048caaf14dd023e4468a7306e20dcc072848514de1cd449c8349132a114c4788089970a15044ef833f0715021e4b1894b02c60ff2042c9cf167614ec5ed408392461184017407d8fb20012039c5eb0ab201ca01ac9d700690116003804480131cec03e814d00120d9a003c0070065020600380328013002410b4031801200c2012c0090049007e004801e80230024008407d8012052a03dc00904cd01e60048af680ef00243b8407580121fa2030c0090b35013e0278b7d0cb100d610e8ab901cd0026539822f001201d400080350182257402b8061111a01dc1a4845117da02ca03bc07500020304537800d801a09cc09040618906257400080c513960bfc432832114de0d2418889010371016e2d484c708ae179201bc2e5045e16a401b8b4f12cd00d60008a6f00c223c2004c0750002002402b8035011608bc537890100bd00d603a88a70012016c02b800100d60b9411785a904ba058c2c1803500d616a4117807500020b9412e816d00f201dc53884990e3e01d4000806b0b5208bc172825d02c609a40908a6e806b1cbc347892101f200d402280c080f301d40008a6f045e23c4030407794de01d403b8000801301e44ae8075000229bc4788769009a1ac452b87c7146e229c3e58a0b001101e65388075000229bc03bc0570306009c2dd89010bca05e403c400990361da43588009062a209c1af407594de17d425083b4804f032c013406b800e00ca034c22515c901760628716808f29bc2e480bf196e32d41098aaf008e215c000802b067e2a9c1a483d900d62ed4287805d00d2119c08f406d94fe27441ea806c80d710a4211806994fe0a842ac88ee80cf0d242288b71090211d45304047808e2abc00082e5010e003c09040638846018a032c11b0019018e19f817a809f150402740618ed20a6402fc2e5072d017623a8ba2809b0344026405b809a1bec537404f86e21142026ca6f000206cc2fb80aa8093049c60d4037806e05a41fe4047800e00ca022c80513220872021c5a9063d00de05780b4806700040d78a6e8063012c3eb807114be1cec442814b029a085c1b34007800e29ba017c89d053900ae234853d0bc601d2013c3e90e9d005608e8014804b38746ff8a731c7e0504147807114be007c442824b0e8638a47158849029623ec0bf8366802f38546ff8a730fee09640228b96802b00ec1e48808802724a446e839280233a3c30e84f7030d0036062879280171f5c3cd828e800b2ba426f803c800329a4000800d129600144468a73001609440088371093e1c42008c00b14e629a44908005111a29b4171837114de0284455400b94e6002c5368005111a00040068371129629a424f8a8b0e222fb4431838080170004537819b062200141ba836f001617ac2f18011000a29bc1b78375005e29a417180a110ce011a008cdc3005e3a8402c848315de1874539886714d20b8c050805b109608bc490888d001a252c601848b19ba03241c48013093e28f44878025164622943888c8f19460e4c19d82bf071a087c00882c51686302417f834908861d541038203012a026c212856b083500464338e3f109637fc70a8d1d007a27642ec814903120052005c2d103aa1cc2002c01104de00145378a8d14d21a94539892100160004006894b13be1da44128501170a125418a8933052a298c077888913d22a0c33781a914b207b40ee883b143900165398001002229bc54680050056370c6ff8d1d1806122c66e80c9001a328c0ad8b23172a250400b8cf10fb22ba42ec861d018e087c30c89d9026e29a400589df004e00c41c18c1b1c7e1f7475085c9008632340c58b4d0ace1f5c00f824b0c161b42012c001001a2a344ef8311045e252c534819b05c61adc050808316fa023c3bd877d133100165378a7300020044546802b001a002c4ef8027006238fc70a8d1d1806122c66e80c91946056c5918b95018e087c6ff8dc31282005c67887d915d217640a087dd1d42016430e83110b92001471f8dff1a3a300c245800119ba0324651815b16462e5400889410fb22ba42ec861d14e617241378a690d32009401987f7191a007c1c98036800b306c0218c8d072602440c5801f169a159c70e8004808729bc539800100222a34006800b13be009c0188059062229a417180a1006500de1258bb9006d00c602c800100222a34188822f001a252c2fb836301ba028c60e8b1b03a220040278bc6804f252c51b88a7142a221c24c89d5036a0bfc35b402594d2000400681eb13be1a64005822d1c5238ac0ec83df0a9a23dc36183e3105e28845ac40178046006c11483190b8a0294512401180160004006894b14d229cc00889df002e1da42808b850d4a24cc14a88890642296452881d5017a120c1c34017800200340088a6f14e6005c015805914d20c444ef80270fba120c1c18337038e009402680df0085009618880d9036200c41ae401794e60044015848300020034537805914d20c444ef801701be1a640214017800200340088a6f14e600ac02c8483066e1f740138a6900160c444a580250ed61d944f98be914c6))) (q (ReplayFast.packedGroup 6 0xc4418a6d0ed227ac3258007006e0004123833f0112021409e807f0182114a001ca6d003600dc0038003048e10e46d78dc3003e213c0268e3f191a2514651804717f629bc000818307b2014c08280751d4202041eb8cdd1d1e29cc007801719e22c0c6ff87d9121600640388009110a297c03b801300aa341c68485ef053e002a001ca6d1b5e370c00f884f191a2514651804717f629bc0008183009a08bc1728007006e0f6404085a919ba29cc00e803b004600046ff84671b5e370c00f884f000a013471f8c8d128a328c0238bfb003600ac537818305ca1f540038053006e041403a8ea1010216a41eb8cdd1d1e29cc02b800f00e633c401087d91c2a000c66e89450192328c5fd8b23002a29ba001cb0312160064038802514de01cc0288003009a38fc40383250f6600442a4821505960af4221402580aa0e4c60280f301820112011c791165622345c280cf0a82276c1ca805b001e01845388cf1057a1f6402e86b1045a0394498861700aa0e4c6028a3d0d7e09ac01a401f8102337464689450192328c002804717f62c8c00d8001005601343ea80071b5e014c01b81051b8601d47508a6f07ae3a3c00f800f00e633c43ec80211c2a008c2338dff0ace009448580151605008e5368a6f000a1f54026801f0002006c0078a71004238540408cdd191a2514651804717f633c43ec803b01922c8c0c1822f05ca001c01b83d91b5e014c0828dc300ea3a842d483d71d1e29cc3c8888d170a033c2a089db072a016c6ff80610ace0af4012805d12161ac41168b0301ca008c2fe40158bfa1ecc10a8014804724c430b4021800200ec539811d0f260e0c04180fa803f006c01b8007048e10ac21c804d1c7e00046d78053020a370c03a8ea107ae3a3c6ff85670062242c581801794da020466e8c8d128a328c0238bfb000229bc0078cf10fb203245918183000e00dc1ec85fd1a0e34242f7829f0017019c060888d01121162002c007000236bc0298037020a370c00d80751d42020465183d719ba32344a280c91d1e011c0268bfb1c7e2c8c5ca8021191a2514651804717f6370c5378daf010233740038001000a0f34403800b109e2ba43ec800f19e1002e00b80051d62000401d801d1b8636bc0408cdd191a25140648ca3008e2fec5918b95160601341728007006e0f640298105003601d475085a914de0f5c7478a73111a1e446ff890b0032002c4278567005e00942668e1508ae020c0064017800629cc0028eb11d6626dc2a68081000e0f344038001006e00740998dc31b5e337464689450192328c0238bfb16462e54581804d1c7e014c08280751d4229bc1eb802d0742009c5398eb11d6626dc2a68007009a38fc01b80751d420f5c0118e15002e007c12580411c39009e025811d0d4a283c3cb4021848e10e421580211946011c5378a6d0002002c04480c1024100866ff80268017222c4448c8d128a2fec536808119ba0082002ca6d0002000c6e18daf0102337464689450192328c0238bfb16462e54581804d1c7e001c01b8053020a006c03a8ea107ae3a3c53980051112222c6ff890b003201c4004888514be002c2b38021109d001664689451946011c5fd804d1b8629b46d7808119ba29cc024884f000a00f40368c0500d224a4490849f183600a435f8159024d01266e18daf0102337464689450192328c0238bfb16462e54581804d1c7e001c0008053006e041400d80751d420f5c7478a73005a0e840388009110a297c005801702522274011860b16c61f4a010c005007a01b460280491251001601b8a6d01023374646800106d60e4c0368005007a018c0818aa719e21ac4010404b9836370c6d78cdd14e6000460287d30c1604a4005801f04961cd46788328805f006c00080070872090471f803b154e0f3401b83d91b5e014c08280751d42328c1eb8081191a3a3c539807f0f220d044918dff0ace002c012801f1c2a207444e802f0cc61f4c30540378102006c0008a6f030600da00dc01b14dd008e3588ace8037012c00d8023009e01944a5849500b2001c5f689fd069e0f6448086b680cb013c4ef888d1709013e4788000809729bc17f894b092a23c4000401b809629b400d826913be14045318b84809701ac000808b046a0bdc409402994e6061403e4023804600044788a6e8047220c5b5401b94de001c000801b14e2008c010805112960f64014888d169623c2014c94b178e125403d402394e200043588734803729c400d802306161302010c0070002013c123401980962aec0a44007800e00040328a6e800f021c536800100d616a4003894b045e0064172818f00de075407e4019805229ba003ca6f0002008400c8183000d021e000806b045e02341ee407d82e22c1203dca6f11e2000203bce1516ee1fda016c3a10059009e42785670bb200c2007c183004e1794007402994e208a42e28028801f152c090400785ca001c01b8247001e033203ac22f00f60fa402b800114de055c2dd405f9202017a036ca7119e61ec2034c39302ca24a2031cc8d14da0dac1c9807c809f01345398a6f009e2da439a404f809e29ba02ac151008e2ee2027c8f100c61da41a480910786023c03582290b52114429c853d009e258c03a8483153a03041de814f00aa1164034808705160a1409f806c809f114429e85390a8201ac2d483490786) (q (ReplayFast.packedGroup 1 0x1c000806b00860bdc0b585a914de00fc163853f01722ce401c8247067e239c273813d0de9000e002801d000629bc0008a73009a2da4060800c800b) (ReplayFast.packedGroup 0 0x3c8001006629bc02b822f0182017a000c0030036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880080010000000400000000000000800200090a0000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880080010000000400000000000000800200090a0000820000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880080010000000400000000000000800200090a0000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 77, 79, 84, 87, 101, 115, 174, 204, 219, 231, 235, 250] 0x4000880080010000000400000000000000800200090a0000820000080000000 hsat ?_ (by rfl)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1622bc568a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3783f) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1d232463889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba16c2681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2644a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1b21642b855) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x87)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe61ac31823) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xae15429813) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b45582d) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xbe15c29817) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1be27c4d897) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be17c2b84f) (leaf 0x123816))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ea1d439835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1762b45582b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b61742d81b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4780f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744d895) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1be36c4f89b)) (leaf 0x15e2ac5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822c457831)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x102131) (leaf 0x1be36c6785f)) (.fork (leaf 0x12622c41803) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61bc3584b) (leaf 0x129822))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e2844f897) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc217c2b84f) (leaf 0x122814))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc21642a819) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844e891) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a631c61883)) (.fork (leaf 0xde1a433863) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1962ac45883) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3346588d)) (.fork (leaf 0xe21b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842c821) (leaf 0x124818))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644b889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b616c2581b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1a228448889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13a2540e815)) (.fork (leaf 0x10f1a5) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17e2ec578ab)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1622bc56831)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f879) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d236464889)) (.fork (leaf 0x1d61bc35863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba1542681d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x16a2cc52835)) (.fork (leaf 0x1b21642b849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c53867)) (.fork (leaf 0x15a2744680d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xda13425845) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e899) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x103163) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e434839) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2b45288d) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023f4768dd)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e859) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1be35c63857)) (.fork (leaf 0xf21dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc214427811) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc5588b) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c54869)) (.fork (leaf 0x14224446889) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b635469853)) (.fork (leaf 0xee1d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12781e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2844e895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1de2bc5582f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1101b1)) (.fork (leaf 0xb215c23817) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4788b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e234467851)) (.fork (leaf 0x10a16f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda14426845) (leaf 0x18620c21803)) (.fork (leaf 0x16629c51883) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d81b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc5588f) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 23 1 1 (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4e899) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xba16c2a84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1a625c49883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c69893)) (.fork (leaf 0xf61dc39853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17e2ec5b8b3)) (leaf 0x3b8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1622bc56891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d232462889)) (.fork (leaf 0xf61bc35863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742681d) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d459835)) (.fork (leaf 0xc21642b819) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2744888d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be33c6584f)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x79072)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023045e8b1)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021e43a839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e440879)) (.fork (leaf 0x17a2c45682d) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1762d459893)) (.fork (leaf 0xae14c23817) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19226444809) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d42a835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba15426845)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14224447889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ea3945a8a5)) (leaf 0x17e2bc5582f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e22c457831)) (.fork (leaf 0xee17c2c857) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac3184b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2844f88f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10e195) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba35462855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642a849) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e2344678cd)) (.fork (leaf 0x10716f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x12620c09803)) (.fork (leaf 0x15629451883) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1a433827) (leaf 0x12681c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc558a7) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62dc59893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3346284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023fc70881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16625449883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61d439853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ce33c638c3)) (.fork (leaf 0x102169) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x10817b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e22c4578a9)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043f841) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19e334658c3)) (.fork (leaf 0xf61bc3582b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4d897) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744c895) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a452889) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1b21642b819) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19631461883)) (.fork (leaf 0x107163) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17627c4d893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b634c6589b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1da2f45688d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1762dc598a3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19623445883) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021842e821) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x110197) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762bc5582b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b616c2981b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1d239464869)) (.fork (leaf 0x1a224446889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17a2ec568ab)) (leaf 0x17e2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16e2d4598a3)) (.fork (leaf 0xee1642b817) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846f8dd)) (.fork (leaf 0x13224444809) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2844f81f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61742d84b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1322240c809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1aa334628c3)) (.fork (leaf 0xde19c31827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17a2ec4e89b)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x10d1b3)) (.fork (leaf 0xf21642b855) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19a2744688b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x85)) (.fork (leaf 0x1822844f89d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe619c31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xee19c2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xae15429843) (leaf 0x20238440861)) (.fork (leaf 0x17a2b45582d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a232463889)) (.fork (leaf 0xf61b435863) (leaf 0x128820))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2744681d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1da394668c5)) (leaf 0x2f8580af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(bitC h 24 1 0 (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa15422815) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b43584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742a84d) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235469855)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xc21642b849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x15a2744888d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5d03a)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023045e8b9)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023c4768e9)) (.fork (leaf 0x1b62744d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021e43a859) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023c440871)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1762d4598a3)) (.fork (leaf 0xee15c29847) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15226444809) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be27c4b88f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d42a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x20230440841)) (.fork (leaf 0x1d62b45588b) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2981b) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce19c31847) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1da394568a5)) (leaf 0x15e2ac5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc48831)) (.fork (leaf 0xb215c29817) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2844f897) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xc217c2b81f) (leaf 0x122894))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x131832))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee2dc59837)) (.fork (leaf 0xf21642a849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c2344678cd)) (.fork (leaf 0x10116f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11620c05803)) (.fork (leaf 0x14227448821) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce1a433863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110619430))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb8569236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac738af)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc33837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1541a815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ae33c638c3)) (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822c4578a9)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f861) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61bc3584b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a453889) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea2d452835)) (.fork (leaf 0xf21642b819) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13e2444788b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e899) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x18e31461883)) (.fork (leaf 0x105163) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62744d81b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2b45282d) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e62d459893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13623445883) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1021842e851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x10d197) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe214427811) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16224446889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ae1642b847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2981b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13e23c4580f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12222408809)) (.fork (leaf 0x1662ac51883) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca324628c3)) (.fork (leaf 0xde19c31847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14227c4e89b)) (leaf 0x1de2c4578ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3643c85d0b61682cc51032)) (.fork (leaf 0xb215c2a849) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15a2744688b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x5)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1742d855) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3d877) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a85302e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 89 [90, 91, 93, 81, 121, 25] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e22c4578ad)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043f87d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf616c1d81b)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x16a2cc52895)) (.fork (leaf 0xf21642b849) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023045e8a1)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2c45682d) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae17c2b817) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1922a444809) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21b43582d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x110a1f)) (.fork (leaf 0x1be27c4781f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1822fc5b8af)) (.fork (leaf 0x10aa13) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc39857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d239c64869)) (.fork (leaf 0x16224447889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b635469893)) (.fork (leaf 0xf61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744d81d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1de39c578a7)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xee1642b847) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be35c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4781f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822f45689d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13e2644b893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xf21642a819) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c234467851)) (.fork (leaf 0x108a0f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x14620c11803)) (.fork (leaf 0x16629451883) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2c4578ab) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2444688b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023f470881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e2744d893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21742d84d) (leaf 0x120890))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625c49883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1b435863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021f43d875) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2a84702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc54831)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742681d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15a29416825)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2dc59837)) (.fork (leaf 0xc21642a849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be33c4784f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844e891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19631c61883)) (.fork (leaf 0x10a163) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1b627c4d893) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2f45682d) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x15626c45883) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1da1b43584d) (leaf 0x12b826))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239454869)) (.fork (leaf 0x16228448889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61d439853) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xba1540e815)) (.fork (leaf 0x10e1a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1da3ac568ab)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x16e2d459893)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023846e8a1)) (.fork (leaf 0x15224444809) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12a824))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e26c4b88f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2b44e83d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec568ab) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744d895) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1ba36c4e89b)) (leaf 0x17e2bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722d4598a5)) (.fork (leaf 0xb215c2a819) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13a2344580d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a233c658c7)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac31843) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2b45588d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b232463889)) (.fork (leaf 0x1d61b435863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d83f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0b015e2a85308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116657b8ade88ab056412544478efe1fca214c2d50ec21e6c3ae4427887e10ec15e4425887a16ac21744218f220fd220ecae31689106e5a28bf715c910565888b44882727f45048b5087ff26d44db82ce87fb0cd415c43f58efe1d721f8c7fd17ce1fda1f7c11902360af21f3ca5f14650f761e483c505710f6e1cc839f05790f667e48fd8863f0c7c71643d7863e38aa1eac31f1c510f4618f8e26879b0c7c71242e785ce35221e5c2e71a8d0f1e1738d44877f0b9c6a143b985ce3502178c2f11a750ece1788d38875b0bc469b43ab85e234d21d4c2f11a650bfe17f8d1c874f0bfc68d438985fe34621c3c2ff1a2d0e1617f8d148707002c6864381862e32ea1bec31719710de618b8cb686df0c5c65a435d82f63262181c30319110d661818c8686130c2463d4319861231e2175cc6b06320bac62e4357863231621aacb410d510d4e59e869282cb2cfc0b24057967e015a1a8c9d71812276a1a7c9f51422276a1a6cb1111f2293a1a5c971140e27521a4c3d305710cfe2a3833b8ef21fea193c53f06220e2a192c7450e8e2d42191c8e514be28d2190ce3f0626390218fce210002388a18ec3bd08760c0421943159922024464942ff9a220b5468942f19a5e1e1469842ed9a3e2e3c69042e99a9606446a642e79a7a0b6469f42e599fe33f45c48cd4830f03fc674400b801633e467482e300160bbc18b8cf9030e32ac65d8ccd00160c5c0bd8cf9030e33ec6708ce319aa332465c831d19510b8e65f8b851981061e6748ca116f2328a005c31f030e0c5c65e82ef195e0c5464f8303191e0b9c17282e905da0bc4171800b1fae3f5460f400b801630b2171c2e318750bc61788c4485db0bb462942e985d2318a172c2e518e50b9e17f8c80830f0c5c177817b06060c246688cd3198232ec6558cad1946326c6448c7b06420bac1738c5b18ba315c625818718910c86635871f18cd0c7e18b82ef02f633946738cd50636333465d8cad063b32646488b7119250c6e66a8cbf16fe330218cc319188e0b44624431985ce312a18bccb105ae32ca177c17b062a32720bdc31706320bbc17582e718da31bc6338c5b18ba315c625817b18910c661848c7c862f0c0c6454315862a0c2417f8c7e862b0c0c646430998ea000c63b430399060b4c64242ff85ca0bbc63842e585d20b9463042e985da0ba462842ed85e20bb462142f185e20bfc7ea8fd318390bfe0058c2a85e30b8c61c42ef85ca0bac62f42e585d20b9462742e985da0ba462042ed85da0bbc7e98fd118350bbe0058c2885db0b8c61b42eb85ca0b9c62642e585d20b9461f42e985d20bac7e88fcf18310bae0058c2685d30b8c61a42e785ca30f417382e91f9a3f2c60a42e98016308a173c2e318610b9617282e71f9e3f3460b42e780163092172cc3305c72cfc617400b96763082004c0091792002a170c009178e002a16fc009178a002a16ec0091786002a16dc009177a002a003c0091746002a002c00516c2001a16cc00516be001a16bc00516ba001a001c00516b6001a000c00116b2000a16ac00116ae000a169c00116aa000a168c00116a6000a167cb41167a2d3215ecb3f16762d2a15dcb3d16822d2215ccb3b167e2d1a159c00b16720022153c00b166e002214cc00b166a0022145cb2f00150a0e594800a84ff2c84005427b958a002a13cca1f001509de50e800a84eb24240034271920e001a137c905000d09b6481800684d32404003423d91fe001a11ac8fd000d08ce47d8006845f234c001422d91a2000a114c8cf000508764668002842b232c0014211918a002a107c78f000d08063c6800683e71e2400341f18f0e001a0f5c75b000507a63ac800283cb1d5c00141db8d66001a0eac6b1000d07063578006837f19f400141bb8cf6000a0dbc679000506d633b8002836719d400141b18ce2001a0d7c66d000d06a63348006834f199c00341a58cca001a0d1c663000d06763178002832f18b400141878c56000a0bdc629000505e60038625000905de0038623000905d60038621000905ce003861f000905c6003861d000905be001861b000105b60018619000105ae00186170001055e00186150001054e00186130001051600186110001050e2ff8008828317ec004413f8bee002209ec5cb001104ee2e180088273158400441378ab60022095c4b1001104a61928004824b0c8c0024111863e0012084c31d0009040e18d800481f30c6400240f7862e001207ac315000903ce178800081e30bbc00040ef85da0002076c2eb000103ae174800081a70b9c00040cf85c2002205dc2db001102e60bb8004816f05cc00240b582e20012059c16f000902c60b68004815f05ac00240ad82860002055c13f000102a609e8000812b02ec0024081816e001203cc0b5000901de059800480eb02c40024073815e0012037c0ad000901b6055800480d702a4002406980f20002033c0770001019603a800080c701bc002406180d6001202fc069000901760338004808f018c002402f80c20012016c05f000900ae02e8004805300bc000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x21dc5a1437980121812184c4ef09e22d3a063c389018e341c67e874119fd0b8e65f86d91981031e358837919d20b8c1bc8ce90d62031c1848cdb19860dbc313831506b20c64331835718aa2d9462b42e399aa33641718308818f32fc0638cc08def0b0414946f3968621e45f8887c8b3f2d0c446859e8dd727b436483508dd30d041a382b88dcb2d1458988310bed1b8e06d80d705711b864ea8c0513b51b7e6be88091afd1b6e00485e30c090cee400833a83e70fc40f98805059d1ade55986b59512301c54046638cc631a21bcc37919e118c63188f9c8d6718c47cd46b186f233ca18ac3151929189e3138ca48d5f062c0c983488d5b00fc03183648d53029416682428d4b3ddc55a8f788d373a441d08e928d330b4c1e486228d27372c42d8dcc8d173b7c4dc8ee08d1327c42cc89d712360aea084c36302120d92340c92d0686275a33ec81304160b3c00282bc8cf7381c1628e048cf3375c6ec8dcb1b9a36fc5cf8db68cef22c443b461b80020ef430d46758daa21da338c36b16c60d9a337c5bd013a090a336c3bb08f2103a335c4a506a1132e5a284cb16a22bac5704669814a199e2de82428ccb2d0c0c7829b051d18ce2a281850a450e0e3cd87a305750b1645a82c516850df65a182a10b050d76353872a86371e0c3f94317831e160a17fc15105520722178c65f0cc20e42177c7b30f6a0aea176c2d10c650b9e3d787a70575061e4b38963057505ee21e8439169d002e176866505ce0bc41818d2d05fe0df41ae800b02f60bbc18b8d0d19fa343c65f831b030e330467f86df1925061e64c8cad030e330467f870d1945061e65d8ca91972333c670818719e90d761ae8cc907060b9466e437d87060b941be8ce119ee002c687466585d2355a176cd691ace19941768d588ccb0c0c69483b307960e9e1748d5486070e9c332837919ee0c0c1be8ce28ccb342c1bc8cf119d2342467f8b8b19f90de61818cdf19ba0c6c184c2eb19890c0e175835d19950bae1bc86650cce0c0c184866305d5199e18a8c968ccb189c653466398ce1984632465b9c26001c70a46559c9a0014727464b9cb624b472e463f9e1a128478746379eda14d47b746319f3217a47cb462f9f720b847dd43819f8200247e1437d86ba333c1c0862705de32aa1aec37d0c5e0c541ae462f8c4e32a2174cd4b05d22d0c3db8d4c8c5b129415d891f13a918ae5a284c50c53129456e46279942029c651462599fa33fc3a9874d059d188e043807a8c430ef417c840e8c3f2d145718ae512f6131230ecb4515e62084571461b86160d041794619968a25942ef46178ef21fe230aca8918162a0a309ca99150d184635c863b0c65183e3c280a710aa090a306c5e70c171adc35c82ba8c13111c15d4607946a2ffc51b4603841a2d3a0f9c7f303e61fda12dc2490486027415e825b04b22d3a300c5bd0bf617fe2db85fd813a0af22fdc15b0b7117de5a28add181e2b8a1a4c3cf069117d65418bf3151517c6458872a8bdf2d145888adc81f310ac07c84308bd7063c29681ca832306443d08b428bd32bd45a245e78e5e07542f0c73b059d177e5788ae48bbb14942948b4e8bb72dcc11245d3830a17460a781f7039d173e128814f044d173602080fc8b97168c12a82228b930584121414b84a2052c11345c79242249c15d45c58192033415c45c389420e520eac72f03aa1caa2e0c3db06c916e612882488b6f090c12380b30b6b094c15e45b38e9e1d445a845b194c2297452d8a5f059e1d243a58b508b5f3d3c5318f508b5b0f6c1c945a984422db411245a792fa1b6c4ea45a181620af2252c97d0949167e5a18799106e21e22cec915057516664bd85988b373e7c2df8fa08b3324544eb458f968622342c745978d7a27822cac6c312fa275a2c9c7fb179e1fe22c8cb43115e20c443e4569916215a22c7cb430f261aec458887a8b1b360c6cb458b9b96095c6e645898e7a1cfc2ae4587941e27822c2c1b303ca0aea265cb050995158e4f885628b070a245a1458194a2300452a457f8a960e422bec7990af71d8c3ae45798efe293a19fc545067d15de0e081db0e6115d67c082dd1f05159e4f885668ae73b7c2208ee08ae33d3c7a88a6714d20b3a2b7ceb51d9115b678c82db1e3515ae55c8a8c8ac33e8c2b04569911a1aec3cf84f51101159e48784b48ac71b2448789d88aab15141c745538dc21ba42aa85528a2314447d645618a223eaa2afca5d14b62d4222dc7910efe116a2aecb0b16022d422adc5550e6115664bd84f48aab2f3c39945538dc21ba43984551961622dc599454f8f3e2a222a4c6e30dd61cc22a1c6b70cfd14e63b382ce8a4f15141c8451f90461d7228dc6c913b51456401880716a114467d382df1f51142e3c18a4e89e727c435e8a1509e513f62f689f1121e12d227cc65f09a113d641c8837057513ce48c89d8897725e425d44db8dca1bc439844d78e562f6c39644d191621aec39544cb961e2d42262c83510660aea260c88d0d761c0a25fc79f151112f63cb8a8c897725dc15d44b58d7a283c4ec44b192a625545a844af9686227c14844ad96062c345a844ab91d22bc45184287850e2d0a254c8b110f512964bd82ba89330e4c5d4838e88ef20c45a2446f85be1732232cb43058e0a42231c29116851176198832b05710ff619e83fc88b70b5441487610eb9) (ReplayFast.packedGroup 6 0xa6c3a348d984a2056443e48d58f521e9415d48d383160ae2468c0a7014a1caa467cb510abe2a8c51a48cd91b623ac3a748cb892e031423a48c9857e0a4a463c79d0f320aea401c3f1100e200c2ae46418c820bb2462c2c5014e1caa2dcc14d02be051a065c3d3019616e2461c14d02fe051a460c7ab15722a0245dc253013a091245ac2d9084d229e3cc857a914b1a3c39c870691431b544f6868f0e722234383489f91be1d3a44bc5bf0e29224e52f8a61059d19fe34b867e911707ec01f81cc90ff2dcc206487d84922dec125487b8bd21ac243cc79f15322a32438c8e10d09219e17c82f290c30b1415f838890bf071c5c981c890bb07dc0fd82bc90b7037424b847490b324d449c8a308b73028c04185b890af0ab414d859090a70aa4424c14d0391210e5a28af10d6120fe3668604907b23cc3a7483b9256275240fc14d043d20662b98ee8902f2d0c3c988870e191b765a187a90dba0e22404cf311e890f467938f0507a11ff67718ef28f173af476a476f9d7a3b3a3b6ce971d590c861908e808ec339b4740465b9cda3a1a325c65b0c951d766e88de48eb737446f54759877236ea34acda71b7519f66d38dc087530ea46cb4031806235d233dcd5d1ae919560188d6e879b35746b743ab86b219ec74c435986421954741432186420d641d583cd1c6d0c861908e6e86b318dc1ac876f1bf918de318876d1bcd18c631787611ba518be1dc875d1b790ee61dc875b1b510ee61d487591b310ea617483b91b090ba601883a91ae100c61c282e91abd003e007800d05a2014422e803080f70b4c064808500f517ce40782030cf915f65a187a911621b4443b451f8f4a0b543bf87650a3d155e16a88370af9129e592869481d3129c074405b894e016a266c5570999059e2f9816680b317cc02c42eb85d61e2a18cc2eb19da0c6431b8d04870b0bac1c2862f19dd15d62ba86308f0f15d43c347718ee21e1a3fccf4b1eb91fde7a68f5a8fe33d2c7ad47ef9e5a3cf23f4cf2d1e751f9e77e83d68fcb3b7477747e39db63bba3f0cedd1dd91f7e76d8eec8fb33ad476547d79d1a3a8a3e7ce8f1d451f367478ea48f970f1c73c431f9be20c7a3e4cdf3063d1f1e6e48dda8f8b371c6ed47b79b9237723d0cd9f1b651e3e6d08db48017002c6c8478d8016363a3c5cced07090bae3c582eb198d1e2e6618cda87033ec41c043cb9f5e0e021d9cfb11f690e9e7d78fb4818f031c6bc4357818e35da005c0c7001635ea181c3571ac1031e3c583a707960ecc06383031a551e2e1ab8d648f130d5c6b143819f660e02288cfa50a2118c67ca86308f0f3e4c31846b39f221aca3b9cf8f0d6515d67b585748ee33da42ba46639ece198a31fcf650cc5189e7b0862687af3c2c1eb43d59e120f522b6cf070ada18fc789456d8ada3c7a33dce7f0cab0c8473543c79c7a0f1a1dfce3b077d0eb671c83ac8c9738d41d54321879a192c32a8e330642390a32ac6551ca1192e3258e5e863f380c18f43879c020e1a1b7cdff06dd196e6fd8358879b1dbc1e6865b1bf219ec704465b8cb6385a3b7cde30edb373c3b0cdb90ebb36943adcd950eb336041dccd6d07530ba46ad43859a060c62174c63705d20ee41d48d231a020e12174c2e91a9d18de675862f9986335a18acc5706290f6662a831487030f641c0862f1f7d0e061c08fc687b30f6431b862f1f7918de1c08fc48aeb15d47bf86371ee915d62ba8f888cc7198c7be86371ee5198e2ba8f868c4f189c7bd86371ee1189e2ba8f8487af0f5c31f8f1687af15b479143d587aa18fc78a43d58ada3c821e8c3d10c7e3c421e8c56d1e390f1e1e383d10642392a1e8c6551cb10f1e3258e66877f0efc1e383211c910f1e32a8e56877f192c73243ad875a0efc1908e46877f195472a43ad8c96398a1d5c3ab075a0c8472243ad8caa394a1d5c64b1cc10c7e18f83ab0cf638421d5c65b1c3d0e1e1eb83870cf6383a1c3c65b1c390dbe1ea836f0cf638321b7c65b1c350d661e883590cf6382a1acc65b1c310d5e1ab83c7018e349c1d6435785d2354a18cc319077e0eac1c38d2486330ba46a8431586de189c18a835906320d5c33147578eca20a438e47559e02122c78141ab835606b405c85c0813f0b4c04f807a8d0b000448f88f511a919fe16986850cfd185e40086168ceb2d0c45886748c230b4c05f809f00f5176e128814f0bb6173a2efc2d10c2115ee16a857a8b730b4c03d45b38bbe2d122d8c1590b71159652d8a5d0b6616c2004c0091665150e1698542895f2234257455180121542277cb43053a0a42210cb4515e62b7a1fac2d507e90e9616a842085bb14ec16e84ef074a1592311c0d505a602841e086228ea710d45bb842e8bf31c145ea870a88ff275c5f089de85c311fc17085290baa17e20e6c1cb171a07323a8c87b168502f616b80bc800f001c464474f800223523a6c2dd15951d2e002890a8e930b842fc474790fa2d0a3a2c879168505963c2816485e700041794355814e0d52339c0030ce50b6e16d8a20828f0b540a344b385b612ca391c2d300f51c86168803086530014194417d85b205f238fc2dd0ac901c600180708e3b0b543ae471b85c22cb238ccae316891c5e0048b328e2b2b745a2470d90fe2d0a37fcae516891ac656f8b44851b0a345a1428f851e2d0a302c2d30cfd13c643d8b428713))) (q (q (ReplayFast.packedGroup 6 0x33a453980c319aa0e125d4c189031a0ae25d3cab317470b9c5404ba1824a0af203bc21f00ee08925cbcdbf1ba92ca63658b2893bf277c5ef89d4972b2bcc51c4b9392521d3a004c8bf001125761f7895c8b6b09442da4b8f92de25cc15d4b8b85f20cac1864b8995e629c25c2c03706c52df61478b7d050d2e0e4498a5496ff25c450586e096f30e445d3838e96ef168c2054b75962216ca5b8c2c104aa16ac0528246944325945104b6f85f20db23cac65d0f2a18ec1764b6d93e2191c3824b6592ca27b44eb4b638f2a177a2e4c5bd0b9112a62548b4296c30a840e54b2f965e27525afc367174a0d925aec0bf01820ae25adc1090d5a0af25acc48b13b52d5e5698f3696ab062c59c4b538b32275c48d84f4969b0bec15e4b4b974a102a5a4c431174e10ba2d0c1cf00ba16825a3c15d04852d0602a8554967f0c4c1888b3d94ae2f9c5284b3b95e22cda59cc52d16652cde5198be314712cd64188b1315cd2cce02081c88b830cbc2e04671822204943384b3191ee1d3a597c9250c5909261248b7504892cb60a682a9043d2cae3648b2993e2275a593c489121120ee48a889e8413275441d8b22840b0814104817a964b24ac591c92909e9264648c899085630ac410f4b21807a0d9240bc81716852c7e5888ae696370ab458d4817915a205a58dc14d00b92c66046840a962b01042988362961f2bcc2f4808f103d1a8e36786a2960f2c4c38a49a78776034424a89a695fb35f46bf820304160af243fc49f014a10aa310c3bd05f221fc31045e18e72178257cc1c9016a072a57acb451626187a399c72f17ae1cca575c90f15c727c44ec4ae1843e02dc1114add85f60daa08fc65f0e5d047608e811f169d0c3e1de830f10cd221e458888695b71afc3834ad9831a0722320c6d10f3a1964320493f86c22eb41b447e7880a2ecc2034789941e1b544ea44a98daa12a23aacb430d921bca352c6a5127d192e3aa87e687a33c943aa83d08c4f1a94313456d8eaa15b21ecc3d90f1118c64a7864a875b253c1d6431587b20c543188dea877f253c1df47cb929e1f2a1abc3d906ad0c0e1ec830280630c541ec8030818f0f64063435987b2253c18a835886430c541ec894f06411d661ec83150eb118be1ec83150c5d0eae18a83d9129e0eac7564655862a0f6432a463787b20c5431b43a987b20c541d442e987b20c54174438587b20c541c242e587b20c5417243b987b20c541dc8dc08f43002c3d0478f80161e3a3b8c6a50ee115d635285748f0f1a943c346638d4a198a31fc6a50c7d1fbe79287ee8fd33c943f443d58eaa0f521ebc7551dfe0f5a56bcf251e512b4e7928f2a8d831b0436282ba93f727ec38d4ad182c2051a565cb43058213ba564c6cf12fa2752563c2b906920c3c2154ac5911225b202ec1c900ba073a561c19503320ae233bc67716852b065a1828f170e118a35cc6b90f5e0bb255ac6b90f5e23ca550c19f03420ae254fc58b1bad2a765478a9516a12a4e0ba86510bcd26f64de86fe95230b3c44988ef14a52a16150818f039125b645887ab1101258647a8960889725ac4b682ba888b11142258b4e94ff0e7c01e836886670ccc19c82b894eb2d144188b150e2929ce67f874119f90c6675c8573063121de44985808b232d0c4188b430b2222bc5f6887694e3224c51b4a6f8bda276a3c6c78d057529b65a1819b057e0a3a534c8e7059d26d67a789b51ea1299e5a182c101860a32532c365149b0e6c1ce8b4e94770f6c1838394944327a44eb4a1f8112094c1134a1d904e0afc2314a15968613c438686d109e9284634d8e9e93ef14443b9856113b927d64868913057527be24a83bb085527ae2508a0f0715278e54b8a8a8f1b2bc44708a3080170f643c6800b03fe35aa005c35700150f6668f81511a410c561ec8045062927767db838093a71b3c3508604937f030c0c680509377063c4dcc53f0a4526de36f8d58806701240198720936b29bc53682ce935f122c23e847e8aff0c442bf49ad814e1a9c21749ab85760b9c4d4c6d30cae0bb246bc8d711da1d3a4c5c98b14a9269e23e8474934b0c4424a843493471b3c36982ba88530aec3c0842880a301444d0c0350e4124d639881a50e55191639d8645126a2f4c382499d8e7a1cfc5a84997859e194c2f3469d8e721a7439849938d42150a4c8ca9f09790c3618682f2931b00e4390407d812e01f24c5c269149d200640082ce86333b04175ced31dc90b9617582e50631261e74d89819ce23a120ffcd7d03fe35fa226cedf089a3b824bfc2d10571083e3bc8a55041e1fea4bacf331e85069e18d8783034d25a66be88131afd259e6d18daa826704cc15e496191ba1d3a4aec099017925666be880f1afd069e0d387fa92af1c7415d49559d8a254e76b8ee880fb01f4391494f9c5e0bf4718494b95262a745a8494787062a0a4a0cf471ead24fe3b8863f0a221dcc1d38561079524f655b8716927736ac6df49398d0e181249bcb43050e2e5414646398c720bb249ac6450e761c22498c7390d3e1cc2351c6a30c0923fe44688fe836316f40b186a8835f06c40d78704925f25644ab8b509217279c4f9855e91c7238c34249098a5a241e0208362920b09145c8824692070aec46a82ec92032a445454887910e23fe3c9888091fb1eb40c7838891f71a7439c873691e718f417648eb855a) (ReplayFast.packedGroup 6 0x21ec14781b5197509ee4be8a0f13c20a0c32f8b4315720a6c1488289058a11ac2338bbd0e5e23440da88970e2a10ac189895104f6162265dc2c51779135e1698b4305360a3c60082c50586135c46881b50d42225c65f843101f20c2c21f8cbb0b6a0ae415e81550489331e4998ba312fa23045a18cc70db203745e04cc791822d0c1608ab915021ec41484cc5815a090a661cbd11e6533064d18bc0997f10ac5d9842c85232d0c14d8290996732cc38a4cbd80720ae265dc03f040a07324cfc9ed133d32e63c18a58996f2d0c1608ac0933f1a444cf494f901e1fd21b7c94f06dd18c64a78630870f253c1c347c9929e1f2218fc94f063d0d664a783588643253c19043ab929e0eaa65acb13188524ce2fa8a0f12f6277c35e89e1091623d44994cb397ee1bfa656cae913392eee35e8bba9267197c29a816d15722544562874f126632b2658c2bd084e0bec2064caf8d7a27c44f04cad8cbe2ae44a8832d07420daa655c5e90dfd32a62de809d085d329e0b58ba2994b0c041794ca38916248c25a4ca195622a2a64fc0b1015e073a027c0db009e1c825d1cab9174532765a187a50ce9326e03382429933019c034842a80e710d4039842a992f11e41dd8474992b0a6c4644c9387760f0c1a84459968a259422c4c91968a25c438a4c8f80822a12345c68b1d99259e6eb86790d26259a646c5e915e6087a645c6570d8932262c58dd4902f206c40b40e595e22c7a02cc05901c9221e4138886990f022407e4c858582091c05982428f5b2d0c41887ac92bb02244ae4c838cae30ea640c89311e2295a63fc2c104851e460a9816b0f221d8c3be89568a4f0f6c2934c7d84aa093c5a749e9923227a423f4c7b84a2056c1244b69872a2da41c84829905220ac15d4c798a9601541c54c778f021c72510c919144131d655984fb151130e61e18714979721f412885fe914b30e45e588a498e7029424b842a928f251c5a2494f9bee0ab46fa40c7929e031c6388d72818f031c6c54c719afa35fc5ce8d6a98df3aa41e18ea68d8b1b144794c6d853603740c786f698d717a4578840a98d30c1421a81250725319e0dd81eb057531962f4871898c723541168b3c98c312e45684c5f96861eac3864c5d811e0aa410f4c5b805e00ac0e84c598a8e14fc52a47ad968622b43d683888c73246c31c4c5792322acc54b8a8c80a3064c0284bfd94662ff451b46cd8d9a1b4415d41fd83fa07e45a74c55857a16d40468c5380ea2f1403580bc97df2a2c5f78a8098a3356433d8d871b1207fc6b583cc91bb2d0c06882a105130a245a1418791ba061c3a74c4f829e080c0e74c4d8db212944ea4c4b8cbe30ea398c8af0d761cc2624c6bb1101311e7728ee70d163b343b7458396860a742e28582976f0f0c2508bb713bd3116112807701720f6a621c7831566293a620c04505d930fe5748b50985f055c6174c3d96860a740688582987722e418d4c398d1e1ce43844a6995e2224c5388b3b0ece29a261bc4b709722fe261ac22518672dcc113494792ca251a618c97114162752617c3830bbd30b614d85d2985710345b9840e97f716943a44b9f925224ac2624b81956612f2569cb430b062e04147494795e21fba3e3ca99128d1ede3e387b71b9637346e18b9f1b6d076e38281db0e052996008801706920c2c24a842a8fdf2d143588bfb0dfd1fa62ee8a648c97192c3f743d787ae1fba1d6c3d70fd10dbe1b783ac86af0d5c6c5494f818e36323f7cad30fdd15b65698f38878f15b47718ef6877f0efc4a783c71cf530a61df8e7695af0efc73a456d8ada2b5a1eacefb07a92fe606f8bf88ed305cc3b448db91da236a613c157028a24ac5d34ac582de171c17e874e956f1aec5624a938bda0a74068819b1191258624a84a11845002655b8008818305cc549405181820142486c90d12c116e60bf85b895bf2d145788ade981f0d046074ab5923a2ad2214c16f0851268602789a096c70cd425b830e92e7195c5b146a392e61a8a5bec97b1075258e5be8b4290e3258c438435381220d4a33dc3d90cf530961de8436984727b435e89da934b0eec4d24c2191c2267a60fc92b12520aea60ecb110dfd306e25b84b90571306641386b0982f2bc45a24c158d92304e456883111fd303e25b830c981b3be41ea4c0b8cbe1fca603c0530e413006299874897ff2bc437f4bf981c20ae2323c6470c920d8a5f9c95f16892fc606880fc8ed3224c3b48a32956b195c55a4bed857e057412546b98cae1ae25f5c297054629325f4c98b059d0d36558834c97cf0a741114be581be1c8a214c16b02a620742144be381aa036415c4be18c961fa25e4cb43115a24ac3d58bc8934303040c189a097bf0ba41d4858d03fe35aa5eec52d149a2d7a5edc9ed13b501ae035806f04452f5e4958929105d2f56558887897a73b945e8cad71dea15b25e4c82f07112f1e01080190b6a02644824bc580f20254111407580ea02041114bc38e0e2f2c3844801900a20024ccc8af110120be417882d057526564ca899914612576010801f003216d44ae4bc19246283c4ea4afb95f61c6a5d8c92313bd236e46d874e8ffb3a445d88e9287a31ff41e84bbf9656167648d859c977b283c3954bbb941e27b44f04bb983a22d9c0e7470d96860e245ee870c976b1e9c5598a88975b2e3c15d892913a91b2e3658cc105ca)) (q (ReplayFast.packedGroup 6 0x33ac383429796860a5c15a828e97bf24643d78ca692b7197462047738ee61582352c95b1416308a171cd9305c62f7a2cdc59b0d491db6637876c862b0b8c6c983148fb331bc3ec456f98de15ba018c2e300610c861718d9306411d661718d930eb118be1718d930c5d195617186548c6f0b8c6c9863687530b8c6c983a885cb0b8c172458d9b2616321dccd9305c60ee23d0cd930f41002e6c9800b1b3e36d2288c59b0a2115862cd856099ff31bc7584cfd9b26367267dcd931b3533e66378eb297cb025c03f8be499ef1eac54b89110ad533d641b88390b8e0bbc5464cf38ef229846014cf193da1b244eb4cef85721b8c676c039001d33ae245836298872c7462140db8072036c007404f8072013a587c6c91101285e35d8a171262265a1d5c48112110d666c98c6f05c60d643b687fd075527de2cd878713ed241e0a78bb901720892462c15b04a217ec462824490df09cc483886f168a24b4495892909ea0c3c2e282d5094a2c3c3584ce182a228ca5cec08f191921be4838285050221bc197852d137121be483828104e6032443785c508ba0c3a5c2ca990f3e2a0a437c14d0f562ccc437490784e60a045ce8b4519c22d1407980ed120e25f441c86b1108617a40478489080d241e07680f100022e741778907008203c4076848912320d8c29a8b84920f332c54185350912241a670c5c505aa02ac675808f191a2ccc6708a82966714d454c8b3299d72d144958929094a13d4358808f1919339e5a2896510853396507892313b11d6e3ad836e99c71e143f94c19968a2bcc60c4ce190e61ed425286b099bf2eac1b04cdd857a0f6c17a836899972a5c541449d941e047a1bcc49d06f1330e0b1887c979b02e41134b9d897212dc2e24b858f562acc5444a9f8292051a2d6ca81124616b23fec7fd1cf919e66e28678943b23544588880942b1c1c5e6870a93bb36dc6e18a9e937b00fc1b248d38e5e1bb417648479dca330a420c8b114291f6e01f839f16bd1e3e01f85c08ae32d5c7a34547923e249415d4445808a0d8a03bc077168910962448b8487cf1eac35b426f94be28e212cc19311a508f62ed87d4837f1d74318407b81460f0403d40778dfe09bc0df897b0fb611144138b43143a14b403b8c8f02a20f9a03bca1d1ab20c0c0638d931b3a1e3c0df897b0fb608d42228829104236dc4138de112e23b344b28eb907863a9c7c58e93047a3b841378fa102f205d42b88f3f19aa1b1c1c28c511b3636c403b87b71b86332418f8a9f1bde37a41c3836f077e30a43e7856f0fbe195c5ce8e7d1d123a7c7598ec51dae3ba412c84a1092a3bc460683d70fe2334c7348e711d0a3a6c758831917a215b47a38f570f0e14444ee85610ee6198c7aa8f431e5e3cca12cc25911262cfa12ccb4304b202745bd8435087a10e42a384251686063c29685d705460a3c1f382c502a2210442388d1039226f4665442598c6150416186da84b32d0c0c7852d065e00142128433197e10fc21c85bb04b22d0c2eb848705461694600425984b2318a669c6c713e2246c4ec4ccb808a1c0a2a3c18f0a5a0cbc0028259852e09643c28c9f13160f6c2a3839498c70cbc5268b4f0a6e0e5212cc2b5052e21f412c80cf057a00fc0e54b9d8cae2afc4778c62943b09bc3054445837e25ec3ed826f0c1611123cac6c7124a1e521e8c76f07a11f6e5d38ab3183e07a44c5444584de25ec0df8445055a0a6c5a188d5095111162968445000a176c3ea805d031e2d0c27a88d50a5a111400285db0faa00fc197839f16be18f448d89a88fab16d415e808d044d182e52f8b36888b05441f3427188662dec21a4235846a09c459e4275904e2d0c06881810542287203ccda30b1636ac5cb407785c6364c0028cd30b1a35f46bf8b9d1ad62bf453983a919d209d403b807883cb2d0c16080dd126d01e6559898b03d2332a03bc207041a02641378a5f167a28cc18988f111da05440f2849f0c1601dc24f8099168a33744138b43054601e41e186fe80f301cc21985bb088901de1298079053601dc5b9822684eb1f6c3ea898a847b08f413a8b3c98c7283c492895080f32cf41898b431162318c37f82ad0786089c03c843298c72d0c5a288390ea2318c37f4cdd81322d144138b430582063c14785e30bae111437f83c30865335e1548a1e927b284c49e4c7f924631fa669c2e9070a0f346b58b4519a60c4c477849f00aa335c5598c2713161bfc0f484a499b7127c02a8cd699b30aec5c7874e99af1514197838a99972a046658c1e99a705e40ba88931679334660f8a80999f15141a1838a85d30b8c6748a7305d133362da824a999706fc37f438585c60e12664cdad1b7e3222137c23304de2cf263fca0f12a120960528c7e8d572b5c74444a7894e1aaa411c823104a0aea132c3db04ca29321c2ca73070926ce35389b2998f0c1424e8394950f066c464486f95662a1a143c2c510de0a1a660c7b30e39300e5298c0314a932ee0a88a3095b31c243838bc3008a0ab40e44035806a2b62653c65d11e71b1c4794ba3862216f443f4933814a32fa26bc36f1baa37a2144c6d9091611841a84283877a0ae213dc933174625f455c8a810f6223042fa8ca7198e268c660827b0bea24cc5d1897d198e283c6538ab9150223045a189a313c23304070846d08d22e1c245865f0f622fbc29a84d70536) (ReplayFast.packedGroup 6 0xe1a3c0c78118ee289c52c4de98a6a2a2a6a8cad71aa1255674489549bcf256c0e647758eea1d7c4ab47478d761d1a6f2cb4510622c4c38c4de39d3e1f626eec5351461376e4b28b449bb327441c44261866209826e9c0410312214a6c3ce7d0d36361a5dec8ad0f56374203fc07f05710ece32f8bbc87030ecc1c04dd191122c3a349c2c50cc90c563ad869306291b1632e86c49b9f0c4c47c8c7286df05cc1b745878daa161a1eacee507a937365a182bf1a65372e44287069b3b22c46ce48dd9686063c46e463991aa18e26e4cc291d11255674f89549b8f22b43d486570635370646a89569b7b062c6534bcd979a071a41dc83b057536861d68da09b13162c69f875b1bbe1a546c48d9298c3062c6304dbb95f20af21d5c33707551c763af871c9b130a6c6c4498b95e22d121e5c78313150e9e1d383ca9b73086c0e44db59686209c44487549b430f542cd4d8997c61bda163cbe3058d300e6798a0b18060dbc49888929017202c4068b509b070b941e64d519d12347e74f8cec99fb347c76043b59b4636ac33e8d82875f3b6477442079afa081c6bf426598fa0ed41d7426384ca098c526483d8f6620f41774cf98492091405384f88be717cc6be47c983122b420c3c91502de061a3c8c16f10661e421dfc7c9077d0c7e18f83be8f971f243e54511863e1f2a1d9c51107650e9e28883a68fb333e43ec4cfb99f23b1a676ccf91d890d5e1ab8cfc818f031c67e43879bde0e1a645cd8919f526ae60f89aa8b9b0ab42e64c759aa22d0a3a3c74716851db63b68b4298df25946374c6d8f52322a617c5ed18d92f260a28c2e8ed305dc3b44ac592522f2221bc43f0b7a0eec24a809d062210da49ec16d158922fe45f893c91e7246c4794c678a6a31d240bc81716851906489864095f706746334759831a33b2318c7590c611846328872e8673020c308409f82a23682027c339009d024e043809e80ff024c03f49f993f22bea0c1c181192905fe0c1817f0571013e0c1804e9b67023405e4da9912222142af4da787422d9a38bcb170e2d36966ea875a827f04fc66443af875e16d23a5c8a315390ffe1ff88930e960b3a681c60702a2087a1b7c1751a050c5618a836e9b432a5c4748a309b3f282c4ed4d3396860a6c5604bd988e234ca361c6c30d8e0aea5d8ca0717611d5e3bf875695ff17845ec85e68b373cfc79785af0b35267e2c6867c8ebb2bfc4cf47598eb2162c3ae4d9d8cae1fca2cbc9191416165a6cdca0b1346276a3a5c8f111ce1d2a4aaccf912aa3032175c2eb07a9360630787f298a3314467d4cff9d3a33fa6a8c6bb0ed91c36456870c9a3f39c46c34a9b8f56347a09fc6931ba904ee09f813b169d27ee6c0843491372a6c44d89fa930f261c6a84d35862234d26ccc3db16cd365e48c89e299db036467642c7858e0a4a6cac1fb00e11a4e3498db69b17362c3184d9399aa35646748a7305c5364652f88ef14ad363e06082ce86cf0dc45b3426180720d9a12ecdcb1b9a098412e83da9b1b248c540456d8ada3d1a6c5cd5d0eb934b67348e7d0d3634b2329c6530e6506a60d4870286fb2d0c2e2837c9b0f3a146ba4d8585820a426c1c58b1ba90d161a289be98f737b41c34747903622243a348c598f6231213dc92304f536060398ba180c62e826bdcd8719f535e629a8a889aef0e6456e4ad1829a2b422f9c5f31afd093604e824c9aeb3a6c67f4d71968a2bdc41586b096c301045b04d6f968a2c4c26285f69adb297452d88b10cbe1cbc0ea8325864a224a1d7c3af18f935a603780951691359e0a781d095972d0c0618aca86530e641944d6582ba1aa25c6c8310e1908861108b8d0445358e5fc8d61829a351a6afc58d1b5935762c686949ab70eec6abc4270bf91ace2c485f88ac31acc2b04d559ce63a12304c2e70c11338e67182449aa73a6c6a8ccff1d81353e02e82bc9a9b29945fc4d4b834e2fa26a4c0390399351e14d81811771049e445824f04aa049c6a2c533169d350e18283990725203e6be8d7f15fa0b5c4074d419da62f4a2fec43508620c142fe4d3f9bd20dba69ec58d1b5a36fa03fc07f0e4534ee29a8a889a732d1441484589a6f248c13d40578cc2015a179c30b05e534d603983da9a6711841b14b6786d62d9c1b44b09952a2a742af8b0914a918de31b863097d3083c5f44941814e156a2cdc7f116ae25042cd4d318d9a0aec32c82ec826704b40994721806e1c82697c0c3053a1bda31cc64d0c711db6458867717ea13c2190c3210d361db2696c7610ed922ce48c8a8c8e2f22cc38b4d2b91b217fa694cc1f16c9349e27a896c9a4b190c39d85f89a471df438e41f386760b3c32881f2856f0adc14a828e9a4317842fc4d1f915a220268acd6b1a2906a60d487069a3b03e42db49879cfa39a434d89869a3727b4381483d8b8e20f268ac6551a29346632e82ec907b238441e49f78cc627da226c8b10cc9112622682bd1dbe11247704d17952e244454640e592be039268ac58d136e0b8a689ca190e2d265e34e89969a2305d44cb4a9f82aa2a7a687c14d05713436473826e9a17238447a874e9a1316fc2d9480f901e204c1674c61829a318250bc8b1142d341e156888d120d341632b82ba9a071784060865117b32f6439a4d01994e0ae2675c89314ae1604477877b059d329e0a6814698df248c5dd4c23942a)))) (q (q (ReplayFast.packedGroup 6 0xd565a289cf139624ac49487970ad22acc54c8a8906aa32943328a5f058a15dc0f9435581222cdc51b82fd043a101c2c2887a84cf1acc29c82670182190c69082c50cc906be5a28af10aa61b64230846d01a203740d785e90122102c203811105fa2d144e583550536129a2a9c79715662a6454444a782220bf42f48091191a2b845e28151057a1e3c553832316da314c2f043558bd202441568553191a2b845e281c102a20af4001889314ee28d20d9c92b01ba06bc4e589c5139e11cc36c860b0ce629dc0d986d908c211cc23689cb01ba182c3398b45012217a420380ed17f202ac14d8c8c83671ac41a981b314b628e451b821d0b090d4e44e871a83672d143f786b10dfe06cc58885890ab607041a984a706a919ce5a2868f15e224a453b85690a721a4c060460b8f2e2a646e241af938a273c36c868d1256034444c8b450ed62bcc728821d1466182c3b48893100217843218651035e19ca728cb4510521ac2652c92d0c650bd617a8ca49c9f006400d839f0b8200ac1c74e4d968a13d449f4e4b8a5a010424485c1065e2be459382f904b13926047840708162b840888088908321045a14e47862615e2640c1510eca08920e8c05f03a1317e5a188b109ea317a515c77f1c1628ac52a49f79eaa3e2c4fb48dd968617b446e41798a562fea0bac17902ea2acc64046d185361f6c62a45f18cae1b442f84e45904e2bcc38c4e43808a0d9256ec2fb15ba04946154e4184ca2b725c6c2f9080d2c665c68b428e9317543a444578b46115c58c4e3f8a5a2d7a3a3c74716852fd62788bf5071138f6046843f081538ee41385ce871b152c02a838d18f138e62968b609c6f2d144b88a749a630f0c4b28c2a8c5b1aec698863b0c5934c61db854712f634c201ec489007a32c271ac76b15e628da561c2b91586014c0fa4e338626250c1c54e3187b6098c717c08d04410e963b183a49c5b0ef417c840c9c572ac44918bee9c5317a438c4e278536176a2e1c4a10b862dac1c94e258942125c4ec4e23990a0af2710ca970be9387e6bd86df18a115e655985789c3b237c59849d3906a274a322c9f10c89386e24589f106d538665a288211626107270bc0f715b926465598990969b2afc5274789906e0fd21dbc5470f110ec617d836c84cb0944129826507620edc15e478f8a5a006400d878e881f122c2138409081e02345a64e1587320c1470a8a0f0b8538564ec848b15b9384e3d987b50949384615d84a50d09383e4b286ea8f331ba43cc47b982b21ee258fc971163d38365a188d50ce9382e3bf8dc08b530aa42da8089029e16a2704c1e103be0e2a1c6cbab0719381e22e82f29b8b2acc5444c07857211745a5481d903a348a5a5cac3180d10265a5840892cf36ac4ee8dc512cd2b8e48c8ae29c071e143c182429c03007c00c809b084e10c26f9c69113da1c1a6cfc6bd1b3d1dd621f809b023202f21dcc1530ee904fe1c283d91ae635ec6d683b9027e1632386c8d50e1937ae54c8a828e6326743984c9194863cfa0f8c1f114650c563178314975f0e345d78392913f23d444f4b3b968a12943584b2b810e1c8a583c1590d512a965a28831160d03e62df80a501f12a8e413822095270f0c1dd847e94cf2464595493f968a25c42f7459793e225c42cb4937968a2c44648438387062a32473cb43058224da463cb43053a299a2c6c38507b235cc6bd83cd0b1a0ed46d1862f0b161d6a3dfc52d137505f6197817c8f3b127c193475189ea225a3a2c8d90f1a37ca333c1630ccd192645888fe8c8334b43b745f9911a37aa255c31312920e2a0becb4515e21aec3a2888d118e2d145788e030a8a2a9435886ff0fde20e42df8a930c921d4446c817d060a17fc6f8839f0c821acc2fc417d968a2bc455287ef0d62223446386ff10722a4c324875111b21254701854502fa12ac00283990bf11d165b289650d6220dc41c8c1e8d67239c305464996022c2c35d888d0f3a1d1455187bf0d6517e62fc864908f224fa2fcc6bb111a17e469085891546099a549ca930b1d0b862d282e0954b25945a244ab9c0212aa4fcc5e117851b9627a86b0895716d415e809d0dc905f65a28af10d6212542a288e9154e19042558b3b1be2333c3c6815114c616d4372809d04d623640ac817c8f1b0e643c648e18ade1f7a463caa513f1098e1cc839f04c51ee60c2885d03e91e6602882b884cf1d9c530860684c7099c131478d860a0e523a2c6bb15e222343cc88c70f1a23843b387b9166e34843a285f89a1b1e145274539912628dc68685388bbb29342ee836a9a4322346904e058b562932701c2fd168a2bc459b89650c321ac451e8837107237fa700c01904d537fe60f887882fb07640be4dfd8b760de2372c6e51a122412044c5b501120af2360c88d0d8131264468c489bf716d409a8c7c8e8b29ac4ce46c18d821d123a8c2c5057e1d426fcc04d071d2dd654c8a30921b04bc09a82bc8c83190448684f492bf2d144af8b7497ff2ffc5a24751911a1aec3a8426b857a0f6c026839684cf09ac13382bc98a71d9c5308a34811302246294bd592462f526fbc66116f10c9652d8a5d0649255633080550e55166e2cd8ad712a92e5e6d58b971a7d18ce29686329beb19ec36f8d7a9be717fc6f8c04d1bdf0e7c5bc4475892a11d212bc257000d37b636a8ce49bd71b243a24dd59baa) (q (ReplayFast.packedGroup 6 0x25843a2463b8c7601140e44db385fa28e2176c92b05d9368605380a511621b541d94d7996222d124fac2bb13ea1b126b4c52d065e1f6a69ac313062232d2665c9191995348617e88931465345e17d83689a0f259456f4cc98b7a2b1a64dcc9b08c532be4d1848d8b3a27620bcc48d02f132b60a88dc08327064c19e898c957b1b5450781d48aa32af42a84ca58ca220141f847c3819a00dc3e14c7992522a2a4ccc8311331314e4b88aa897ef24a44958d3897eb1e5c5decab315112e6e0c08b609727283c4878cae96db14b45b64b8f971e38725b6c32f1371166e1c3859a8e3f0d5415c46db89461b6a07bc0f70e3d03e62df8b1301f238047114b6b96261c625acc0a519992d2e296804102112d1e24f831118f1234e32b88d2947728ec15e456b924615aa577c53515192b9632782ec940f11e45ac419d92e2281c49286c7033a27821dac3b519922bcc70c8db6833b1b1c0ce89250f5e2b74197848b11f2281c5588a8d0a5e19744a84add95622a0255dc3bb1c7925464a882ed0742390a554cb110c162fdc38a4aa796860a742314a9197a229de2b98ee4833b25c450389f1124a27840ce8ab11a2d29ae04e8db290eb1b6443a8462945717fc64f8bca943f2d0c4638b991595286e3d58dc493a71e5c6e2498b8e8202f24abc6c9141a2baa223c65f157e111a480cabb1201252e0b7816b02a2255a49ccc9d0949240650d855091e30c4c47c8270913b0114385489b912e218e2528b448bdf2d1425d85ee8d071a0c34b8604830f0c4c0c3485380420064300481b853a287a29cc3110a71206600f80190786109c5a4480790622a6a401c6bd1416156a400c2bb0cae240a222c32f08891b460a98a2a8bbb389c368435786ae35f406383031ab22e6c6bf40e38d7e038a2c6c32f0bb90c661958318862b0c542c643a982a6382a09fc3a9027d1f0e0088b4a8f132224683470d8e1a2d0a00bc0171c0d1b063608b428eeb209c55b40f9962203e23b3c6bb0c911b163d486c48c670cbc319475b8a5a37a23a8c81b17791c5e55e87168e9b14b46bc471397ea2d0a388cae516891c3e4968e328dcb1e943c4469381161dd2343c97d13a512ae25084aa80a30d1c028467395de226a0c3c157030d199e4bd8b928c8f37d46284613811a1022305cc1d168917e600e801915f9167e011801f15f914e62de842c88e71e5c30944698082214a20cc2fb087630aa201c73d1b950d9e554890086ab17a4579808f16590d4e252875081eb10ec61580f5086509b62dd85ab03f906ce63681b2846b109c138400790c6001a0dac82912721a1c3898a14836712946574047872a011c1c54147925224ac5a28473125a051c7af81b30f7e317a0d9cb45125224ac62f846112321e3c2968b45139611b44e7847308d224b436c80dd031e148c18c8bf905aa05346de8c1f0f0a0d540da4147835e356418180c7001633541c28c511b621edc1a98da312ce246473487cb124639f434d87d708da0d9c06f80dd1b260ed41c38ad71d123a7c3ec826d168a273c0d98ab301ba248c48c8e69125224ac6d18f8b139611b4239846908c224b436c82d5002e06240a68c1f194e1e142c5823b1b6e1a543ad8e711b0e33ec0da8b1106aa3b343c787db0ae63b5c6bc87e10f56051c11a426d97f20be41364367968a24a44958c5e836b2acc5a287150dfe22fc52a81b515da15942ad423b968a2c4c31541b388da24b40d987c917f108ae44982cf11e22cf20a3cb430536037c2df891908da11a4230892d17f22ea40a68ca7162234cc11d822b028e089c2018b6686a72d144e7892b125220a457986b086330be41b388668293009c15c4147828e0e7c0548354828f051c12281491ad20f6a0f8ca6103e22952170c29f05c1087610e8229166e2b3459e426d802e381a11acf2f063107a60538666835f273c4e281af125624a455989231232272c236846908c224b436c8a99168a10645e1873f0b3e07a44148797151209b42f4898b15da2ba456680090bf214541a98a6b0e9a08d41d0853f167e0e521a9c5e105b214b456e86d084db2f0c39d873915321bfc1a98a71112616243b38b37100e0b3c136874c86ab16fc0a38b1102aa355a0f4c1af125624a436c859f139e07a439f846d08d224b435887150a722bb42df8bf905aa307c2a186a3014e1c44387842b16920d543cb88028b3f2d0c2cf879f09ea1b0220cc0d1168613d432441e9925224ac5a28419156607a461b8a990f2e2a220f4cab301a203744e281af0db22f0c39d8739168a248c48c89cb08da273c2348461125a07a406886d917861cf439f846d08d211845858b011296182c2df8b110f2e2a2428484ff1c9e2bcc7138d568c170d4c2ae860b17861cec39c84ff14e2224c3b38b370bc20bf413686470e9a1f0c381460b8f2e2a220f4c60b14ee142427f8e4f14d21c544498b83173e295c3c281e91c662b7460f86610b6a06d439582c510f9182e54c8797151110665a184f5083117e65768cac8b0b34d418883948aa72acc54441af835e2d0c3c9888d095114e61858866894f1e14548441996861e4c2fc426787b6099a20bc6e516890c667668819063236821aac41708321c5458982bf168d099e1c98b6b072906ce17c830c835f06cc06e846d08e6118436c81af06aa06bc06880dd08e61b6434789cb0f2e2acc54c82671511) (ReplayFast.packedGroup 6 0x2c2c17f8ad504110bfe3d58ab31186095c14086d704e60bfc38d85650f562acc46188651146242c4ed89d90e0a08bc4be892b008a32b40e442ff8ff62c3c108890b13b627641e1822f12fa24b44958c1f195a0b543f28de884f3030c06880790f562d1462b83dd196a2acc140827d0dae09cc13c857f118601042e28b6105fe2be437282b1094a309c17c861a8563276c104889713aa122c49681090d5a17fa13cc55111622acc3d58a9910f232944438929125613d469383a5111e220c60f84a513b6122c33f887b011e1ac415887e715d2054417e8a35119e224c13c86970ab519fe33f8a688aff230c23443dd968a1eac14282810dae15442bf8ae915da0f745b68e01140637146138929145e349c3728885094a1cc45a8457f84ae2acc3d58285050209f413985bd0c220c3c5b68dc50fe22a6429a82d5106e0fd42bf81510bf637a23f8ce01184e24a425284f50d611cc64f389da8d9724ac6934611925a0cbc54045c98f5611c22bdc4951162214c2fd857b014e234427c866107b612622bdc5c9158d0f763d58ab308e10ed612b8311093e16f40528cbe870f054451a437994c21de4529432391ca0c8c137815119190a2e06881468293224c192861080f3217c34d8e690fe21b2c1ec80c700163bc412b828505021b5c1398b4510ce3ae42bd87f10916095c42f8b4510ce15cc75c8e690d960f64063800b1de23b347978285050209f43198f5f02920f0c4e1897d12f610645c282ef18a2300c5418a811b622a545478aff0f6e103c21382bd16e638b403c85bf051634ac5a48b05014e026c39840799c8a38a46d1883112ce36dc42987cb0eee01e479f85af15ba17141c38d8907b905265a2885f050a18cc3f888671de21b5c10489d5125a248c0a48a9917e90526601848b04e60a1443d8c0104ae09f43588af302920ed406c80d5093e029444b877706f20ae21dacf2f04ae3b342b98eb90d3639f473486cb07b2031c0058c511b621edc5798da312ce1f2c3eb856f0fbe2f8460182850c663d7c24582731ca20ed45b38d9305f20334064871e8af7276c4ec83c3045e25f449687e505de24ac4918c1f09ea39f416a8be30b8a33a466a8a3b14e600c470f8db11b5a1edc33c87cb0fae15bc31989b91ebe3cbc12b8ecd0ae639f436583d9018e002c6d887b71b5a19e43e587d70ade1f7c5f08285153215ec2a78a49076926e66018f5f1e5e3b342b987df17c21a6c4918e7d183e0b545da8535076a1b942de81511bd115fe589878086f30c2c65f41498a9616f418785b91be20de42078e3100d205242bf48678dae25944f689da90bf1fc45a28b7d168a1b5c370897d05de315a3f8c32d07761f943bb8bf88fcb0c2c43343338b7e1c6217ac0df01c22fe4199834905e9189e129887c8b372c4c457857514b10ed67c583b50b3515d652f8a61132d146e27a871483f7246c4d441f5808214d428d40b9809a07ec0fa40b7816e02e40e7456195522d121eece7d18523a243e68a110ade33b476b87e517c21fc47748c0d16ae3d1c7ab863f0aea0e9c2b086271eaa3d0c7998bd11dca361c769430d99c22cdc51c853510bd095e1ee86d704ae0c3406e88b114160dbc49882cf1af205d2186c30d127d230e29a852d151121ae2ed852d0f1e35dc15e47c995022bbc19788c2861b282c36b830d04122d12186c9711689095e18682570dae21ac2368b8b0f922fe2435ca0b168a25c41044471850a0a04068814708e22a04256ca8d0a6a26e2186c28104ae2b4436b896d1122221414284ad08da11c45fc82f9061912b63d58b6d0959148e5598dfe8a37337c45f43dd8a460f7454d8891110a21a443584ad968a282c4b8851b1406279c2564c3f8b4a300254dcb450a4630fc36b896c905f20bc54d4c3f90e620dc41c8c1f15662a021eec0e11c9e095c3e48bf907ba2e2a461cd770bb91dde0ae88c28a47095c14282810eee0cbc29685228eef2acc29f8cf28e3b1ddc38e43eb87d6340a5c7c2bb0b3a2e3a51dc6491b250e461ed854b1bf228ea183c3db060e0e42601c023003e053c42e8d468ba314d454c85d092ab12844aa4b1783f6351a57fc5351532222a52bc3991a2d22fe29a804106c512b64b884ad117e30fc573471b952a22444f98aed0e35280e5558a8f151122de49188c08bdf2d1441b893684af095c55987ab0dae1f745a2893f106e307c5408c3712e2282c10442578fba095c36b85ef02a605bc72647dd968a20e449f45ef983e30c45a2425784ae037436b88b115661dfc601425784ae05143ee88690bdd1f760b681450dae349c5a2425781ba22dc58b86d711620dbc5598cf304e62d14588817515fe0b3c2f08657126217bc25d82bb140621a437f800111ee17a45768bf914ae293c055855f0fba095c1124d879ce2361a689c9d91822275a58bcab7104e2d123e9c76b0fa512364f8848c955f22c41b748b7962e22dc5578d129b0f361c760445584a21152728c399073e3152727cab319e5390e2e38adc9c7b33145fc41d38162074a6adc4951ab5099e19682669c67125421382709c4716fc6324e1b8f3e3122705c0f100520ae2703c427081138063d58c4595662a02381c6d704e621a4413881f188a024470d8702965324645944405812a10126fac5450a45367e4b88d9e984722746114de980ba07242138025057201a40338b489b97))) (q (q (ReplayFast.packedGroup 6 0x9a217ac8b10b4e27544ec822d091627c446a88d3094a13d43b2832f143a09a410242338dae005c03888b105ea08cc41c8837183d08ce00b8229046625f41d48c1e846724b400b82290dae09f403888b10dc2276c503889704660ed403882730dae09f4140801700c6029c123826912d90ed62a4854285eb169c4ea89d9045a235446986e5094909a6444825310d508ce4588a1d09b61bc4307848d0e5d018e45880c11062304c34e86fb10620cbc609852d11621a74060822d12fa287446a88890bb60bd44e183b502a2018c46a88310772307a031c2cf000a08cc1348705007e17ac0318b5f1a4632ba382cc550bd228ca17acc1309ca25f4418822d143a22242ed83c30a5a276417a848b00ba10643ea46fb93aa276c114873d143a222426d86f1076a21543998151091b195c6e043b58bb62354296883100ba1f5400282cf0772307a17ac151106208b44be88d5143a0bd437d89d9032e12943be894a85eb348c400420582a230cc64041d184e210fc2138c5b175e2e840e84149892210e413840718dae005c189825705ea1b5c1028839106e12344138257002e0c4c1398bb3087e21fc1978071125605244ec42f5814a127c65f84330b7e0f0c17a420584ae0ed405286d7002e0c4c142828104fa09cc10285bf093e32fa102c0a5062630e43a1849f014a0c4c65f8e45112e25f42dd85db0a5a109c08582050e0a0e942468d688e87127c21943b58dae005c1898257050220c424f80a5162632fc7118743076a20c436b8b1319a627c437084a50b3225f420e8ab30da11d0e6b48c390866109c3c488068e7b264c35085488e5709cc2e280ab173908d61dd823488db1254236827084cf1254133471992562cea31bc2ef1c8517ee6d1858b0c6d05c60b885fa8e0b14b42f5859b007e109a356c0c90b8a0ff433fc2f91211199e2f08ad88c93300c133461b970a2f5c70d457b865a20c42de857a899320dc4004169964216d20b3c59b1a9d03a60b4816701d2132426180150022038a0f4c25704fa07a22fdc1731a21166e05b8c9f10f915fe49284168ab32c4c30e454f8bd2023c203451b8aba2d445748ae689f3027440c439787b60e5a085c48717f5041e083810b197d13964b28bda802f005c5a244bf956632e21fac91913c50c9654c84be85670acc3a1832487bb1f6c6ab43539532153a17fc9cf125224ac28d42f584121c5213cc5e918ca156437f421d884e0bec1944079890e31f2038c3531252313200bc01704fa1b5c139807100f21e143c1877f04f2087417a85bf09c22cf217ac2730dae09f403880790f0a1e0c3bf82790c1e17c42ad8c4d094a24a44ed86f11a4d087645887830f0a189c3bf8ab30f56290417a8ab30f56087217ac60f0be224d4252857f112608242bb883e84f3189c55987ab104a19a42df8b3d043b391410e87ab18ae2acc512866706a624ac61389d90c22052210eca8d125224ac1a94149891621aa03ccab3002e095c13e807901b20354052827902921eac27084e5183620945de8a231bc9052665a8a4f0b7e33145f180f301de21fa03cc7ab1566005c13e86d711620bd426f84e109c6139403c861105fe1c6c2a888b114c2052434e821c85ff296458988530bf6090c1ed82f111a10bd62a88ab30dae294c17a87ab0ad62a546b642f59566293c2df8017196a294c1bc827d0dae087213cca5314b213842728b13104908be27f8535177908763d58ab30c22297c2a888b10e3617842f381490ab6198432b82d7014e1a5c123857f04a220dc1fa83db144e2de42848a1a80e32acc00b825704fa1b5c06e8071043a037406f80e115661eac00b825704fa1b5c61b84e11c022ef4496857b184e24a458988310f0218aa10ec379196a293c52985bf14be17842ad80a703d3299471e4079916213e4605859b03d101c606e80df01c2005c12b827d0dae1e0c0388c3709c23804496857a80e31e0c06e827d0f0a21f412880170c4e1b5c45880c101be038413c86610cbe1254196807101560ae407783db072501c606e86d704fa005c45880d10f061e1443e82510c4e1de455987ab050209cc10e85770e72156c30780790b7e2cf40388ab3153221e44468bf51786245c44e84ff09161702038c07110d21c5438c822f0561087636b88b1018209e432b87790aa22acc3d582cf1126001459e85b50b7e2c04307855b0e7a1cfc54e8a89151a13fc02e8649043a15a2158ca23151909e60ea872b1126183c2df8b3c80f31dfc060860f0b7e2cf452f88930bce1a5c6824071913a1d340e44017968a2acc36b801710f22234494892b1a4d005e5a282790e3601e43d583dd1566095c14086d704e6230c00b88b10aa20bd417f82f5168a005c2a888b10f56315c55988c30e360f7465a8379050209f436b82730f0a1dfc701860f117621f446885f10ab602dc33084a50e821cf439f85650bc20f6c59e8005160217fc54e803f00e22a3414582b085ff294c6ce87fb0aca0524627855b014e1a5c2bf82d5106e353417f457f983e0aec5468a250ccd0bd65a2801711621eac62b8ab311860f7465a8379050209f436b85bf0af22cf45278a5f0f0a179c653887d0cae18443ed84a5113616d417a8208802f0f74559828101aa15fc2df8a4f0f0a329c5f183bd05f2005a2bfc079168a029406e827907ba32d4559827d0dae32147018a4f14a6) (ReplayFast.packedGroup 6 0xb5405680ab198a17a439588bb043e029c071809107c2039c30284cd0d12131c197886a80b30eec12b8017094210d40398059065a222421d84a11c4e0af4507804680b3005c2508257050209cc13e82850dae0eec21a8059020e09a44b641078f562acc1968775151a03c44a2804681e310ec2138bcb0b6a0256057822507f2089a02cc53515322a5c19687db084e201c2cd4025802e0164012832b09be0c3a02cca0f004a21bc1888017094204a408380f1096e0254023838b1c02272c02c4107825216f412b802510de0c4400b84a108e20cac023838b020e0166008801500b104a62de802504ae0a04139801704fa128409487ab0b6217445528ab3138e2a32094c32b0e8a16141e18aa480d7128415c8a0f005300a410040258502005c14281e9004a2514460832f025100960f48281050a0094035832f02532acc3d584ac80d7009429f81e904ae0c4400b84a104fa24b455983270f56011c1ca8661004e22c403581290b720c6a094c6010b7a058409484ec80d70ae42de8c98804b2d143d58ab3151214d41928e01125a07a412b8311002e1284140827304fa22c428184e709d2326465382b9004a271c0358b350cdd140e00b84a104ae09f43c68047071618043308027063616e415c85bd193107a612b8311002e128413e84df09c2326445881e9141e005a0f4c1e91c022acc3d5892d064a1e34023838b0c021984013831b057238246b044d5925a14d428185f488e31eac559847080d70c4464c8ab30a7e365c2f48af3120e32fc3ed806b057a16b410e802709aa340202cc05700b2038a2e4c7a71165169e3d58c568af723dc66c457792e20f0c5d145698f9a1f3c3fe8e888aa301542a2838a8a932afc62543cd870a0f322a1cd6b09a114de08c809b022d146e55987ab1a7513763d5867489b7322469f44d19ae635ea246c2fb10b910c660f8e00884b023c1118caa87730cb446543b5867a10921aec0850e450cfe579833285ff16fc61c42678042008c133421d8046007410e42f5920a338a170c435085e1284468428f856a0b0c5a7426990620a3a12ac5ed071108ce4878586845b1bb44d5421595723632107cdc31bad081635f8b2918222b8a0fac9191c41036654b81f4818322e41ae409581b2035460d825704fa0a0400b831109421b5c2de8107197e026c060406f80de02542184201804e0e2a0f4c4b918361ba4013832681832d143d588b7062212840608bab07b60e2c55984dd150219a44e388070fde17a43c440dd970a223449486ca81830e4c5598610804b283c2508027004a27ac1c98ab318ce0f6c1a98af8802f005c5a240639afa35fc408881516a1017e5598a54802f07a410080631162005c1898257050209f436b82730f56085424a8ab300be16fc5898a4b01820cb424a83130cc2195c1c5856909f6166c24a8313175e0e7c6ad40c18fe623441198cce80bf081455980630f5608541968257092a03743ba81e9040222c400b8313050209f436b827304d2151427d820f00be018c10a832d04ae12543ba81e90402005c189828104e603043308657175e0e2c27a856909f630e47118b7b08662f142ed82291c6503061028ab300c608541968257092a03740f486d71162030400b831304fa13440ea80a717061e143c1877910fa179c12a824f0b76001466680470a6e0eec0a482e1169d017e11686610cae2ebc27a8569187210ac63480a70ab617841e585db145627ec02f4269916203041c580470cc213440ea80a717061e143c1877f0ef23334002860c846707b4121422d9162360426842299742017e02f81ca840b07a40318c37040908563d5820100c6037436b88b10182005c32f8ab90e5e0754116822919ea25b4448865f11de162410a82ce845b018c06e86d71162197c0ea8ab90402030411688771b221dfc3bc860c845b2ae40f48063186e17220f4ce01045a1eac0318bbd151e2a5470082ff00c6037436b85bf162616244a081e8845b0a2c0314229951e2a542c4420595661722100c0170452380400b88f511da1b5c13e825700c6038406f80dd00022fe4100822d06261eac1a184950aa222c44408891110a0814330838b112e08cc39f85e10a36203419f42338ab6029c4f742058e5e179c39f8779040a146a10ac779040b2ab440687fe8403085411488b101820c4c43988310af623b447a8e01092a0d0c10086610e5e179c16c8233008e08d2100c343092a03045d7838b199e08142ad80a704020b5c6a1839f07b6055466642338a8a0812100cab311260804167420595661ce42f0889304030cfc1078201159a28ca038c5e915e23922031c01704ae0a0413e86d704e6018c038892d045224ac27a82050ad2349c442877515c61eac501871b143614d43ed82690b7e2c4c2c4855d0b36156c4f38427014e08cc4ed426989ca30e47148907084e103c20489db0122023c04684a5057a1b9438e800502a2199a119c3c31691081600b80710452018c49584f5125a1b5c571825706260a0413e8273093e286c0528a990a6a32fc2df8e230fb630e421984270b361e2440340719c02018e13986d704fa0a0400b807100c614b4119815105ea24b41148205107225f43b386e1140e166c02e87751aee1f52102cc1f125a054429688b1018220dc3b2875f0ec628741028b3900ba16d400285e1059e15dc56c848b180a)) (q (ReplayFast.packedGroup 6 0x9c408885b5005614d4633856b008d00ae13e8257002e09cc1408025116200a43d5801b168a0cb4035805b1566293c3c2887d0942329c5fc830b04e20bcc08885b504a2189c114802b141e0e4a015c02b005e072a02dc257002e09cc1408025116200a43d58b45065a01ac55984a104fa0c4c4a4827100b6005c2508257062609c44a482730502009445880290f56006c5a2832d00d61dd413e8785148a21f43138ca717f20bcc17e81110b6a011c6338167070e086454b85dc80b71fcc33084ab0726319c03786510b7e252418984a10fe62fa433082d709560e4c63381250b36016a037c59b004e31a41148a2a80d72acc250878318762c4c6258cb51a6a069c3fd866117d212ac138839305ae319c0928c4f00b708a415e402980360cb41408017050a00a455987ab128a23045778df48053006c5a280251566005c13e82850dae016c19683130b86099c0358633005101ae05b81ef03da12aa02dccb500b60c2c3bb8bf880b70cb42e18267073e02dc69587850b7e293a02bc4270c260af2026cd150d29006e00d8b4480532acc3c18a1b142628047008c27161224a4442882e804f027403782468037009c00d828104e609f402680290b3613dc28d402980521d9a026c04d1566016412b8029009a009c00d8025002e09cc13e84a11566015c49685071c01015e02b84f70a3501666b487ab0a3618443ed4057884e015c2df82ff00cd015e213806507ba17fc03483c31aee0e6417d86b107c2098402c8c8c8053013401480271566005c2508257050209cc13e882710e613d430882d100ae1d342cd805b0b7e1f6c07883dd0bfe01940348d7705720f841ef881e80b7095c00b8281004a013455988730c22015c3a6802704fa09cc2cd805b005213d416884a10fb6109c032806700d20f0c15c8711015a02ac2f48627039e18ec38182fb02cd019e2fe827116f60c4c1828d0d1999019618580f304e1016e02084690b8a03b4244836280af2acc41b88391bfd013600d8ab30a12365a016c5bf0e2100a60b6816f003614242184027804a2c4c1398281050a09f4134801b1566005c25086d702c22a942f4897d138e25ec03580270a8a22b43c188d5149e220418d8d4b0626198416b8baf0f120f6a013c2ef1501006e013801b04e60a04142827d04d2019200dc017004e037c06a8a131402283c064806900ce0054009800d004a128412b827304fa1b5c458802900ca209c4348873020e006c2df8247048603a405980ee8037006c26180e9099e016c016804d08aa03bc43e81650b6900b63308a6114be178439a8a5d07e2015c001802b005e224c0e08adb13e614542f5401b967e10cc21d843f00360af4197804680531b5c13e8017004a009c03384a105a628040148a0f0942146455989eb09560e3c182839f016e00b42db4165884e0c1421940ef83da0592032c01714262804033802504fa019418980ef110a36a44488b3d0aba16fc5568e0314a503be36b896c80cb01a4033806505a6005c250825704e632642198333067e225c64685cf138e25ec0a88e01084e35a41d48c6d0949038e1978df0805b1e142df8a4e8053380450d81070e3610c43878a8f110a15742bc4027804a005c250827d0dae00a418980ef060a00b415c8e0b004e283c5008a13071e05ec0168e0b002e128401480ef0572009c5078a1314020c4c0128257050209cc13e86d701c62c4c3c18a4f14a236a453e899881c70e3c1cf8305016e0c1407180ef05720b4418281d1104e20dc25285b50e2216fc2ff80af044a2dcc11341d18d620ccc4be84a512f613e429687850752229c0a885a082f732d405b8ab3020e1e146d48a5281c717a457985b501c6315205bc39f0b6a21f2016c28104e609f4142802d02c202dc01680ab015a0b540148305050209cc13e862709fe2acc0b388791bfe20e438c416184d22daa094c661071d02de05580ad00520c141898025050209cc13e851b196a2acc43e8627064a02da016c0ab0b4e00a418282730bd22bcc1128129050a005c250827d065e177429285291bfa16d4127826518fa05ec241802d096504a6700851b125a1772016c02d025102de02e80b7057904a65078b7881cf1eac5598a8c812b25f450e405981560ae2014c0590b7e00a41398281050a09f4134871512fa25ec00b8025138e2acc04a40e3815e089204ac8d50f06107452a8a23151901ae0128017129225343c18a4e8053016412b8b7b0b7e005c250827304fa3914014846d065a27244e089cb0876161c00d8094805301642df8e4504ae2dec00b84a104e609f4014810d025100a65078161002e128401480590b7e009413e83c301e61c44035872b015a038c313887d01ce094426683db098e0cbc1ca416184e210ec00d8427008e24b428c8e00812b011c11a401b8036094404a8ccc8253005c4f5892d065e380202cc257002e016425080a5197d016602c8017141e1284140827304fa1b5c09487ab12da08bc5598107107220dc28c8dff0f1a011c51541299332384c552410792da38046138b2280b3095c00b84a100b210d4507828104e609f40838129002e271c1978e008253011c2138129162618747134129886a22240784107886a306455280f10036011c4968e0b1c0202ac44681d080b321a400b84a100b2283c014802504e609f436b83c301e630640358aa50d62) (ReplayFast.packedGroup 6 0x7f66308cc8839707f40e5431b8f4a22c422340938792024a187c8ad16310bce5598c1f10f10b7e3bf85568077053c15e83ef00750ace0478b2c85631e2c623428b877610620dac1b505750a16159855e85030bf447483aa84fb05bc25d8b3084eb0bec2968dba84e73ae43c58a7684d32d145a186bb0b2108be129843f14d508a6487897b113d01fe1a4807e84231e0c5a642019aea33fc3fe876083f70b1442785fe83db1b3c35083b283d30a6c2f541e7853606240a68c5a83a30ae401c8c06839f27f439841c190522d120d6cb1d1365025e04b842e83571694155847b0e91069e00b8474833324bc2588b5e832b18d4572417b906e22c46244165811e172a0b0c4c50e29051e2f689a682772d0c3d388370ced04ae203840d025604ea092c48b08f2339208ece7d0d361f5a07dc1ab038d020e04185ce81df046c01dc03b01f901460288b4481ab06042324071830206b46b58d7d09a101be48d8c6c80a30354323838519aa1bf437386f905ca33a4037811d024a163c03880ef00a205845a1891b01f613d43518147014e225c532416185f20eaa028c647070a335437c80d500de0b9467486e70dfa0474092858f1b6a01c40778b430606058448d80fb09ea01441698687028e0ae434b814d112e335c6b285f30a85058606280e90902023c15685cd0b9e0fba077c38519aa0b94674800101de0f2419c40ef8a5a0e1466a82e519d203bc3cc40718b1e2d0c37386fd023a1c0437c82ad13c21c94065814700e200043cc8259029a2ce20a3c839107d049632382e5185e33a208ec3c312fa25ec4e7847d077217b4038cb4309923832037c0d500de25f44bd89cf174d01be06a8647070a33541728ce900de272c03882c1018a0ab47008ab315021ec423140719c022d0a037c647070a335437e80f105ca33a406a80c50dce1c0418182ad13c224b4494891918be120403782c11246126c49680c5111a1b7c2578d7b118e35cc2358d6b067201540cc819503ce0ae4185838a80df010408e838519aa0b9467482ad08d617942ec812508d60b94674838519aa0d1406282ad0302051c235838519aa12041728ce900e2314c13a806f061631ca038c181070a33541728ce91596105c28d888b00e1051e232841706721c7a092cd6b1ae635ec6be8d7f0bf2167c106804109020b04062833900d6049408b8cdc824b2ea45538af1082d047608e888911cd047646386f7030635ac6b984171af617a46be85f90b3e02240d68108822f046464340f18f5e24ac4d440e9808214b424083370211035607880d501d20c1432382e519d2127c5a2838519aa1b9c38086f9055a029408389db13ae1c9c394892d125224ac62f80c30582350c02a8ab30c120b4c0928463063a2ea2083c3c3087609c2074c0e9020e2d1406a8647070a335437e86e70e020b946748303022e0b946748385028e335208bcd7b1ae635ac16680a5022e25f44bd811d135621740a98bb518be14d45cd411785ca33a402a849f070a33544eb89291256317c061811718060fba08ec09b093e25f44bd84f90aee03cc4d585bf1c8d03ce1e1843f086503a608380d50c8e03c4181811d05ca33a424f838519aa0ab402a81850a8a03a466d82cd01e614b42348b5c823b35ac6b98d7b02f635f46bf820d0422081c2cf85f905ca33a45a2838519aa1bf437387010df22244092811d1afe35f440a8207093e2d144bd859913b61a045098a0116a20b7c0b28146823b069c08e8305093e20c40528427197e0bfc138411d82c20b94674849f070a33540c78d2f0bc6175c5b88b4f023a0e8c22184850965058607d8207093e1ea40fd832f0a5a02940a3830516961e34338842d090a123c2a08160834f0b946748385028e33520bdc2e519d20e1450f8cd482cf0c7431182b882cb0c145a5878d090a123c2a08c6282c316ac63141478bf22bf42da8692824b25f441c883f0e4a276a07dcb4309ea3832079c2e519d2127c02a80f3070a3354182885d014a045c07d8d6707dd03a618580e8820f191c1728ce9070a33544468a1f15322fd2079c38519aa0b9429b8ce881e3191c1c28cd50e02248c25a40ef84b211a2076c8b911f503a61a0838a81bf13745a140d58c8e0e1466a87011b3e2d1205bcd6b0dbe1342056c96718f502ae2f68ddb0dd501be2df871480d7023c5f883ef023a114c5bb4069925a0cb45b24067941e2b2202dc9f10b2900be5898821085218a2015c97d0d0500964168cc0803717a46f240178dae095c13e801704e60a042508025168a1eac55985a70c2222c401388c300b200ac0128b451566169c36b88b1004e01643d588c3002e128412b828104e609f4418859b084e006c1e18ad500cd006e36b801b168a2acc45880270b4e1eac461828104fa09cc418859b107220dc60f882700b218444eb848b1aee1f242ff85e90b7e1c42015cdd100561e0c5898de5154a017c4e382b08057166c014806907860bfc1de86b110f628ac72882fb1aee09841f082b9029a3232014c4271aae16fc033402790f22c9447f401b804e006c559828b10f1009e1dd80d100521eac12b801b168a009419688b1002e1284140827304fa01ac01585bf004e2d141968775028e11842d3886b1c0100ae02d8257002e09cc1408025116200a43d5801b168a0cb40358ab3094209f4527878510fa329c5fc830b05e6))))) (q (q (q (ReplayFast.packedGroup 6 0x17ce54c89d28bbf3d7c31f45d192462b7217bc2f70579114e45488bd16a1113e60f87c686530ca42278453169d13460ff84d0806307fc01845b1908e16c21d3c38f074d173679985b0878f3b941e345b996ae1fda2d8cb571e9115ee76b87e28a573b5c77544ef8f421f12005c00b0f6d12de3d087b688eb3e2c3b844439f161e1a1c7cf8b0ee509de4ea827713ad05ae0b58442857715ec15d42798b7e09e20b0c6c7096d008e0b08b44803b008c00e416d82da2d0a1a3c4ef168506861a381a0869311d45a1430f861e2d0a171c3d905c506ae29581aa805720ac015432b86560d22006c00d071d0f661c283d880fb01f415c4031806235ea2d6cab30f562a222d0c56f0fc10ec61cc83b08b33122465841038d922d144138c1912f622244be8a1c81ef040c07b459592ca2eea2c8c9d70b2a25ec46a44ef8f5613ba1e5c495065a325a06bcab30795028606b80a08b0f0a84599458594c608722bcc09d087e2d22133c30504cd15de0228b5e8ad70b4c60f43d19d7215cc1e845578aae36fa2b4c4a513ad15664cf84f88403080476044ff9b6e13fa2abc1ff1abd0a4e15f82570525153e3dc82bc88cb357c23244319aea10c22a1c9c50e0d14de6e48506886b39c421a44ff9abe13fa230cd5f133d06f60de8e3e834b36ac23041a3834a068a21ac4070869069e2f681a68a4b128424b89de8a370cdc23c885a8a331a6c6a841a383461c2a1c6c311093e0e3228acde1002e377a288c5bf0b6217fa119c9f1094a08ca285c96b15e2308208fc8b1023d074e0a781d28a1336dc2c58d8a8a0f1a6c68f45038b162e5a27fcdbf09f3162c26b44ab9b4612aa139c27317a113de3888a29167913be5a186d50ed913b616288ad048d0fae73883ea89d31af45bf44e787b6097c52640a181421a6226fce730cb513763c2887685632c4c2854273856209ca141c3c10505133e53983de851b2d0c2318b9905190b2e2dd82ca899b0614296888a89972d144bb8a74816f0e1405b8d588227044c1c544c9862216f424f8932898f094c71744559ad6115221acd1f086a1ff474244c38daa30c225dc38f057112de4958c40896b063c14d82928147028c1e08b2a8967011457c425f813a16ac12f8246896322c43c981f2834306840194491873612441ca416d82d605b441c86c0895f1d345af4385870a35ec6458c71079912b66ae8da482c32c4c0b044ab933e162c26b448f99d229cc32a401d892a00741828234890b28044f289e088f707fc6ae44758302373205ace39016a2ce2238c017052511b61f089dc88cb36dc2c584619b7e37521c4c7ab07110b961728d7b191631c46c1445581ba35cc64580b71ab2360a223c3d91abe1b7c6ac40ad8f4202b20b3c00b07c21edc4ee816681f32c4407c444382de1b42018c0dd006110d67508cec88633a8467d442f9d421f62214cc290ad1101e6148e8a87f32b5c2b443eb95ae3a2a1abc3571b61031e0638dae87c3031c6d8400b818e002a171c2e30cf90f7e171869487b30b8c6d64385870a19ea1e4c38507b10b96172867a8773054c0b7816b156618221a1c3e907d501fe371807e862b1b34400413f827e0c52187c7ab061d03ce4b880f2828f0d0c0a3410792e2041a06ac0d516850ece60e8b4480571b3c01543ab952e22fa1d4c97109f10e8e578854e85970b2c36d4179855e05e21c7c3310f850d066838b44867320cc63b409381ae024a13ec15704f90c7e6598b4485e7198416281130e5d0876182821c842b244c362420f922a25bc70e4191894a2e4a0bdc91913e2129423f40ad8f6e02b20b3cc7b063d02b6056831e82331eac10a41018ece1e4c507817b107218b2035c92700d5037617283d880e3094c349406b8cb22f22013c0271bbe1444035800b071e1edc6d78da3168622bc3a3406b9686031c1818d590f2622c435d888d09e101466db858b041d009e03580270606031c06e806b004e0c0c063800b00e2368c6d787b70f96259c35e8051168a20c44b640dd9b6e0e3c2c587cb1bae370c6d78da3168a209c55b40c38232022c07e40718ea201ae0138303018e002c1a08de10a2206441c787b70c8e36bc1728da319d20a7406180dd118e0bcc06a818900e235ac6b98d7b1afa35fc2fc859f041a1af402080c3053a2d140808b4500820a7424085d90bca11ac035896515ee1fba080c489011e045c5ad80fd057a2dfc24f810102cd0bce1728ce9125a0cb419586bd01860a7406a8ba91ad60ce46b983c31af627544eb8b451afa35fc5098a0113e6208440888150995009e5a280271ab222343648d590f3e25b40bd883905e50e3e6db800b0b161f121c3c0c70323002c6d887b6804f009c1ec80c70016378428887b71b5e368c2c587c51b6e06421a4c3bd0fc906462ac8b44805f0fbc07e4027968a1af401782e519d22b2c5598d591162009a06ec0c3058213ba017cd59032206046b58357001600bc0c78d590d7603745a2402f9bc214443db8daf1b46162c3e28db71ab22d1401786571256177a1a2c8371a510d061988341068a0d041ec80c700160cc40068de11bbe1f0c6b58d731c3e36c43db87cb12ce27743a88da2868b14441ec80c7001600343db8db11b5e162c6288da30f8a02dc6db87c3102d0d0619882e519d226fc4d08b431bbe35ac28887ab18ea0d5c6d1800b1b5e1eda193cc1f1519) (q (ReplayFast.packedGroup 6 0xc42ab472b8c6a3462393c7270571198e7aa86628e5315cc2d0439198060e42153ca7319d2335463d8de10ea2368c39482a71ab11ca617186808c371af41f5843508623ae44c089ed19ca39f2153c8af0c350a667348cfc82ef0a9c14c81768557121c1558c3e87a70f4c5f247278312329a268c3c909a202da2efcf590bbd198e7ac866288873d5c22147259eae177a2bdcf331011101e739840688eb3d7c23a442f885e15ea2b7c56f0af51c7e6f187de8dcf378c3f04679885e1f821ecc3d90cf112ae6af867883bf35d476141dd83ba077a223c44709551b4629f86e689531b445a2447b89522d0a026c47b0099002650c8008888f00c4223464d9aee131c15e40a1809e028415c40b982c6152c05c436186c213545b340258efa0092112c2631c62053c11242ed8c6a193417646039afa35fc10386028df72d145748b030dfd026604c825305eb13b417a41c5951e1bea0e1c1c5038608f2381c18504ae17b464a46fd84b219ca37dcaab064d1ade2f686f88ce7024c67746678516015a09fc13f1301190e44c864286530bec194456b9836199a060c6570181126619684790e3e0be40fa8b6683cf0cb45a185ed0a5a0c5c61b89ba80930cb423c83bb092a10dc20c83db057a2acc5b38499007e1f6c25782f90092079c29a87a7057215ac2fa43c585f20f12285c5350fb50d163648839068900c601880b687ef0cb42de8479086e269471383f71b3109fe348832d168a2bc44b289ed03ea1af437f8bf71ae227842fa8a01142614d45478a950d6e22545a8827f0eba142c17e84790ce51ade35e86911be6346c4ce804504fe1d7417e8bd9079519ce69c82e706c6195c0b041fd97460f4c24f80a503f9199e19787be8cb7188c14d865a85c3179c45a82e085b714dc16d84348c87201432187d2872f127c02a832f072d12e66658a97123227c438187b30ad1057e25c815f1b790b6e3338e7c82ef267450282da82e71de455f817702e60de45c185bf1b9d19166a8841d9d9a15cc4a9416b883a1c540b584a487bf33546748a7307bd12ae0ff84aa87a33b341e840478b7a14fc18880471aad18b66ef85ed0df5157654b80e6890b168c263446f952e1bf21e2c3c5181d0d9e2d1846e864702341914317968617b418b41b58d36347a003c6bd0c8a27c45a28c270d6e246433987a706ce12944f0831f090a284c580855d0b122254455862d036a235c167880b000d136e6db8cd519d20f6426d472387b236fa38fcb43058234cc0498ba8885708fc120842a8e3b1e9c3ab407780ee107238dcb4515e63862387c3491ad51a3615f8cc28c5b1a3431642eb9d9a15cc17544db9b7e136a385c3af18191c1e1738c568e0b244465047038f6a247454147018f162a421d7c573075d1bf655a8c5f122e039a37cc29b0df11bee6ef851503051be600b8a868def162c6d246ed8536095c37b46eb9976087a2accd5907b2368c2ac46e9941624c2373cab319e51b9600c86e486731d8c19c445394b6297422985748dcb008445d8b911a551b8e027807e856f0adc5a146db85362c5c11e46d7857e236219cc79b06711b4641c89790e291b366d18db70b161b32367c23118691b3623d81be8ca71cec3294601857e180214fc31112c20e5214ac295053d035606a8b42860f0c1c15e424d8b7a0afc0b182530499038666a83850b1e3562029c181065a014c070898c8d972e7c38a44a98f5612a2363c6bd1441035614d80d48d8b34a475c4107860a041a312c62505c51b060028c5481bf2d0c59280de8d7f35dc2ee46af899e34b2005c0c7001507f635780db03f91a8e5df806f09491a8634d8d1e8d3b0b0c2c646998d3e156a34bc2bd084e262a34ac09312fd190632083c68d272d0c1608664853f0a7c526468399aa1a0a1acccd519d20d62344c7dd1c0217bc60f448f99aa123a343cac51c0106be0d783ca8d0b32fc18285b68d0733a4539804c8d03162c6ea467d8d9223fa33dc5650b0119d66c28b428ce31de44a744e58d7e2e1c2728c0916c919be364879509ea23fa0d9ca0f121e06ca313cf570c4d146e1dd85ed0a3508ce10a8233106e3272334c8f116990d665398358899f162c6db8da319aa133c0df46678ace39a232dc8490571191e34288f51452296231fcab9124612f654c84bc8ab313e42ac89b705c518ee54c8797151118b639c8a14862f2d0c14d831685632afc158442d976e10b2307c971176102de1e480b688432d144bd8420801b2d14006860f02062d0c15f82a103022b02307c96517ee27b423f460d80822f72006cb4515e6040c5a182bf001a38640458021003210fc04e807b091238b425d815d199900360818b4300f60a845a2800d091a392c02084890a5a0cbc2b08362891b2acc5a28af3152e315c2e487af094a2cec41588291076237c5a28b9515e628fc37f400d82062d0c03d8b4515e60034244848d125624a4414871905aa0ae417c80d9176912362448103168612345a2860d17de183c54c8e3512f628f420d448d8bea14d406c848d17350e0e54c83828c533d5c7998f430c4f16e44fb419197be0642309c08b087e1032306cb450c1a183e6f587a3168a2bcc6f5879b1675183641587c68c1313541b04009961a00222b0c2fd0ed62bcc5ba41f9968a25c42b041f7871e0e020efc1f903ee07840ef84e716f1181650786bd132d) (ReplayFast.packedGroup 6 0x17dc4c18985131e2c042c48403153a1c240bb80450331078e2e38636839f00245838d650dca25944f68b43039e21c42e88afb06920d420e7c6bd12c214ec02a83db07260c2c5f180d4824f00245e382cd11b20f6c24f805516f2350c559853d0a9a078c2ff8325024e09fa072ccd501ca0ba20a4ccd5070a03960a48d588093039441c8837107a390a004c0090b4e00243d58cd50792001c6d180c700a2002c2c58db7016e24ec6ea83bf0d362acc6b58e6907f22d141a98e010b5a18446ac8535079a1f6c3448119125624a47668e7d09ea15cc35583410e3e3ae4350841d1e5e0eb402484c91e7e05ac38785bf181a0bac7788d531ab626042cf84ac80930024344800715662d141a98da31b6e335405b893b0b160f2406380511baa39a408c8e7d0d563804495892909ea0d0475c86a1083a002c1df83f91d9a1a6c2b9871f1e5e0eb434180df1b4a33f4024406394121c5a004c0091566278c0318b451622001c5598009168625c454086ff0bea1e9c2f48a2d0a6a09f43618c31065a11e435f4063956600244f180070b16368c6db8cd5016e24ec6f084d70792031c0288dd51cd20fac7668ab3001211cc6ac8b430536002c1df84290d363cbc5a285731a6e309c540871f1cfa1ec43d38981094a10c420e83ad0092354c0ef8eb91a5a27b42678ce9196e11fa024cb45000e34dc2b98f2f1d9a16bc76982eb0c8207dc79f8bd305763bc2004c5f3000e162c6d18db719aa02dc49d8de109ae0f2406380511baa246473483eb0d36248c73e898108620dfc6b58d59079a002c1df84291e5e00245a180071c4e248c48c837f139e01240f285e50bb2182c24c85e91c6101260038f2f0b16368c6db8cd5016e24ec6f084d70792031c0288dd51cd20fac34d8e7d130210c46ac800b077e10a467484cf1a5a077c1d78b43000e389c34d85af0ae61b9c1d6895f1d7201243c58f3f07aa1902004cef1072a0ebc6068b4512be2c444b88eb90dfe1bec3948aed17c207dc3808d2d0a121af400481cf00c50e5673480070b16368c6db8cd5016e24ec26b8e7d13021a6c6a986a51d710dfe7978ecd19aa3564003858b0792368c06380511b6e02dc49d8dd500160efc6f084d708521a6c55985af0ae60fd44918e691cfa0fac4c0871f086210741d6837f000e162c66a83c91b46031c0288db7016e24ec6ea800b077e378426b84291d9a15cc34d8ab316860fd473483eb0e3e3cbc4918e7d130210c420e83ad1c4e35ac6ac83cd139e0aec79f870f05d6354c0ef8eb91a5a342428485f91ab50dfe7788c0d0c8207dc79f8bd309923b4c67486af03bd0aee71383f7009109fe1cf803f1b29001e00387ab15662a04495892910462ada12dcb1d184e2e9c2fa82bb11ee289425f4007800e38644258b451626208438a897d12f62acc1738616800f001c0fc41c197c23034320415b97da0ae2003c00712323882003c5f31cd2378466a83c91ab20e142368c7b02b63bc434d86bd168a0c2475c8007181a107468f86ab1a6e39f20dac49f10fe0dfc1ee40079bc233541e48d59070a059c734846d18f60fe42b98ecd000e1af40ad8b4506123ae44708ef10c961a6c0ff8d371cfa07dc5e98ed31aa6260427f82e909923cfc387415b8692001e2f9800682932acc31d4007800e07e207cc97b12fa273c5d340078ae63b3466a8de1079202dc2368c7b02ce1af434d8b451a6e001c73e811d1cd21aac38f814909923cfc0ad8149093e02940038b4307760cb407c415b9de20c2475c81b5083a30341eb870e820f041c02b40f9968a309c5598af30e3a2cec25281c1083631e428580f88293378466a83c9016e059c2368c7b168a34dc08e869b1d9a15cc0038e691cfa1aac38f86bd14e6356426d89810862107433c8b4304fe17642f2801d092a0cb41dd8b45000e39a46f08cd5079202dc2368c7b1a6e39f4355869b14e6356426d8981086210746748167023a3b342b9871f184e2acc6b58db71e5e2bcc38e83ad1676129441588290836307c63c88db0b7e14d440783dd0fb618c469681df05d61c3c79f8311134a056c0a48395087a0a3c12d427f968a001c7348de119aa0f2405b846d18f634dc73e86ab0d3629cc6ac84db130210c420e8167023a3b342b9871f0d7a0e9c5a280071cd2378466a83c9016e11b463d8d371cfa1aac34d8a731ab2136c4c08431083a059c08e8ecd0ae61c7c13f43a79de230341eb8ef1168a309c1d38af30e3a2f4c59d8ed310561b146a946799de20c246068eb907ae354c7698bd303ef3cbc2d785b90b9a07da184cb4517ee2d9213fc01d168a001c7348d371cfa29cc6f08d5909b62604613869b0ae63b34797827f15e61c741d68eb9167612946a9882b10523b4c1758c1f11b60e9c40783088b631ce434c456f89be0802295c6bd13f110be33c868b085d0e9e79785af074d11267978ecd080e347c2b78be108923b4c6a984df1aaa39a473e8a970e0911262d78f2f1d9a14ac60685b90e1e11d479f838101720e3c22485b10e491c3e79785af0c8315c42dc81f686130c2432041f788ea1c940fb430999d236dc6ac8de10611171e2e38d0a874f16e42e684750e4a0e9a30bc81d19a10cee30b8bcf067514ee496832d16c90c2666a870f0c61081e1038afd061208721cac53b073a0e52399ca171bc11cc62b9867884cb16d413289bc8aaf))) (q (q (ReplayFast.packedGroup 6 0x7cc162844c80572bc43de87bb0f823494538400988b62a645598797001200ac19340498d7a248c5e08ce5093a019c4bd822c804b13441ab40098ed62a643cb86431711001e0048025125a2d14003893f106a20cc12d4007804a24b47008009000e0124026827b168901361c6804c800f2d14003827b1cf9001e0038009128e33541e48da3018e05244b38de118f600941968eb919d201240728a73088e0b6c20e85731d9a02b421488e11de230341eb869b03ee2f4c7698d53130207d47344049800e00244a385731d9a33541e48da3018e2d140a489671d722c4c012892d1ad62acc2f98e01009a34dc61381f50d360cb43088d591bc239f47348ef10f4e0f340568c7b0fae1aac31584a511c23cbc68f88db17c2107460681f717a63b4c6a989810092162c264895909ae33a4312405f85323b4a012c05f0012009403286c90d0d01960038e2680bf001c5a18e27004b00940048b45127e20d44198b9f04b501365a28b130f06309c032805f14462bd2012c0090f0600946138b4500ca2bd45898a230992017a024c46109f100960048025168a24fc41a8833173e096a012c5f30d36001c00489470ae63ae45a28cd514e633a46d18d5905d23b341e480c70062259c0058d3703ea01240268c271cfa39a477883bf15ea0fe435588e11a3e107460683d700ca28bc0fb8bd31da6354c4c085591bc22a9401284a480a7152c18884790776014c145849504d601cc046843f07a613842758e2d0e4d01966138ab318f22ed411d404d800e33541e48da3018e33a4539803112ce0a9c0044049877611e45a280091566365c61380f915ea008c2f48c790a16199a004c5f3168a01943448007001201340d88f3f009215cc34d8cd50792368c06380510016162c6db8d59070a24ec6ea83bf023a39f40328de101aa0d2426b82051de23724734898108621b9c4af8eb91aa60ebc60683d70e1d01260328971001201343078349009200241a48093059a11e41dd81b1014a10641a687850486107c310817f199a2bfc2d64065968a01940348ab3064901a600380651c561a6c73e858b19aa0f246d180c700a236dc0a4893b1baa01a46f084d71b9202840bb804c81433ae4283841d05d6354c4c089911cd10196003858b19aa0f246d180c700a236dc0a4893b1baa01a4004827b1cfa1a6c35e81cf03c6001c00480691b4636dc0a4893b0b1633541e480c700a2375413d8e7d0d361af40e7804d065a049c133849f0db60534050832b0616019421f8648824f377c26b81e5009a029400489651a121aa4093890483cb372475c8d1f083a0bac6a9898107ce39a20f1cef1017212e46068e691d7219120e7c58b1bc20d2426b8ef11b92303420e8d1f08623ae44c08a211cd101a62f9806882ef25946738d09039d01a65a280691de233541e480071b46031c028800b0b1636dc6ac8385127637541df8009009a06c479f857304f639f408e869b0d7a05dc25c80b91cd23ae43558d1f0b42192c3874177809a09ec66a83c9000e368c06380510016162c6db8d59070a24ec6ea83bf023a39f40348ef1001206c479f8de109ae37240e8864b0e1d01a65a2817700d239a20bbc1e30d3633541e480071b46031c028800b0b1636dc6ac8385127637541df811d0012013473e8177092e0cb42b98ecd059a1aac38f83d7083a347c75c89651a121aa40f7874483c7002445b834882ef002402681b11e7e1c3a034cab307e901360bb8069000e368c6db8cd519d229cc018893b0b162d14072804d1b4a0f2406380511baa00240f183e7000e368c6db8cd519d229cc018893b0b162d14072804d1b4a0f2406380511baa22dc73e8dc90d3601a47348981086210741758d531d72339c41b8839183e38020f1c3491de2303420e82db1d721a6c3638e690c3505de0038da31b6e33546748a73006224ec2c58b4501ca01346d285971cd20f2406380511baa257c75c843500d200243448de1069206fc778856f0e1501a62f981e30d12078c03480070b1633541e48da3018e01446db8ce914e600c449d8dd500160efc072804d1b4a10a434d817707ce078a0bbce6907d607941f581d107ae107468f84311d7226040bb8e7c83cb0744778864a83c701a4003858b19aa0f246d180c700a236dc6748a73006224ec6ea800b077e2d14072804d1b4a10a40048de1069206fc77884070c9607442cb895f1cd23ae426f82db0e61074676685730d361c7a034c0690d1201a40038da31b6e33546748a73006224ec2c58b4501ca01346d286bd1d9a15cc34d81e300d2079424a801d065a2d1400480070a960c4421b826b1c4e07420f2cf3f0e1d078e77884b91cd202e475c81e31da62f4c0fb40b9968a0d146734069800e368c6db8cd519d229cc018893b0b162d14072804d1b4a00246f08349037e3bc403484e912be183c7348eb91a5a137c100870103ed01a6004800706923bc46d18cd51b6e33a453980e5009a162c6f081bf1686300c34d800903020afc003858b19aa0f246d180c700a236dc6748a73006224ec6ea800b077e2d14072804d1b4a10a435e870f08923cfc75c854b01721804637896500d20e6414f41e39aa6260445b8e7c83a3037c700419986561ddc0e84177968a2bc40bb87b30f6a112c358883903c505de5a2890115622bc435d832d15ba1d3430a892712422a5454784f5082e) (ReplayFast.packedGroup 6 0x1345a18b451b6a019c707804909921b2437982ad012e2afc48789570ac608a402d89ff129227d46d4877f14a5025e2ed804d16862d1436486f3055a127c6d08abf00b2025c17f8e23020e225a04bc49f000e14b45a2804d1b6a06d465f83c3060a21ec62a4049968a01345a18067063622c40244067800e2d140268db5065e2d0c6d08abf0a5a1b240338097000e2d140268067065e2d0c6d08abf0d9225941a088711a1220dc41c84f513ea151c46a865d12b60bd404c825107b638fa04bc4790356007404b88371072151c03580590b6a026c2ed82a500d216ec2d58a4d1c7e0dac02282fd1c221ea468c409b968a01345a1806b107220dc04d804d16862d1441c88370776001c29685bf15aa373c0da82151075026e5a28007009a07f455f8d910a8e0eec0b9801d035611e424a832f0a5a2d0c364805907ba199c15e85bb0b5617a416b822f0242048c3f48711059e01144bd84a50c9e240a04bcb45009a36d45a186c90de60ab42ed804d16862d1436486f301260eec00381fd092a368455f852d012e08540b585bf14ca355c12c8b1b0ce5025e23c83bb009a1254003832f157e14b45a1805907ba388c333406994ca09240aa806880d720e441b822913e901a604986fd000d019e55f8b45009a2d0c3648233141e22c432f817103aa064400e80591ab616d416c88c5094e33e2029c0070a5a133423c8e2911d6174c333404d800e014c035851b00ce127c1978abf014a1324160804d00ce014c5a280070a360402026c04d0a5a389c04b81e50d0a00a42df83c300d1025e00385671ad101a636483510e2227c4245806880d7019c0298b4501e6383a033c29b000e063c033871b168a2c4c029851b093e0cbc264867504221b641898943129227644ea8aeb0916026c4354067957e18fc02982c1000e146c296818f053619d42cd806680d317a435f4067800e14b4264849f065e159c07f8d69045e00a415e83c3051235da029c05317aa01a40298067168a001c2668c03084e01ac5898831187238a402b82fb083219b4651406b80d2014c6018007099a109c29682bf0d6e22c40a44067802e001c055818280a7019c035806700d2251c00384cd18060a6c02985ed09fa109c003852d141e1af42a28b45065e248c0928ce5178238544f989e7078634c4229805705fa17a41868af51b66196453c8c4080a701a46018007099a109c14d852d00ce1af45078653128e2d145898545065e18cc49181250c42025c6018b451626001c19780530516081204bc56719ca2f0470a89f313ce0f0c6988205057a114c02b82fd0622057c27080970bd232f418640678c7e019a0a4c5670cbe283c35e8007065e06444688b490d0a34ac1e1834f1aed019e2b98de119aa0f245398ce900620f840288c7b00d20afc0b3800703363cbc1978b451d9a35640ff83490cca052417484ff1de2159c2f18eb9085239a416d88e1083a2f8460681cf17a63b4c2b7850900ce368a0a4c0070cca13941484069968a2afc0a4831b00d22c4c6e38831094a1c52034c14911620c6c32f8abf168a06cc55e819100d21e5433784b1094a247c4664069800e35a403441918b7e16f40c84149957e2d140a48b130f06152445c86bd141e07b42ba8a5911ea0b9a0a4c63f04163ae42b98de119aa0f245398ce900620f840288c7b0b16059c6db8f2f000e0cbc7668d59031e1c8c26b842911c205242df85bd0b763cfc0c882c50cca34cc27e8ef105b639a45f0841d181a01cc5e98ed30ade019c26741498536001c0c7852d065e05242f684fd1ad201a41628a2b194635da0c8cabf1b22283c35e865f03aa05c40fb40698536001c0c7852d141e1af432f8abf093a23443a08069045e178400282bd0b6a327c122414985361af432f8007065e2d1433282c5093a1d041178149077204940c8886a80d30a6c003818f0a5a0b643bc86710fea07a45dc80690072053421382831691082e6378b4483ef2e0c3bc85e680d72d145898ab112460ce4035823b094a07dc38a88cd0ef621343024205800e13346018ab1057a0b5c6754201968a259457888710afe16520fbcb451626008c3238af483cb2d1415883131626109c55f86c9014a20c461c8e29086605ac20789251c49078e42885bd187226b20e7c00709fa175c2f685e3057e14b426680731e7e330c3008ca30a3a3902026c71b014a001c2968b4515e6209c364851f1832108419984a512fa2354026892512b505fe3468f3e81e730bc003409b813603ca050c41d1da60bac050417797a6058679f8072824f36d45a24067924605845a2871d000e14b435e8bc100ce049c4bd89ab06ee15da0b0cdb51689049e0038d69168a1c7431f8923065e2afc0c7852d0d7a283c32f8ca31782049c1e186b90f5e05844a888f1088a12bc21f843d17d609d20a4c007168a12346b4871d0c7e248c1978abf031e2bcc29686bd141e197c3ba8125024e1ae43d781610c6a254422284af062623bc17e837b06ee1da42f082cf0bce0a5c2ad82d7058a029c13a8dfd197e0a8c7024127800e0cbc5a28af3094a049c47a88e31b4e31fa093cb4510522cea072c59f101e356c2df8076812b1af45a28889104e025460c40d59e5e25d2050cbd300e715b479785af0c5101a601f820b0399012e0258dee80cb066c163404d8582063c14d8db9048d00ae0038ab30056)) (q (ReplayFast.packedGroup 6 0xf2401883e11ab20f641c382e9003607fc23283bf0016047473e80070c5a13fc6e481d10d360d2408186cd1aaa10c420e8db71b460f7c02d807e80bb001c0058545065e2d1415f89651a12372a02dc6b70691006e02e8eb900161a6c5a28095156601e47348e7d0b1629cc6748cd5079200c41f08d5907b2016c589861d1b460b8c6ea86ab1a3e10747668573070e1f2c3eb88e11de230341eb87831ad6025c02d8b45061e2c4c04a861d1c4e2acc03c829b000e14b41978b6318c2026400b801b01461afc72882b9174a098204cc00700160cbc02d8b451a6a14fc24885bd00ba3ae434d8095156601e47348e7d0b1629cc6748cd5079200c41f08d5907b22c4c30e8da305c637543558d1f083a3b342b983870f961f5c4708ef1181a0f5c1878e271ad2109c2d78d6b1bc2135c035862f1afa35fc10680990bc6175c10384850c050266003852d065e0aac33289bb04620a3c2698366812f3cfc06b8a5500e6298c5e9821d1da6203c09f8d52812b11e41dd805b092a001c1978b45061e34d42f681a70856199202ec94700b729cc6748cd5079200c41f08d5907b20e1c005869b1cfa36dc2c587231baa0efc08e805b1b460f7c37b8dc903a201746ef84cf1aaa10c420e807f801639f46aa8b4516861af42d7869b08de11ec69682ad03be176c17583d700fe176c0038d690f562d14197849508f200746ad823510d631542df82d704f22cfc176889280ff3bc405c806a80bb016c7138a7319d233541e4803107c235641ec83870b1636dc3918dd5077e002c08e8e7d1b460f7c37b8dc903a216bc5a28ab300fe002c34d8e7d0b1629cc6748cd5079200c41f08d5907b236dc3918dd500b6368c1ef86f71b92001c2f683cb0a2a133c6aa8431083a0e1c1df811d03a2017475c8d5305d60f5c7668ed31c4e0eec1978495008e3cfc00e8b45053615cc6b58073078e1dbc6968321152e203c1918afc80ff3bc40338eb90d421074606807907ae01aa03ccab5152e17240bd406b9e5e3ae42b9858b000e14b4005832f0d3639f47668e691ad226042138d531da62f4c2e680730c4e3cfc2bd8b6318c20f4469681bf0a2a028c15c803903262d7c1ba83db013a14e2033cb451c4e001c296832f12ca25844f48d0907ba0f8c1f486be80bb0eec24a8b451c4e001c0c7829b0a5a0cbc4b28af11a12355c1ee809f00b9016e5398ce919aa0f2401883e11ab20f641c3858b1b6e1c8c6ea83bf0016047473e8b450eea378426d8dc903a215cc35e8d6b000e14b4197869b1d9a3cbc24685af15e61c747348d69009e260460f8431083a0eb402d8a7319d233541e4803107c235641ec83870b1636dc3918dd5077e002c08e8e7d168a1dd46f084db1b920744797869b091a39a44c08431083a0eb40038d6915e615cc6da818f05361af46b5852d1d9a079c00e8f3f01ca18c469681df1da60bac03983c70ede3ae44b2869108b234244228d5b0966346a02dcef10612303475c8d531da62f4c03985cd1e7e189c29f85bd062215ec70a83d11a5a18c42cf8afd084e32a404e842c809f2d140a2882b167501365598797168a116c5798a9917020c9c415871880932d1404a897b1831002e0268b43168a002c552897d12f620c4386400b809a2d0c5ea800a8053029424f8684801701345a18b4500ce20e441b85470016012416688d9009e06c40528db50052001c266852d0d9201ac02d83c30782324c597852504ee27cc2458a0d00f216fc21187110bd2131c15e82fb0fce024403f8007030a085c1098bb903c20e5a03fc24b0f0a057433d858107fa36a46114079814a0b340038d650b6e32fc1fe8e1680b72afc003800b099a00a402482cd00ce2364213804d16862d1441c88370a8e013c0d8852d0d92016c2df8d9100f2001c0c2852d009a2d0c3648b45090e122c24185910ad209b46f34079883230ac15e805705fa0b5c2f48e1103e20b3c3d4872a80cf002c003852d009a2d0c36480670ba60ab437940678092029400582cd000e0614296806705fe3594121828303ae3522033c007001613340148427009206c4296805b157e109c5a2804d16861b242df8e2302d6103c49286dd1c4a1fb4334405b814a0b3435487530b6e347412381d703de03dc20c84a3092601e2027c00b00920b340148007099a11e4027828b11b22d6421382bd02ba188403f4049968a01340058007099a2d0c3648a0f009200a40058007099a11e414585b500b6056446c82c5141e01345a1819119f1016e003800b099a00a423c828b0b6a0eec5078b45009a2d0c3648667084e0af42f48b7318560b5c04e869705fa1b942df85bd06661c4441b8839139e384432c872f058a21b443e819509b901266d088b1032201244828837107216d459783c308762d22024ca0f16861b2464e811f0eaa15f4378866a805301341008b42801733541e48b45009a36d46d180c700a2002c6ef8c7b077e162c6db8d59070a24ec26b842916863b346b583cd00ce3bc47078eb90ae6238402484c91e7e016c0358e69086a254c60683d70052167c284856f1da62f4c0394029968a01346da8b43157e016c0358059000e0cbc29686c9012e00a41e18c930e22122c2f4864c80532d140268b430092132455f805b00d60164213849f005209c418282bd020a08ba04bcb45009a2d0c033805b106e20e456a83b680b7) (ReplayFast.packedGroup 6 0x188c36b8d2b16e22fb400482b9057a108c14a8be3001e0234117806506b60d7c090812a804b3b342b9800b1cfa1a6c66a8d59070a0f24002801d093e001c1978551061615146f8878d0b6a00946ef81670fae0f844ee8c7b168209746db81271b4624ec26b8dc90e3e0154166854f00563bc4014800b1cfa33541e48d59070a0f844ee8005003a127c003832f0aa20c2c2a28df10f1a16d40128ddf18f62d0412e8db7024e368c49d84d71b922d0c02a82cd0a9e00ac5a286bd0d3614dc2188eb900922602014c41d181a0f5c5a18ef100160014003832f003a2d1c79f85730d3639f476685a7017239a475c89810a6e354c0504025814a1d64311815a803b2d1401f830f007e00a45a2801d0f260b7c0b68522803b35ac66a8d59079a002c73e803f1bbe009405b8005024e368c4b38c7b1b6e24ec2c584d71b9200a400384c90d36169c7348d69130210c420e804705d60174766800b0d3600a40028b45000e132401f8ddf024e368c6b58cd51ab20f342d38d69016e36dc49d858b09ae39f47348981008e3b4c052857317a60f1c7788479003a16d402985091a5a1dbc75c89651a12016a02ec00b0d3639f401f8ddf19aa35ac01280b7000a049c6d1896718f636dc49d858b09ae372401485a71cd22604218841d1d9a15cc05687d70e3e132479f83d700e5016e0348d5a80a700741dd8b450b3e039457e8427011a31aa023cb451aa6077c75c8d2d15e202e4284801d01c900fe0148007000a0b0400b8759008e389c311829b007e12d2024c9ed12ca0d045a98e68808f0124014c04700522d0c14d800500161d645a28623000e0cbc69a80530bc6175c287851716d20cac131804b0571014e003801b0009012e0a68c34808f1c6c014c0291686001431180070eb2389c349829b007f002c002849f000e0cbc287851700961e341958d0f0fa900a60268d6b19aa2d0c00385731d9a002c73e869b1bc202dc1e481670fae00fc75c88e1000a132479f802513ba31ec28d8ef1008e2d145798d6b19aa35641e68b43000e063c005800509920b0424f832f1bc202dc27f85f9005219d42df810d00ee350c40740478a6e107460683d7000a001c28d8ef1001615cc34d8e7d1d9a14dc20e8c0d00e62f4c246805e807f2d0c0238b43000e001424f8b4512ca0b04052852d031e1d646848cbf00520c2c01f865a808f2d14002849f12ca27b426482c1014a342465f8e0300520c4c0018ab314a60de452f88930d1e14aa015c0a5059a33340ae86e280372d0c14d818f15a50026003800b0a8a0cbc6f88b4512ca18644b0878d0a210016002858f003602540048005168a1e445898a990f2e2acc5c08327173e25f438a400980362d0c02e8eb91bc233546748a730062162c6db802b168a0024002402b9b4624ec26b83491de2002c73e8de119aa0f246748a7300620f840288c7b0a6e1074606800716860a6c53685e30bae0cbc0ee8f2f0ae63b3434d81670fae23845f082bf030a151400289910a2e39a419587771302354c7698bd300e63cfc0b185bd19362b0a00dc5af000a33541e48ce914e600c41c383e1001639f45a28d6b0dbe163c24784ab00361e4c16f88b1002e329460a80490cfa36dc2328da31072162c7138d3d0d060efc08e8f2f1b4a37240e8802b15e227b4450889314d22cdc3e8899b098100ae75c8537083a0eb40158ef10d463034035402b800e17b41e5401b803600ac002401b800a1b7c66a8ce914e600c41e483e11ad6123c25583871bc231ec1df800b023a3b342b9801b1d7223847978e7d09fe14dc20e83ad1b6e16bc02380050b1e001c2f681af156612f2023cef1181a2d14002858f001226446d18e270d0601aa015cb450f222c4c3cb8ab3190612f4494862a80372d14002858f0d7a27b44528af10d66001c01585ed168a00142c7800900cd0016003800b003615141978df10a5a011c35e8b4510ae174c2138b13128e016c41888af1c5230e42048057081e014c046800507320c1410e85270b86198447d872f13b20b842f3873b09b21dec53d8b8280b72d0c5a2801b001639f4003832f008e251c75c8cd51ab229cc674871b1b460b8c17483c900620f841ec86811bc2156429b841d00b63bc46068ecd0ae60e1c1df811d11c23cbc1d685451be214b461684270d7a2c4c34d8ab3117234d403c8e691302354c7698bd300e63cfc12681e307222554183405b800e002c2a2832f1be214b45a18c2d084e061424a826703560eec23c85ed057a18841e5866508ae358c15b82c9149a07642aa404780b6002c73e858b19aa33a400d8d5905d229cc6db8557008e040c6d183df1b4a0f2401883e107b207fc2328dc9070e0efc08e81d101723ae429b841d012a377c284807e812b001c00b86f90146145c0cc404780b63bc40058e7d19aa35641748ce914e600c400d81ff1bc213fc1e483e107b211945a1805d1d7214dc20e8c0d1e5e0e1c1df811d1b9207445f086d70b5e36dc2b98007065e1a6c766804700b63bc40058e7d19aa35641748ce914e600c400d81ff1bc213fc1e483e107b211945a1805d1d7214dc20e8c0d1e5e0e1c1df811d1b9207445f08007053629b42eb85e30ae60cbc34d8ecd091a39a44c08d531da607745e98d4700e6086c0bf40479b460f7c284806b1aaa27c427989191aa62a4c769804702ed016e5398ce919aa)))) (q (q (ReplayFast.packedGroup 6 0x140058937168a2c444b886ff0bd2131c23c883900b60cdc27a819d11aa020402e849b055a176c43583db025223ca02ecb45000a24dc27a8b450f520204617884080b7002c19b8005156614fc2a080a100c61b2402e85ed08be11ac23385d50a1a14145a2893700ca02e44b885ef0da22c4441c805b09ea23541d9805f05ae06742f48aed0126035c364806301c5035e27880d7114603ac168852d008a18f42e0831901c903ae48181db0fd603aa02ec0a10d920014031800b0a8214fc19b80f701421b2429f8005031e095c5a28937050e2c4461786e906de017207bcb45126e2c444b8883710721b4437f81ab08f217a457684c700be126c032805b017213d446a819d01c600145a2893709ea20e446a897116221bfc57686fb106e1b2403184f11146035c07b89e7038a2d4207bcb45000a25c458886ff15da1bec4f081c5082503ae4858a5481cb2a7c15c40e3855a2214112886b13e2167447989e10cc227f45d7855f06262cf206bc9c5032e076a05cc00b0a7e02840028937168a25c458886ff0bd2131c5768479035620e441b86c900c61504296833702ae083c47b8d7710d6099427b8b3d01230ab41108cd90aca02442a14065801614fc0508005126e2d144b88b110dfe17a4263847903561b242a0852d066e01945a28005126e20e441b86c9041e18e45c740659aee21ac13282ad044202440d481a3138a019447b84f704f9019641c883709ea18d4481405f8d92017c03240a18a7e00145a1829b031e17b43688ad301172d0c5a285ed017102060028a0b0d7a02042d3800b000a282c19b86bd011614b419b8b4512e20ecc5038d770bd21772045cb4512e20ecc50385e9098e21ac156847a81032d0c2f68ab3168a2c440f3866519e605d416280b680f3381c03ac54501c5010e00280430dad00ae0158075000a257a03ac02b12be01d45a281f5001a00ac4b28bff0b7e0a6c020859f0bf212240798c5515fa0fa42bc4075805601d45ff802b1bb501d636f852d031e02641978041001a00ac14d895912d2167c24483b115fa0b5c03a80a100f20fa472840798b7e15e203ac489011e00341b68b6f0802171407e808117cd00ae5a2802b00ea00145888007031e002c197852d053635fc6be8811102a167c2fc8079058230bc4b888750dfe1bec2f48aed18aa394420982fb140e1b841b5407980560014588800b000e01e42f684e912e2282c35e86ff140e17a404f407980560014588800b000e0a6c4ac859f0bf20024162897114161af437f80b70bd21b0203ac005162225c438a403598d604441d1402b968a1b7c015808f053625a42cf85f9084e01d4244840d18d60bf406b802105ae203c449826f19c214d42c38621006a062403e407580ea17a42fc859f084e0034015808f053625a403c86df0536063c03a8219167101e661a81510912103417e8a3311260b5c65840758bf2167c015808f1c0d00ae24486df001a0ef41e08ba9011e0a6c2fc802b001a2acc03a83bb00f22d12015c02b0082022c01580e48117171414180fd008200346be80f30662022a03ac18f01320104296808f05360f04141804700ea0ed2045cafd00ea02041b181b9186901d61f280eb165a01d404540f394ae0bec1cc860881cb0104234814d09aa30d452b85b481af12240fa8afd0b3e35f402082fb18562e841b040d58b46088c09e840a819f25c45a240c392e20eca03ec5c5050601f205eca0b0ca21a9c39b40b9800a2c4435e8a0b0b62016c1b782c5001102de3748d8e816700542c140ab83360a4c53640a187420ffa04fc32f0a5a1afa04ac58b1b6e368c06e80c700a2025204dc6d90daa0a3204cc52d08d1025e05980af1869010e04b8b43001a0a740478b1315c217a4714861f106a20cc5cf815701e2113c2fa80430a6a053c5e64097906222b43d58b131c52025c3648b0f11fa1e2204bc8311626001c71482a9011e014c570406780ce002a035c535152e2a64020806a812b0b940d2404f8ada1fe423a804f0701022e2e280fc810b175c0bc407f87122d0a03bc52d0082071a023c2a9008214b42348af9008e0732035c36507b6053c57c80fb044d01a604782af0b4a088a033c00d02062d0a032c05b000a22c4374405f800a1aec557405d8da2016e115800480ab1a6c38f4053868e0032027c38f01aa177a026c155049100360068b45104e2ada006cb4515e62acc38e804d009e307c150804100aa2d14006804d0a5a323c0a88041054217ac0c7871b15661234579832f00a62c9c71f82d7013a0bf46908a310ca2204c53c83f10b260b143c28e0312c6097c43e85bb0bae033c5264055984e2e9c5458a81094a14d43d8831f0392015417e848901b101566708a3f0e9d014e19780411ad22c9c2b08274807f347c01f4049867a122406183fd010a03f408d82831961011e1fe8b5a807f1cc46a983af038100ae55983f4804b022c228802480531e5c559833a804b04bc05e401d9d9a15cc6a0401b89221632007c005000e063c376801a801700140fc40098536063c2388664800b2d14003800b065e001400e8009093e34d42a840098016001c002849f065e00745a080250aa215143c68df100122d0c0be82cd1a5623642dd8423057a015c11781210b4a139a004c007001600742a2832f1be2001424f878d0b6a02941668b41073a1544185819b0596) (q (ReplayFast.packedGroup 6 0x5c4648517065501e614e8a6d0a2e0caa03bc07b009612ea021cccb019e309c0328043010500be05080cf000a0aa404780c508ee029c07b8011184e12241e18067011e035420c807500f20af421387d50b4a1b94117812b02a216ec0978b7502cd007e00f802f00ee03140468c27002102363d58c27010604ec33b4077803e001c01787ab15662ef46228c270c2224a4008887b00ed020e0038041091203cc3d58ab3177a01643088077057a04040814077891214d40ae8676805f007c3d58cca803f007c48c855c803f00bc010801f00320cbc03b80a1019e0f0c00280570b461694081822f0b7604b4306407780a600bc0468049000a182c2f4825304410126029832f164e012443d84c68093094c154808d003e006406d80f5084a12841f983e50b7e282c2fe402f805e012449f406380a614b4244804100fe1702024c02f019e024405280db183e28244fe8d130916182c07385e9152e1eac04f832f02be0ab427886fb0e9500be01789190ab900be017800500a614b4020804905521eac559808f00fe2a6407b83a501720c9a024c00509121702017c0050a5a0104017800500a60aa42968041065e053c1288af900ee2a1428980b1040603a4024830b01060962024c7ab005a0124330838b0942037c083865710c62752024c3f1058a21f2017c4890b8100b6061811f0002030c002802d1bda1bd4031402d8186001467b8bd501462ac4491875b00821224016892300020284678402d805a023c1e1841900920aa402083350a422be404c802e809319fc02440a3855205345aa4049811e0aa40178b5d15f2028c12c402d80a60aa4020802d017e0cd4290809916ba012205fc08f055201045a5890907de0be411780fd005e02fc0b140c39246030c000811882d7305c20a8bf30dfd059e1548185008214b40e541638316011a016c08f005a2d12059c7030691012e006804a8027004c05941298252110a0afc05310d5057602986be813f003404f40bd917202f20adc1230c3d00ee01d8b4282b3048c2884065968601945a241258246049205ac29d0169055e14e8bf082ab048c30f412b878604aa0a4c489000d051e0068be6828b00342e5413f865e001a09ec00d103504ee0068e2681172d7c045836882570bf44c48c2a80970a6c0254129871e0e02006c00d0015014e029800a824f002c6d18cd50792031a043c087168901fe03f8b44824b1b2c5a2404380862d12091cb13168904864b28b44823f34dc5a240df81be2d1208dc4e91689045e3078b448223130c5a2410782762d12082caf11689040e1d48b44820309e45a240ff833a2d1207dc355168903de71d8b4481eb2a8c5a240ef8b2e2d12075c965168903a63d68b4481cb1e445a240e398622d1206dc2091689035e5bf8b4481a7112c5a240cb898a2d12062c97b1689030e1a58b44817325f45a240a7959e2d12052c839168902864b28b4481272bb45a24091906e2d12045c2fd1bb9021e578892304f6342c5d3834b03762c7a03fc08f005901be54c8552805f2d7401740639162127202dc05300150136505869880770a344b1819f0b8900d6294810a802313d45a240018002237402d40018b4e016c240878f00a603a40088aa50b6a0aa4020852d0002029c2d485e900be1bfc2df80cb14ca091412c81d31ab500b6154814f1c7621ec62e401180b60f0c01a80c5005a2d144b28acf08fa023c24b82a901de0042016cb4500b600d400081b713a20f0c19b897b12e2235423e88cb04aa0b14456803b066600b201ac05b006a2d140a38064806b00040db805b168a22c44e789d1139225ec41b84f5062a195c377872e80032d140008035106e01344e485f10949013601a805b168a209c154847d066e018c01a805b168a209c154847d00020cdc50585f109ea182c10785e90099018e1dd80630b4e21aa031c57904a616fc212404d898e21aa01ac05b028e1b54458807e800300d424b805b018a2d141548c2f000211f41dd808f01de0044026897b12e225f446a8dd9058a22b4199802c809b00d4358402d818a0aa423e808f01de125c1dd80a51a39004604782a9014a2d1471d842712ba0af402f80f48003016c0658001055203145a289650d6220c40168b45092e25943588011107220dc052859d009a2cc437f81870b7e32fa026cb4512ca1ac403784f4805b12040208117008214b437f85bf0f321704128804c80230a0402d400180b62d1400089650d62023c0164001879e016c0658c2f0552029424b80c5168a11f404780ef010e0044000897112fa274418e88d50b6a018c413833f09da1c4a043c6b11c76109c4ae82f7081900b64b2805b055238ec15480a5092e031423e80ef084e257415e8301005a309201ac05b006a2d1201dc05b168a00d62f480c515e6023c57882a908fa0eec62e8abb006a00ea040c74101f9019645886dd1271018e11385cf029a109c11a82b901a630aa02fc0c31689017600c801f0042022202dc00500ba2d140028937106e20e402d8c61078a017c5c786950101017e005800500b60f146308b45162225c437f85e908f214b419b878f1aee16d4110808704b20ae406d808080bb2d0c5598c2f03ce33cc045405b800a002c49b8b45162225c437f85e9098e2bb423c8839106e1b24031852d066e016c0ab820f11ee1e3c6bb886b09ee2cf42da809080b7) (ReplayFast.packedGroup 6 0x1b43108b49065e1fa40a0837c8017000404784891c522e32004c0710001001e364801e800b000424483c301421062000c007000200145a186bb002d001600380090bda001450586bd019e017c2f48a0702360124280815c8013001400580ef0011002e0098007000a00a414d80aa8013004c024800f0016001c296813b055626ec0048d6909c6134c15a82c300ca38fc0de81c305ba0ca2007c005082a05d42f080130f2e2acc00380050536003c0558009058a07cc34f880280273cbc0118eb90056002c6d18127096e004c02880310b1637541df8db714e616bc003800519aa3564019829b001e0f7c0558ce91b4a35ac2fd84290d36101c68f802717c2012c734856f075e30342dc804d000a001c14d80ab0016002415a813b05560b0c0328049009638fc01c8045058a14b429f856b13760b4c27186bd1416000407882f107722eb2026ce4f0062002c2c58db71b460f7c6d28e690ade001420a85af1e7e05d42b881290cc625d41398d2d0e660d62025c0ef0009012619780068047257c002401380260cbc0034013800a282c067801311f206b4220800501fe23e40b580cf082a1c5437f8117019617a449e866c8027001471b8b4300260a6c0254013800a105400387830092316450586bd009a0c4c0118013018101360028415009212fa025c0051c6e10540038049051a12fc0028415000e1e0c0248c5914161af4189802301820434087838a8047001447b80cf0045012600286bd0092297c505889301da195c33088b914c202dc003804b11ee1e74621404b800a033c0114031806233a40058da3000e01340258d59009e33a40038db7185e09a2027c04f1275012e026803119d2002c6d18cd5070a012c49d404f985e0382026c0050016368c0038cd50236033c35e8a0b00be04fc50385e9009a002c6d1804f000a017c2f480cf0d7a282c503811b000e36dc04f8268809f24ec00280cf00be17a435e8a0b140e046c003809f01c101366ac8385127636dc263815f10ae2d12025c005082a001c6db8c2f168611dc25484cb0e1900c60058da3000e001466a8a7305c600c46ac858f0dbe0a6c23086551ad602cc15f80ab0136033c50580d714de017c24585e9013d010e73e804280931cec05e40439cd21462009c1150225004600882a9000d00460098e01000603ac61389290022210a009c0431566001c35a8c45151224b429a80410026052408440139566010c35a8c45125a001c02084af00922d0c55980430d6a013431d8c45125a2a2429a800700820e6c1cf804b05860ad4009404b8b6a21f402585fe809b000c2df8618809702bc05881c680872acc6cb8b43001a3cbc00180070f62257c2d78da31bc21e5c6ac8303018e01245658ce905ca02b404a801508521e9c3d780d31cd20fac0218b43000e000c4af87a70f5e034c2d985bf182e1204196813b005e356a021cef1010e1a6c73e8981086210bc20e8be1181a190479f83110f2e001c0208003182e00340a4813b01e601ec021802f01120af421383e919510126001804b00921ebc08280d30fdd012602481251889012e001815302de35ba024c1210005010e003845d09aa374a01fc08f091203f2019c0011de1009e75c85730b4100566db8502800707d40218002802712240208a5700a60aa40b280570fb62d7c2da80691499000e5a180070912010402c8a5700a60134154808f00060be41b18b67162a29fc29983db0736016c03181450b6a0a3c21285bf0bfd000e5a180070912010402c8a570026013400a80530552023c0a28033000e39a40138de100a6368c00a8acb19d2037406380130912010402c8a571686000c00382a9097605345998bf500ce1b6a001c45512ce31ec1fc858b1e5e1a6c154808f1d720b5415980fb029a012c2d28b33047a17d40018a7f0fb624ac491892907e636cc298886302aa39f476f86ff1b6e1aac648893b1a3e135c37389811aa60ebc1d6803f1582055c61e81431bf500fe75c8d1f1aa60ebc4d180071de200fc60689b5009e00740248d9a80670ae42c185c5006603f423187d50b6a315405d814302a201a42f48a4d0115019652685a31c61018e04781230fde10942f4840480b70f0c30940598026005400382a9125a11740a68b330be9004e0038489008203cc1e08007009a010424480431686014c04782a9019203f400a8013154e050c05d835d01aa01b415e8061026a015c0e6879700dd015e2988d44809b04ec0218b4280931bd40264015802a010e364801e802b2d0c00a800709122d0c02480430312063417c82830c2500565d48007168601240218189031a005403e40498f6224b4622404380a6001c24487b10552023c0358552805f014c047801914fe01ac17e84010dd500b604082f2803f005c00f87dd0bde307c0008e00803f005c02d800508fa0eec3d5832d1566169c000805911863804613801f01f22d1200fcd771252004403f8adf10f6015a00bc02d0122029460f8043005a02440528c1f0aba007c01680170122029460f802f1c01010e0888004805f0124031402d805e00b43d5801f002e1ac42f484890cee299c04f402f927e0012016c01f0f56005c003804110c21c54665848901e600b40c0815915fe286a016c7ab0ced005e01680b9018a0bbc017804301420f0c06780050912106403a85b500ca01dc0cd829d00f2))) (q (q (ReplayFast.packedGroup 5 0xad4162812302ca2d2421c83ed07e638a42c68bfd10a2297c53085e10e69002600080071686003414e808f002e0a3411882230bd21fba001c0010036048c0038b430012028403d8003017203141e1800d053a1224007891b0b3a032c16a8e290016392400c82b8801f00040038b4300120284007848900360a740068165011e000c06783c3125a007c010801b0bd224ac0ad402180ba2e345708147081200f401d824f0872178c3f4401f80020a740068165011e0ad41618231048208fc1118b4908720fcc2c6401b8002001c5a1800d1b4600240508003143e33a406e80c7096e01446f08c7b077e023c067807b0ae6273c7788eb91d9a271c4e680b9125a0a744918919183e047402182d511c2122420e8f2f075a303400d8455002a261c00e816116c6171455082b9051a1c8401b802c803700045a1807b053a29b425d85170655002600d8009125a24a448c80010912000c0038b43001a023c14e8c17003e00040018ce70912001c5a1829d001a05942d2840107f60fa41d58a7f0aa607ac010813700822d9c09d87b114ae0dcc1b8839b0faa09c41478151158226546cd402180021224001840100820d8a00fcae1043e39440a880410115006e000800716860a740068165001224b428789190a2613ec4b1854102160ad430640099246002200cc001019a0682004c001125a001c5a1800d053a2464047800904a22b8404b814b0bd200440008b43001a0a74047822702a201a403d81650912006415a82c3149a007c01b82b906160be400d401f800212245af83690a5e0bf451840198fde21f2004c001000e2d0c14e8919091224b4004815f00020f6c0038b43001a023c244829d000601ac60b8019003e00bc00083db09120034047829d084e0af41828cc705f60874248813914c631f41a185a508210066000829d09120034047806b0006088c113840102a229fc303858505790026000800716860a74006816500320084129800900ba08bc034812d0262008c000800d053a01742f487ee8047008c0018bff19ce34241f481fb0bfe15e41618a0b136229346fb872c804700040038b43001a0a7402e85e9087e12240118621004a16fc37f402580020034117812d04a602740128069027a008400c829d02ca122445d85ff01520b0c03e80370fd1008e000800d045e04b4129809d004a01a414e805d004200640b284891a12100434e85fe8027048c009401f800212246bb8168802f251c001400f8006175c007401381961c52007c00100060a7401a4005800202840018085031e023c067800707860a7424480050146010405a8e390d5a00fc486813300c2381c2cc84270b46) (ReplayFast.packedGroup 3 0x372402a8eb917c214dc20e8c0d00e6007442c89868027000c50789de801f00040038b4301a20c5a005c00116860034008829d084a023c11185e9186a054403d8a4714862ff451b8a330a5e0bf45b183b5057212f405140098002000c0038b43001a0a740918017143e002436c80d101c6002c4ea82770942284c212800f02461c544278851046e32fc3f78313167e024c51482850e9e1cd432b8012801f0004091829d001a08e4212400b8006002c072897310c5002e00380b9018a2d0c3838004801300040038b43053a003400b8a1f011e0a3411882230bd200240ad86570da6033c11f83c30d9e054403482410586)) (q (ReplayFast.packedGroup 2 0x2d0c004825300f6000c0088ab3001e12f423f89af031e27c402340098002001c5a18573001a162c6d180091b6e13bc0478003053a378461a822302a23cbc2f480110c16287c7668ce9135e0374063805118f60efc0058f3f001e3bc423f8ab3097a356417280150852004c73e80170002100406c8994802f) (ReplayFast.packedGroup 1 0x1000e2d0c05c80c50006001400080b9018a1c1a002c00515660e0a000c001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a40800000000008000a00000000004001000a0a00000a4200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a40800000000008000a00000000004001000a0a00000a4200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17 j18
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800000000008000a00000000004001000a0a00000a4200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 50, 53, 55, 77, 79, 85, 87, 100, 114, 157, 159, 175, 219, 226, 229, 231, 235, 250] 0x40008a40800000000008000a00000000004001000a0a00000a4200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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

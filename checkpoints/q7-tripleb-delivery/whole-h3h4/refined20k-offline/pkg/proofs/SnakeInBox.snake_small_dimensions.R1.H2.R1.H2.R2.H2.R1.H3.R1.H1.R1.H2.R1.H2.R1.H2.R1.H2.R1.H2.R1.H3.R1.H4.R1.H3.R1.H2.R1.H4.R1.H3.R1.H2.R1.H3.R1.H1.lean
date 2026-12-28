import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x13e2444788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba1540e815)) (.fork (leaf 0x16a2cc52895) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21dc39837) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2c45682d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x116a2b)) (.fork (leaf 0x1722844c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1de39c578a7)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1181cb)) (.fork (leaf 0xde1ac2782f) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023fc7e881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4561234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b43584d) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x16224446889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1722dc59897) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e234467891)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3a472865)) (.fork (leaf 0x17627c4d88b) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1be36c678cb)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16e27c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d454839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be2844f88f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xbd5732e4)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14e29451883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x7a0d416825)) (.fork (leaf 0x1722d452835) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee3cc5b8b3)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124898))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22a452889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xda1ac32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c4a855)) (.fork (leaf 0x13623445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb8569236)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e334658c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63746d85b)) (.fork (leaf 0x13625c49883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc598a7) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f841) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023f4768bd)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744d895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1ee3cc738e3)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2b45582d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x115197) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c69897)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc157b2f4)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1181ed)) (.fork (leaf 0x1422744c821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e27c4888f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc33857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2b45282d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17e2ec578ab)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a32c4684d)) (.fork (leaf 0x10a16f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e634c59873)) (.fork (leaf 0x1722a453889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c698c3)) (.fork (leaf 0x15226444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023e470881)) (.fork (leaf 0x1e22c457891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a844))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb6565234)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b234464889)) (.fork (leaf 0xda1942682d) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc5588b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b817) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2744688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xbf57723a)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21b43584d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2d452835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1da394718c5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ea3946a8c5)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc54839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x19623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xba56d236)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b63346588b)) (.fork (leaf 0xde1ac3382f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x20230440841)) (.fork (leaf 0x1ee2dc59837) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635469853)) (.fork (leaf 0x14622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622bc56891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c638a7)) (.fork (leaf 0x17a2844e895) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xb255d2b8)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21d42a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x17e2ec4f89b)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c4b857)) (.fork (leaf 0x10e18d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10f1b3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc357f23c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c32829) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x10e1ed)) (.fork (leaf 0x1822844e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e2444788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1541a815)) (.fork (leaf 0x16a2cc52835) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1dc39857) (leaf 0x12781e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622b44682d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114621440))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1622bc568ab)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3346588d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x15229c52889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xb215c2a853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c698c3)) (.fork (leaf 0x15224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x2023fc70881)) (.fork (leaf 0x1822c457891) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5563234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac2682d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4688b1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1111d9)) (.fork (leaf 0x16228448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc59837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a233c48851)) (.fork (leaf 0x1021fc3785f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762b45582b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19a2444688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea19431845) (leaf 0x11d80a)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x120890))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de39c678af)) (.fork (leaf 0x1662ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4780f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2e45a835) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128820))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622bc5582f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ba354668c5)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61d439853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d22c454889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45b899) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b235462895)) (.fork (leaf 0x19623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x5b036)) (.fork (leaf 0x16e2d459893) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126645274))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb956b236)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc35867) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a625c49883) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2dc59897) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x20220430841) (leaf 0x12a824))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1622bc568a9) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb155b2b4)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x14227c4e89b)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11e88c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e27c4788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1da2f45682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce39471863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17a2ec5a8b3)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da374688cd)) (.fork (leaf 0x1021c437851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622a452889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xee1cc2b853)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba354698c5)) (.fork (leaf 0x1922a444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x5)) (.fork (leaf 0x1e22c457831) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11b806)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d236464889)) (.fork (leaf 0x1da1b42682d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f63d479873)) (.fork (leaf 0x1111a5) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63746d8cb)) (.fork (leaf 0x12e25449883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0x2022043f879) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x138840))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1d239c728e3)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10d197) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x14620c11803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc05792f0)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3284d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23646a859)) (.fork (leaf 0x1a224447889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2944a835) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1c234467891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c658c7)) (.fork (leaf 0x1e61cc31833) (leaf 0x12581a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762bc568ab) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746a855)) (.fork (leaf 0x19626c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2102202402803004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1be2844f897) (leaf 0x128649276))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xbc5712e0)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 3 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xda19426845)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635469893)) (.fork (leaf 0x14624c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc56831) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb355f2bc)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de33c4784f)) (.fork (leaf 0xea1942a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c45688d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1da394568a5)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x11218d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xda1341680d)) (.fork (leaf 0x1722d459835) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f899) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc3d802fe)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca35462845)) (.fork (leaf 0xd219c32849) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1c22844f891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21dc2b837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ee39c5b8a7)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2644a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b635c69893)) (.fork (leaf 0x13224444809) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc54831) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce38c638a7)) (.fork (leaf 0x17a2844e81d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232462889)) (.fork (leaf 0xfa1b43582d) (leaf 0x121892))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1101d9)) (.fork (leaf 0x1a224446889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e234467851)) (.fork (leaf 0x1021fc3b85f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x10ea1b)) (.fork (leaf 0x15e29c4782f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c6584f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762b45588b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134838))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x13a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xbdd742e6)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15629451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x130830))) (.fork (.fork (leaf 0xba15429815) (leaf 0xda19416825)) (.fork (leaf 0x1722d44a835) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c66891)) (.fork (leaf 0xee19c2b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639471863)) (.fork (leaf 0x1b62744d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1f63cc5d8b3)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1da3446684d)) (.fork (leaf 0x1e61d439863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722c454889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x15623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x87)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb8d6a236)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc3582f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0x106605262))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2dc59837) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043c871) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb0d5a2b2)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc2a835) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1da2b45588d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13225c4a889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5583b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x15a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11e80c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844e891) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4888f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1722dc5a8b3)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a23346284d)) (.fork (leaf 0x1021c43786d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22a453889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2744c895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e636c69893)) (.fork (leaf 0x19226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e460881)) (.fork (leaf 0x1622bc48831) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb6d66234)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b42682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ba36c6985b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1722dc53897) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1f63cc6d8d3)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c658c7)) (.fork (leaf 0xf21d439835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6789f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5583b) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc59833) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xbfd782ee)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19231c62889)) (.fork (leaf 0xe21b43582d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2f45a895) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c678c7)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc31853) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba35462855)) (.fork (leaf 0x15626c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc214426811) (leaf 0x79072)) (.fork (leaf 0x1762d459893) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17e2844f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbbd702de)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a62cc49883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xba15426845)) (.fork (leaf 0x16e29c4b837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6354698c3)) (.fork (leaf 0x18622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1e22c4578ad) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1d239c53867)) (.fork (leaf 0x1422744a81d) (leaf 0x139842))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622b45282d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1f636c5d89b)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c698c7)) (.fork (leaf 0x10f18d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xba1340e80d)) (.fork (leaf 0x1161b3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc357f2fc)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1b435863) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1121ed)) (.fork (leaf 0x1c22844e899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15e27c4888f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1dc39837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2744d893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2ec568ab)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3346584d)) (.fork (leaf 0x10616f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1622a453889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xba16c2a853)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e635c69893)) (.fork (leaf 0x19224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c457831) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d232462889)) (.fork (leaf 0x1da1b43584d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1a228448889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021fc3783f) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f47d8f5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be3446784f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2ec5983b) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x109151) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x11d88a)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c62cc51883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23646a859)) (.fork (leaf 0x12223c46889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xea1941a825)) (.fork (leaf 0x17a2d452895) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c2344678c9)) (.fork (leaf 0x106a0b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1da394668c5)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61dc39863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22e454889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746a89d)) (.fork (leaf 0x16e2644b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235462855)) (.fork (leaf 0x15623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214426849) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb9d6c236)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x16626c49883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635469893)) (.fork (leaf 0x12622c41803) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1822c4578ad) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422744a88d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21d432835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1da2b45582d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1722644b889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x17a2ec4e89b)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b897)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x19222424809)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f89d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc2d7e23c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227448821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e27c4788b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a835) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x112a23)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17e2ec5b8b3)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3446684d)) (.fork (leaf 0x1021c437831) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722a452889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a899) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba35469855)) (.fork (leaf 0x11e23445883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x85)) (.fork (leaf 0x1822c4568a9) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb7d68236)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc35867) (leaf 0x122814))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1171a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16625449883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1722dc4b837) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023f4768dd)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x19e32c6384f)) (.fork (leaf 0xea1cc32855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2ac5282d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x110197) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x17e2dc4f897)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2744888d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xae15429813) (leaf 0x18620c21803)) (.fork (leaf 0x16e2cc51833) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239454869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc0d7a2f2)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b23544c859)) (.fork (leaf 0x14224446889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1c234467851)) (.fork (leaf 0x1021f43a85d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de344678cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e2b45588b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1962ac45883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214426811) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459833) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f88f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd219431825) (leaf 0xbcd722e2)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f636c6585b)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822c4578a9) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de39c718c7)) (.fork (leaf 0x1422744681d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11a804)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21dc39857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1ea3945a8a5)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c69897)) (.fork (leaf 0x11718d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2d459835) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f899) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xc4581300)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2454d8a1114fa2afa27dc8831736221a27ccadb14a62eac52744f7932a265c1eb44df912622341ed44dd94fe2b6a26cc90b09b1136e1a088e909b3243c1ed44d78c7a265c30c44d58d622e0435544d396661c7a268c7ff13be269a1a0cad911ca0d0447444cf85ee0bcc1e844cd85960b441ec44cb9ec63dca230c4611b8d13262308dc4898f11846e144c588c23702261c4611b7d114e2298cde8983114c66e44bf88a6336a25ec45319b112ee2298cd688af115c66844b988ae333a25bc457199912d622b8cca8967115c664445988b232ca258c459196112be22c8cae895b116465644ab88b232aa253c00b194512962358c58894711ac62b449f88d6315224dc46b18a512660ca8c3688cb1194613449788ca3092233c467183111b62338c1688b73024236845b17f5123e2368bf6891b2b3c315448b95a615aa13ccacd04f1122653385510e3d121e53f8817139912161ca838289030c041e84443888611fe31b86ae88eb18043018ae688e71ff44ef89a888e31ff44ef882e88d310bc2a488b70a79118e6ec88191bb511866dd80011b79010e1538043055d11766178c3100db154c0368ad880ef15a403b8ad488b3329c21a8ca888af33143218cc688ab32d458a8cb688a7334c2238cd4832f325c64a8b0f18e5002e0058c851925002e238819708d6316c22f8c4d08d230f42328c2d08ae115422c845d08c2114c0058f711ede2ef2005c00b1795114e2298bd888c311845f1445d88ba2fc222cc4591801115622a8c1088af118c60f419788d6117c0ca846508ce31bc6388c5f18b231246258c411872309c60c847308b6115c5fc8bfb17ea2fa40cb8be688e730242f18c0488e311ac22f81951902320c639846f18d631646258c37185e2c0c618446f98e631745868c5e88db11b45f283dd17cd11b622b8be888d7313c21d8c5088bf06542348c3a832b11ac236845f08b6115c6058c0d180a2fe45fd8bf517d206545f3446d88ce306a235c465185111a6234846708c63072234c4651855119e609800318291196610842f1845118e22a845f181d115622c845517fd116622e845917dd1176230845d17c1118623084631ede3db45dd446380162f22230c45317ad117e22a845b17f9115622c845517d9116622e845917bd117622e845f1eda3dac5dc445f80162f1a22ec45317a9116e22a845717d5115622c845517b9116622c845b1ed63da45db445b80162f1222cc45317a5115e22a8bdb08ae11647b38f65176511660058bc088af114c5e7445588aa115c7b48f671769115e0058bc288ab2f44229cad11799002e5668bbe801300245af800a88a300245ae800a889f00245ad800a889b00245ac800a889700245a7800a800f002459c800a800b001457b8006888f001457a8006887700145798006800700145788006800300045778002886b00045768002885f0004575800287bb0004574800287b72b4c5678ae287b32b445668ae087af2b3c5698ade87a32b345688adc879f002c56580088793002c5648008878b2aec00543bf9572002a1decab100150eee557800a87732ab400543b79556002a1d5ca9100150dde512800a86af260c0054349905a001a1a3c82b000d0d16413800686832094003433f9046001a194c821000d0c9640f800686472074003431f9036001a18ec7eb00050c5e3f38002861f1f94001430d8fbe000a185c7db00150c263ec800a860f1f5c00543058cae001a17fc655000d0bee329800685f3194400342f58c9a001a176c64b000d0b86324800685bb191c00342bf8c8a001a15cc61500050a6e2c180068533160400342978afe001a14ac57d000d0a4e2bc8006852315dc003428f8aea001a146c573000d0a2e29d8002851314e400142878a6e000a130c5350005097e299800284bb14bc001425b8a5a000a12cc529000d0956293800684a71494003423f8a46001a11ec521000d082e28f800683c7146c00341d18a32001a0ddc517000d06c626f8002835f137400141a989b6000a0cfc4d90005066e26b80028333134c001419789a2000a0cac4cf0005064e00384cd0009064600384cb0009063e00384c90009062600384c70009061600384c50009060600384c3000905e600184c10001059600184bf0001058600184bd0001057e00184bb0001051e00184b90001050600184b70001049e25280088243127c004410b8936002207dc44f001103de226800881eb112c00440f387760022078c293000903be148800481db0a3c00240eb851a0012074c28b0009039e144800481cb0a1c00240e384c20002070c25f0001030e12e80008183096c00040bf81ea001205ec0f3000902ee0788004816b03bc00240b381da0012057c0eb000902260748004810f039c002408581860002041c0c10001020605f800080ff02f4000407d8176000203dc089000901e6043800480df021400240658106001202fc0810009016e03f800480af01f4002405580f60012029c0790009014602b8000809b0154000404b80a60002024c0510001011e0268004808b012c002404380920012012c0470009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x301a233c4671919210e4218f36912f210c79a445d88ba30ca41fc83f18852256082810d0901221e01a8047055120ae04b817f105521f60e18b17038d21ee71482d31c5520ae21782f7105521de6b187511ac921ce73d89111cf903ae15380eb055121be365816f07b600141ec486d9b42092c6cf48699ae235cc6b18d651aae2cd46a747cf9c52225471547cb922e2b9a39fc73f15a917661c08b0b071516be3e287888ad716943c4451f855e2bec15544b195b21404253cad905d20e5419a438785d20e1a1c7c38f075e0e2a251cad7021208ac110449995aa159c28f424b8f962b5c12587cf15a911be56b8231043511ae2b385e488bf190435344598212086a22bc0d7046e04ba22ac3dd09c1114e2b58ad4832b0d741ac8ae480171154258845308ae1194661845909461264005819508be11ac6518ca508de129c62f8c970b5e30c2253cc371896129c62f8c970bb23102253cc59188e315c6368c7d190a323a24cc49918ce129c0cb8c788947129c0cb84a318fa32440058ca48963043c676445599fe33f4258845519dd12c62328cbf0972130424fc10f19d51196258849f08ce324423284a318fd127e6508467190a3232233c46518f631e4237845b18c5119622d849918d1116e24f886910da1194233885d08b521b622e8c3490d320fc622485d9806145460248519b5a001c6d7484d9bce00146f4484b9d5e25fc75848479e0e10b478448439e661de479848419ea611447aa44a59eb600247ae44a3893231b4252883f08be312224cc4a31082117424c4841907e311a087cce1021e338a0ebc1d715a908166b182051ac920fe61f80771881182664a8c970c1e18241ed482d9c4638dc71c8e291c5638745a18e149057018402c482995b20bac1348334904f139c2e6482587b610ec1ec482395b6298c36b8a5290430a04131481f95b622d43ae481d8c6e1ab240dc00110351fae44b87ea903709ac13146ef873e0e5437785d08fd722741ed47e9868e0cfc4d347e78b12139c27047e5917a151c29e47e38c8601dc39d81d68fc31dac3efc5870b120f5a14ccad50ab6179c14c87428fb7153421788bd0aaa15fa3ebc325063e1f5a3ecc6ab05ba09641ed47d795b21f4c5d388ea8fab26a45cc89aa8fa7238c56c42dd8d4e0b7435547c385c60b641ec47b78f9a18ec35340af95aa02bc3dac07307b1183656a80db0c191ece73d8e7d0c6a247456c47af95b6292c5d38a5289030bf424041e183c22b523d0c07b00de07023cbc7c50bc91e0e084842502611df615f82f50d511de65328ada8ed717a414787698bea0f6a3afc17502ee0f423aeca61130e2952073c0e707b11d5e20c842115c91d4e58281c48e970404067815502691d1e0f380cf038d1cf623c81eb03851ce606f81d68e6305dc02c4403880610141ec408d811a02441e8472d8836108c572472b95b220044a588b50e532984391472795b223a45cc88ea851f17a414785e48e4b1334154472391ca2b62306c1e703bd02be0eb81dd015e182e0f483d88c0f182c3068ae68c0b27844ee89db13be0f6c302860715cd1c7677689e31ddd1c6e48c891f07b51c660e08aff03891c5e4c9840c8e2b264c20541f59ac607d46b247138a8e1732388c08907b1149646585248e1f2b5c33086f30f151c3641b83d68e17178c4eb47099e72125479d470595ae1e94382470795ae1f04374878e8e0b2b5c32e858b0f8a155a381c47d06591c064f289e715cd1bbe2a68ad88c0325dc30046df9a3234ba36acd6303da3592367c65b0a2d1ac62fb85f90bc51a8e4ba89448ca318fc32846a196ce17ba34cc7f311d51a4656b865d0f251a3e4768ad88ce728643254665902e285429746578872102a32acad50f9a158437885588437086c56b465388ee0712328ca8109ee193e4e88b9b13a91936330861f0c3118063e886008c97102c5a8840e88871104221464994fe13dc4e846479e36113478e42238f4a1ecc1118ad70c8b2cbc10d46359cf60d8473e45338a662b52319ca4f17262952318c385168e0e02299c6410a6518be7268e628c573aec2258ebc8c2b3cf430a46178e8e2b522b9c5731e8d18562b98f448c2727744ed8ae68c2316342e7451d8cb618f428e460393d22b9a300ca9b157d178e53e8a7715cd16de2db85ea8b7b23242b4421d95ae087459582188b731e942c585ce8b6f2d942f645b1953a29f43e48abe8b07273c5d889d28b0325fc28985528ab3156456a457f8b0e14f22bec62507b514fe29f83d68af71b6430c45798cba1edc35b86ae8aef1adc35d8ae68aeb287420545739e82113c7a1456d8c8227322b5c7cd0ab1153e289854e8ad31bd437983d68acb13dc52545599502190439f4537918e14da2abc78d17261e4a2a9c5e516ea179a2a7c7c50b1617922a0c6f10dda0f5a29dc7a50b16173229ccb4b070514b64a9852c8a6f23141eb45358d4e2e14354453395aa2a0450a873f0de21bb427b83d710262732298c5cd16ea172a111cad70f66088a0f7cd6303de3592297c881173e21fa296c95b12ca2b6417483888a53087456b44db89b62b6210cc21915ad149e3e2878c8a4b23241eb45238dd22b6a24ec44f093914861e184108a3f2b54541873e8a3b10d4370861d0c31146e5338a4c8a3318fc1eb45178c7a1a9a111c173044514061af835b07b113fe32d84d689fb) (ReplayFast.packedGroup 6 0x19a42d684ae897f3b2c75384be92a33a0474949499cae39c24a0ce571cd524c67178e44925b118c70c49259c0a3862428ce051c3d2136428884c924735a46bf49219ad2361248ec4bb1aa5231e69e8d5290df34f46ac44b3896634ba087c10f1a1521b66798d0a90bb043c682484799e63412421c84112ba3a52420c4c312aa3a0a261c4c312a239b2261c4c312923962261c4ad1282391a256c48f126238c2247c46310da386a231c463091e12b42618dd088c7118c703448f904a123c4968d96904b1e244928d808f1319444918d6a8ca312ec4908d54897712ec48e8d3e897712cc42e8d30896712ac25d8d1a8957043c2598d06821f12ac0878cf485c70b8c44d88a505b22092326c6c302ce21ba2bfcad70cd21f142d087888af7199c4c584350c7a18842bd442f918e151421786e30ac615fa316c161028e19422b8c43513221bcc326456f930215c21daca8f0c590946552856e813f094404f42e7876a0b9a22dc45b1305117622d8c8908ba211c64e44ab88b612ac4208c8a8c8f191c421496f8c8e25ba4b2c96512dd28967758ef894473ba477c4a219dd63bda50fcee91ded286e7688ede94133b4476e4a059d3e131a4f7ce791d1d27b673b8e8e93d739e474649e79cee3a324f2ce4d1cc9270e7278e629383389471d49bf9c4e38ea4dece271c7926c625e8e1088c3362c23049af9b1a11824cecd611ae9266e6af8d74933335846bb49939a6e3522005c00b1a4d26160058d2493073224255445b9306116c632498398c231da252cf4b094913067a484a489733d2c7a7449f9e923d3a232c4651a1d11b62328d0c801711940058d1088cf11b467b44659306127c26084b908ce1194660498388da33ea4b9c46d19f112967a684a48ae73cfc2b948439e5e210a4b7cf2d1085225e795889692cf3ca444b46479e0a191a4b2cf030c8d20fe780883e90973bfc41f44c99dfa1322263cead098d131675584c48c573aa4315884b1d6918ae3158ec092bb39fc4aace6912a339544a4ce43128338b4498ce1710db118c70144bd9bae12f225bcdd5096d12d66e984b4909b373c2564463898621b44268dcd08c63772426c84d1bd521b66fa8df688c33674230449b9b36126a24bcd99092d21466ca848e898724b426188511b2621b46d1485190a236c2496cd7d124b359c491cd51124334ec48ecd2d10bb345c25dcd030967043c67844ab99361172087c847021e12ec2598cb9193212aa087c10f19c9211e643884198c231d2185cbf50615132e5f9830a894b132c25288411eb112962528f608997132c42388411ead211e2528f5e8c8f191c78c88471e1d191e3238f22907f20fc78b88471e1920fe3238f208993132478a88471e1513263238f1e898f131c4258eb8898f18ac76244c5898a212c75b44c58c563b0a25fc4bf10963aca25fc62b1d7d12f625e84bf08c6379225fc84d1be512f66fa8dfe896f12dc25e84631bc512f64268df0896f37d46fe44b5896a12dc2318de0896f21346f744b59bea37ea256c4ad096a118c6ef44b5909a37b2256cdf51bf1118623084ad10da36aa256c8511b71126e264849b10da36a224dc8511b6d125e263849710da369a24bc8511b69123e262848f10da3692247c8511b6511b623684bf08ce32f425b446d821e33a222ec45d097a12d42568cba88bb043c673430b893620fc22e849708da123c42e42639e22285c78940e780020abc02180e704c5044e3de85e906161aa2062c435022603740624821845603540e247cb9cf639f43d987ca8fdb000441d88130fd9150e56b810908dd14f621785430a79207635a881c8ad72b5c3e2856a8fcf000441047e595ae2a842b5475d885e1f923a9c42f0b0e1f92398c1e7019e1d4c3a3471387ba1f9a02cc42f00ea016236dc42f0e61181e3ae8ada8c0b276c4ee86070c0918062c887128013002430045b1885e15fa2d5c0090b6111c6002847089af10d426b44ff886a13fa250cc970bf63252234c5ab0db611a2228c5cf16d6175210fcad704362c8410f44218736114421084a0922b04c458881328fbb1f440048a1b12fa2afa28ec9970a39155e2ab8ad6811710ec04547458e8a2b523a1c74315a91d063a08ad4800f001c3ee432d865a2b62488c0010fd924362268a26889f113c549482f800a20ba484c45109411e3e3c78ad68f171e2c56b458588761612475c8eb15b1239e4738ad889fb25cc27e49058002098a245c077091523a64748ad88a57000c295444b886a0312195c32b15b10cbe1978ad886630cc456c4335866a2b621e0c44b07810cce1998ad88cb3111c32c402787ba009a07cc44701f1013e001804e8c3310d430c41db83b62b520eec1dd15a907660ec8ad484af001c12b41df83be2b52481c451156523fe5278ada91f3294c56d48f780122afa47aca4b15b51e463c88ad691e7295456d48ed94a22b6a472ca4d15b5238e10f8ad68443088456b48e1885e14f23c9c79315ad1e363c68ad6895f1e2456b44a9801212a2233c4af08ce327c64a85fb192d119e642846691bb2b5c3c58b890f1d236656b87a50e1d235e56d8a810dd21eba46ac79f0aa21742469c4f10b7122de55083809163344c35e8d14915b0ba4280833691570f341e848a7801212a2270c3dd106a1444270447f8d6a11fa450c4d505ba1ae41ed489d922a246c573485d90ba))) (q (q (ReplayFast.packedGroup 6 0x4541e84c1d95b209d41ca82e9065916be2d78ad698372b5c20e821b081a025c04c88aa8fe72b641eb8c0b0fe61c8a60cc11b023a0f4260bc429025e00dc01d8530982b1b546b84c138312141c3b547618ec61d841ed4c1187620e02607c3db14d220344e94c0d942e102a5acc81316b12e564738b9511d1302e45d88bd07ad30265408bab94c22eaa519c037046e28ca171ce2905c638aa5b5c94d16d5301e0168a9e980b144c50a887e9807092c3e681dc86d7358c1018d6486cb0d941b58ae498032b64034847d06552ffe56d86e9150623d21c3c399070d087e56b822d043d2ff656a8a810c821d125fdcc970bf632525fccc5d0b1e317a22ecad91ca618d422e4bf794d2261c3274bf5930e29a44d54bf395ae045c123822097e31ffc1ed4bef884a04245f6c40d16aa103a5f5c2cd059e2b925f4c83d17cf25b44a2406b80d201ac3914be5884a04042084be380c607a40e34be181aa2f825afc47d16bd2f8601b842902712f7e56b878d0f2216842b44bd38ae6259c30a8bd297171d045c5873e97bb193c40b8613142227325edc831106a0f5a5ecc39d0a7314e41c2498587620ba41a5400b899626140058b8d1a01002e236800a97af3b1c4c68ec8899732d406b8cb68617132c01d830a97ab3a941d48ea297a73d442524bd18b3e15844704bcf82122f3621b8416979722c467742898056107c06a812e807f0a2413085e4805300fc0148026947f055451f4519875a0e3214ccad50ab60a6439f850f0a31168e2d1850d08a917fe2ff89d497930e641c64bc78b3e168c1eb4b698056009a581c5f509de2c0c5b485ce978b17dc2fc8ae6978717cc2ad85ee90072b644018b6b8aa21c8a347cb6b0d1d2f061ed85090ed52efe2f9855b0bd500f6014803d004d2ef621c84168b6315842d84961902e27621d4c3a912c22b625ddc02f004d2ee62b385528d6b1ad431b86a885c30b8435445ff865227322fec5ff0bfa2b9a5dbcad7046204242944bb58212107c2064bb387621762598ce491cc239cc5984ad195a22b525d5c98711fd2b465408ad0966f2b5c1238b3697471ad41ed46b78d6e1aaa3f7c7ef12212d7e0348b5e9743358c3ac8d6488bb396c22dce6f1d09065e22d819708b92e7e05b82569733382470e46238c461eb42444b8d9a26057468a4b879cf60dbc73e4b858c6e275417f86ae96ff127c2604b4f88be19045a74b739a261b2c68a4b6d9a7235025afc0d5037d2d766b1875b1ac91c6e73d871b1cf92d6e149828d11d10a5e34782970e452d663f989108317062c0c683d082ff05f40bf83d096af18741eb4b539a261b0c68a4b4f83c61aba598c9ef1302281474d8a09098a2cc25a6c97f0a26220a568cad50e9a2b425a4c61907ad2d1e1ed84d91016241a59fce731d112cf67448e9a9673372413b8dca966f045c10c4b3387320e0a598ca1f1d9e2c84596ced916573b947794b2192ca212c2b98967093e18542604b1d8e9e0f6a58dc24d15c92c5632d865f07ad2c4e6a08d5695e310e457846658a261992587c9790ace144c2f24b0d8a8a238217cc9a505f226b2272c4e508a90bb618282ed0e892c262f78b710bd12c0e27785f50ba52c0620f840c95ff17cc2ae85ea95f72b644008a750e452bde2b188e095eb256c2788af38aa21eb42e64af1822e102a577c1170882102a576cad50c82159c544873e959b1e945664aeb9146227c5734a8794d22a1a30bc61715a91bbe1ce85f30ddd2ba63ce869095c7023c04983d095c3285c2074277900609dc56c47f98ff21fb256fc425006e0a9a56ec1db16320772569c3d7156e1152568c6390e892b3e3ce8acd8cba1e52565ca17081d2b260988b13026d195e0808656958f285c21b887e958b046c08e84809587263455a4ac18cd604242574abf884a035455f810d025d2afe21280d504d62acc0974abd89d2115255dc05d0ebe0f4403f81be8f1f08ec115878e95732b540f380d914a12ade334866707ad2ad6335840c956704141e84ab180ee1792557cae70c2627cc4d448058fe220144884a0f941e1aec35547c98f721f243094aad851e17a412a8a689557091c1124aa990fe220c19187d8954f198c33083d68eab156c3aa8740954b135435d86b70bc513ae27584549547092c03b85e480bb0c04047805c953f0aa459e82ac95332b540f4807303b52a4e53a8801134d2a462a685f30ba12a3e2d2894d0a9a17cc3d285d0951b0f6c26f880d11112a1e4d689ab0ffa29ee31383da94f326244c583d694e71fd44884a71883a292230bc55b0e9e185c5c18742949726245254a6d892a23d2535c22d012a05cc1124a6993be27841ed453d8aaa14f2532ca6311c9296e0ac8a55806a2452529cb050665294656a81df160e0782527c77911c9292e3fb87ec94931034591841491570f2c4554a4795022b52122c245049e2b92522c7b90f32155a521c269120903fe015809301fe009a520c283120928fe0688134947b1f0456a4a3b805e1b6a51cc26d120928d60aa81590a0128ce21480d5146304b458d812e945f05540ac83d8945b01a419646db84ea10a4153405d80ea017436d4a2b806a05640994a27846e03240974991931e26441eb4811931e20444884187830e03240df494f929e0ea456c4983863a0c3c4e649819d123a2c31a8e6f1ca2396a4aecad70cba1e743c8495595ae) (ReplayFast.packedGroup 6 0x71403280bd099933c601d845499db1ffc3474ceb87362b92674cad7045a025410d4ce7872a0e2a672c7cd08bd338e04a8bd899c315342f985d297e329845348bf518b218945f84cdf87a60f543e54cdd92f22ee266dc1c5160a071a66cc07f0f95335e6b181ff1ac92cd656c8333160a0cd24cec47b121126664ce89991ac635946ad8d4f166a353266ac94b116a2512669ca150d9d2e46008801709020a041d8834a94372b6c4728b9111e52826550821a8f931f24556475593662b543098a6913721d52502ca051435131e2638a1a896b131c5044497892e12d2236c46d1a41308e2328d229437308c50d484398463b6a25ec4bf16720c2c2658842896f12dc59c84bd1c2532ae25b8e0e984b12dc706462b8c563092262ce9d09891f2e04b8caa8d9318d456c871b0d921b143e54ca7830a329a668cadb030630f262dc22d012a045c5554a2d95b211f45164a478ef2316a040c081148d2cc656b87c51661304e0c28c1297c308dc5f04b5990622d62667c3b107112eae5d58ada9813302456d4b4d87622d32666c58b0f7217dc2f447f993121fe2627cae915ad2e5636e8ada902323144084a45948a2b5a526cadb14c2261c5264af7942e1052525c3d3185d1c4e28687129187230c57b48a791361f0c4528c288fcf232462743c787960bac13687e6831b2e5456c4059831a025c180805885070f1c17e82831035093621f824d114d1b6636c861d0cc21862459c8b3149509e613b827890db25cc4364ccb8c2618143d585d097172e2c56a4cc994fe23ca663ca6711d92a0e54188ec998b0f4c1ea83d099871b744724cc189e62bca65fc541181132f604c83829977298456d4cb9932223fa65bcadb115e29fc5d54cb594fe13e2659c41d081932c674d84c4995f144c35340418082009a215c42b121132b62888aa8995702641e844f389e213cc1534ca9915e2b6a653ca690c4e269a4e8c9df101e2742652c5ff07b5328e35c86ac994308b40e14c9f940a282264ece011c11326e25584b30dbe2e34680405780a6015c0e14c999d0a2b766128e970c551e363d2878c80f72b7456a407980de01ec0e1405f80be01e40e14c938ba22d842e94ba38d722e8a648c26b055d1b9e37386e507ad2e3e53789028f1b1e345c7878a967b39cc59e84c4968738a45a18e2a92a3254425f470d90721c323d0c0ef0f420f62647c9751107144c4414c8d92ea179262fc975129a25125bbc13715fa04d22cdcad7095e2ddc3c841078b36317c64281968207040c08383d080cb06fc03281c499172b546a688771913355c6b64b2d98462cb25b5c03102b204e20faca6716d507be0fa81ef15c9182e0f3860a990f18dc50a86a917121ab2641c8bf11860f5a63dc11d001a00b463d48699ae621a46a68d569903261c63fca6913a931f653f860698f70f4404680268cbf144432f84e708a931e65d08b5d07b531de4a984f10b9d1c4e32f87128e732b5424987388a4f149c56b4c75846204c259dc2ab16760aa20b6c41d0e4905a60b4816d15c931c6075888707b131be7448ef31d363b942628c6d98463b62635c10518a531a6034872a98cf2cec1984c658a9a0f6a631c0d71345318650b843714fe275a62ec7f707ad2d061a88b41069d316e56c83a700d20cc25c0c9d71702274262cca61130e2df262bc79f0aa21732629c42518a52df64d38b7d1359295e3748a8114ad3156001836907b1314e01b812e8d332b644a5869898a320544884c4f931e29ca626c0c9046e06fa625c3a715bd29ce41b8a72989305a40b68194988f28542434c458cba149a4aec95d15ad291e03e80c5148d310e4c38a7f14ad25763df895c9883035c09947a38f3a1e8c098440581a210141fa4c3f9c2a38cc71a87cf1c02249257bc59f15ed30f654088f498772b5c04a8bb68d6f1ef435b4c3992b60ea456c82e9071530de174809507622f22529cd131a2a059c0b783d890530bac1348a5310511da62f98768986b09d420e82a6816704bc059813096df17a45b785ec986709bc1574c318a2617a2617c2eb0506290a078c0f107b12b3e3e28ace985b163c2e84c2b81aa00bc083812e8acb2b6c5408564966732140cb4663899e2cca275c5a10cc6143c275432b95b230ac1954c0195b201a4600847d18572d1419645278b4a149a614c44707b52f5e56c8a6710051a3e56c868f11cd2f5656b859915422372598c58b0f25098e1318bd517ae38e47258e3316612c861318b20940b2f5450244bf97ae2f5425f44c984c61322315cbd50c5525ce2658972909b2ce4426446389962ce418584631c3d12d659c84b48f13132c18587891b0912de59c84b693632ce44d8446d899611b2233c4cb08cd043e18584cb021d11962658464891f132c59c830b091d24b618584cb167224b248ec4cb06162472328c4cb06161942261c30b1672132c26144ad8616132c59c84ad1c89217618584cb10b92096265830b1049309e18584cb0f1235fa259c4cb061612ca255c4cb061612aa0cbc4cb0616065a25dc4cb061612ec6ac49938016264a4b2c26312c9191e131864692df098c4b7483f84c620fa425c2631095286e5eb8a1a94132f5c50444c597aa1312263cbd51d42131a612cbd71d99308e5eb8ece984316442ca83d692c7258c48140df81be112a60fc3d109020a0c1a54115825e009409a41118222)) (q (ReplayFast.packedGroup 6 0x2472328cbf9182a1942261cd49182a2fe461184c290bb2fe442e482597f230544124c2797f2305461344b397f2305425944ab97f212aa0cbcbf9032d1b7e60a86de897730545fc84ba932730544c9400b982a002c69b8d4a8ae71c242b946158e121852713cd491c9134d660a8d349a67305469942359a92392a0abc23502ae04d26f0ce251bc20aba712c95b09ea173257dc95b15f5387e4068a8d16ce2212707c79f11aa383c2284e1b8d4217aa70cc81713ad385e2c587690bad37861d48de09c270acc1574b9d8c6e27845ce4b1d8e9a2c72708c5510f3e162c3b485d511aa383e01d844b87520a9a065c0cb089538362c5897915fe2f02256c39d15bd123e60a8d4917f2123c4988d2909592f4e384896f17a52a8e36a8d4c8c1b033c5bb80bd03890cae3bc8e050655036e56a80db15aa079c3068aa303b5381e6b78d39118d0d8e1b183d89c0b29840348ad89553144c1478aa883f707ec57249219242125a701c6430d4d330e56d8a6319850bc617888b5066537fe4768baf1aa137f64ba8c309b1f15846f44d75851e363a663cadb116a331a695c0d51ae934a65a18e148e131c2479c8a8b1e751c263848ad496c735744344751956e1f143ca42038ba22d8c2ea41f38ea207cc56a41ff840607fc1ec4b5789ce2d5a60acd2902f634aa375c4251491060e56a8d4f1ab630520bdc18315ae1bac0bd8ad49bf702541ce83829bf300d41544df78c8629426fac60b10f937ce24884a89be300d41688b3a9bdf00d43924ded915610326f5cc6d1dc937a641d883d07ad379e4ef89ac956704345594de5822a37763988ddc9bc7248c426416d87b200cc0b64de18076173232fc275055d165e2cb883d0cbd377e4558c190819377630583d900ce071a6edc9df16f937661a98b0706a90d261918347170107c66b181f11ac90c9619283491701375e11b8be298030e9c60040d181a204ca6eac427081d03361eb8c831221031606680c49ba72fe46428bfb0955374630581e096672fe45994dcf9a86355c5bd4345863e0d145c04dcd8a2625e44454dcb984a38826e4c191031220345348b809b8f0f4403a834a83f313340fc8bea974b2b643e98ba511cd37162b389069b871f2c1d88d8a9b8304246dfc425081d36f61258771043936ee2a085691b262b525cec9d3173a27526dcc0d701aa2692576cad50f9a2bb2600cad904ea30026dbc5d30ba2324c01d823b025d33ae1c88cea8ec30da448c87609b6b165c55e4db395ae1e7c46e4db195ae1b7446e47c39c521f0c7154daf8b52254c4ba89449b5b125c6b68d829b5738a4453c8a71c5536a617583d09b4f020c0eb4b4586962d141a64da582e608820fac1f515b101be196806f0669368e36186a89b432b642a88da08c57308c31584cb16720c2c4208e98892f308c24b44bd984612f2426cc231099126e611849a935f308c4d7446198461182247cc23091d24b6611892c895b308c2564da195b2299c3914d9f85d20d2c1a783b30329367652c8bc498bf163462f4d9b95b20f64280826f066536662c68953128930a63bc88f28ec330a41ec474f8e9e1d843a68a508e9f0f6c3b0874f14a109f613e89049b2f22ac20e84169b2b02240438134944b3b844218ee5144a2c8438e8ef29b272b5c12382189b23163c5744d8f92ea2aa245cc81905023012178c2f111722b626c6cad70cce15aa025c04b00a20d2a02dc35500b60d2a6c5c39505d20e326c2c22b155536064ad84f10b9935fe56d8a67115e23fa596c4410c95270e7048e23105a26f472589c31cbe279c7398c9f1d12287c6588b2d1641146e56d88b50a3535f606a822b02fe01840df4d7795b62a8446088f496db35c4434887716d935d623e81be9ae71de453181be9ad7143469f4ca38a16328a6b4c427083a1f526b3c42502121032656c83d1959358628987c505b92eb671488a51c552dee36a8d6c961f109455a49a3884e10744d14ae98f9a2c3a4e7c83d0a2221fa4e6c9cd175a273a4aec6d315ae1efc4ae8b7b15d1218638e8ef08f331e643d38ae68fb321843ec44db89b62b626afc00507b52b3e55086dd159d100621b84009ab3079c0e24d558c7a1aba676c5630bc9319611d824b0441136e63284da92172b644858cec8cb7051c0b0865b0c3e18ec69e4d539542295a370c1eb03ca2b9231fc6e10dc60f5a30cc63f0c31354618188f49a4329440f380ae96c333845b08a909847364411d8d8e88cb308c2328b271a1111962328d20964f344c68a8b271a01352672083031c7d34fe2ca8abc9a7b26445a44d3b934634c65d689a49a5f042455a8ad69a5b1de45308330850f0a1c15c83d69a4f1de447c40df82ea0f5406f4d2580d208dc0df8d23965206f268dc039046e04da51ec24b044a08740b98a3c9a332b6c4c38a1a81d3039407483329a2f107413582a689cb20e42724d11934e2e5c4d5459d8b3a16841eb415b82b6055c5724d0f92fe25b41c54079927e0e0a02fc3d90c16019c02bc05f00f2015c0454d0d822e0892685c39504ea010a683c2e90762339a682ccef10da347468f8b8d1a0734044234cff95ae0254118864499fb092c28986aa8c8b2b5c322852891d30e7c4744cfb95ae08ac0bf821a82cf033c0b3813499f3144c6724aab82e62aaa67bc58b0f2933d67428e8710e6399c4a04cf395ae08b4046821a80cb) (ReplayFast.packedGroup 6 0x20d4275408181060202246c0d70919225e44b8c8a8a07140c22e42879b9e322a0d4c1a9050d2136491884c9e530a3c26f4b8f92be2e3a793c0fd1b09309e613884c9e47019c0454f218f521e6c3094a858c4e134a3cac7bf0da61e523e3ca850f8d3c7e06b8b769bc337841554e2d9ada248244bc8971b9d0b5616a860a8f13062471644978f12125a6d2cad7045636922c2c55d0b092dc63b48b710ed50ee61dc84509e3b32c4595cee11da61c74595497b8fa225ea78dc6df10dd248e48e86d5124538d628686a68993212c2644b8b8ac616da57ccad51512159c3e686411715116e22d84c4826704d457c81329a0b34146994e279c6a389a78cc7bf0b353c5e7048362912f3c446b6464789be323a30ac5070bdd132632384c90ae6225c25c861509493c5617a83da9e27094c0e886a89e2321dc6a744a199de128277fceff10992696564813701ae269244cc8990ed139de4068e769e1f2b747278e848207040c10d4f0d98e633bc6428bfb09953c2e4ef880d13ad3c2660983da94f729ec3ea41438286075a783c02f05553c160c981890322303a5bdcb7b15a93c0e4218ee49e0300ec2e6489f9c52227c71542d991360b644268ea71dff3af44914c239c5238ac5d68c229dfb204c6024ef98a122dba105c20b0b9933c62a885f70f5633c261fc23b04412d0e7138b43187d3bde56b809508dd0d8e70e8e3280b7376402d83629dd705fc1124ecb8b4e0254257436d99161b546b643679cf639f41b3836d15c90d1e0a88d0086530d1c19444a18942132a6c3cd87093529567658a551c9d290604c848114813ba6017875e8ec30dbc3b046a19c921da43504d1d9a3a34ca76fca9909993b7624e833b03b5290652087ca9b8f12046e34edb859630ca76cc64d1a2938ce7198e269da32b6c53386e311c931d601b8c749d9f018c266447588ea29a216ac2d50dc13b3672d8e6e9d9739ec73e8e4f06da0d9c0b44ec9853623ba0eccb2903b12ce62648ef310962ce2453ce21137a18bc7008e671c121c2470e8e7b1cfa098c48f8e291c4226f43178e011cce38243848e1d170e229c1314ec799ae2e84590ce6705c6315471b89e7046a327c72f8a1f1ce62c82762c1c11622070a761c0c91d513b0636f8d429d7f01dc03d4ebd8dbe231a75dc2e91d7314043da4eb79cf639f45c3876085470a94151813096cf156c5b34eb586da33aa415c075105524c64928dab12613ace7058e1c8ec3247c3b04eb185d20e2a701ce0303b53abe4638de2839b38cc7138e5a8397072c0e6834a81f704541ec40f581ea03ec09a4ead88520a940974e4194c239025adc5f316b617ba755c5070d513aa611580fd16ed31e60028c789d4f344c68a8a53087638ba645cd4319152c866378b20985708ac6154e07805e04ba645cd4d1916355c70347b586aa0d4413f87b49b07360c24b4ea58dbe350c6ab40f186aa016c0784ea3806a0b441554ea198e632145fd891c904305cc23b81eb10413a7e140890495fb0abc57e82ac904b20944264e9d923a378a652cb8519492cae50f8c6d16562c8267aceed13c63bba281ce5d1cde33d45fc8e8489cb140c2724e9b800e2b9a74cc59d051d3a5e49289309cef226c44248f7873a0a9a0f9cd6303e635923e3c7c711ed39ae2a085b0969739dc5a58e6a86170c2c2618e6710e6254274acab9015d33460b98cd115a93a4e2898cd29d1f190c29a4aeb9c522bac715480989da17d422847ef90121fba746c97f1cff391473f4e8396c20f6a450c47f07b6141c4504e81901a226c4404e4b8486089c11044498ed21142173c8010fa50b9622482e705c92e0e5c18e4a9c9b34047264e7f9c963922105c20b0ba139e60bd86e9043608ac56b4e77875225341c14e7192fe3922736c23b04561e4a726c85d1c9939ae1d4894d07092f4e41f8bd295f7154457d4e698dc2071a732c7c50945398e4be896b0c25028e05280a29cb302640bf4e578c16076a72acad702e62fca59cc647112e2ce2727cb8707b20da673d83691cf9393636f8bcb099525ee4bd88f69c9706240c886389c932efc5e04e4783122f02051c0a3025d315673d8e7d170e315438d4e45830a063c31c4e438a8e16c2720c8010e45321e3ff8de692231fdc40989108d871b0c6434e3f9216136a71ec4950c0d38ee3fb87229c631b84528432986522212717c6c30d960f6a06fc0c901bd38363e28e0c8c1b08ec3d2860c96cf06440c787690bde2d9c5df4e2d8ed2304c2838b7196e217ba31cca6913ae193c406863907b5387e3b485d09a97074412986aa9a9318e432742fb85d21212170c2fb05c134de240838099e3114401d844b8406112c2e84c11860622d460847f392b61fca64dc4f5025d24b670f83da84532b5c1148241044122264968930910b22145b38888957b143c55e4c2391360f6a60ac02f004e0aec1554bf98c6a39425bfc89907b52ce62b9861516fd28962888cf090c33b84771886092cf259c30a49c38ed2178416e4841887a2faa384cd490e12270a315c7091449132e60a8bf9193512fe6a48c1517f218aa25ecd4917f2305425e430b9a922fe460a8c23097e2ce418584cb10823a4a131cd490e12098a590c709164124c66a4893088c730545fc8c2308c51e265fc8c150f1127966a489e48c5f3524317410f97f2043a496cbf9182a24b248ecbf9182a)))) (q (q (q (ReplayFast.packedGroup 6 0x286456a8cf9054605ec0cc824b094506661518755143a1cfc50c8e9103322b5415c864115b622ec54089870a8227342ff89d50336278443c87e083332b5c084817b1dee2b54320817b15ae042411585130d52397c7338d7b19de119c6808d091666211c68f8d4d08ca351c6ad8b6d1b0e3c341438d8319563854710821b0b1e2d9c77d8adb1e4a22ec54089870a8232045c18e7f13aa06c40cc8f13175a09643628e6308a238dc6c7895f077a3804400885a8e7f22d456d42a38546286467c8ad488a7261c22942a38eaa0a8c334866718162b6a38bc23718a50bb639f82ed0e89114e56a8a810c8215645fe8b4f05db0a4468c42a38eaa2b6c4578e67116a3a4456a8a1d15020c0c7928d7b15ae19047708cef08ce34046848d4d08ca002c0848efb142e08ac64287cd08a6156c0cb88471a3e351c6ad899918f2361c25b842519c61c5c6398f0d13aa17fc68c8bfb050e0bb43b485071b061aa465581671c5e08f412c8c5516ee38ac06a8ed30e3a0a8c45a8ce30606234424288cf1ebd0a8e7288ba10e120ec470082a307153d7e2c785d29b1f33bc23384650016351c4cc8573138208d46be8e2f0dbe0a1c6c18e091c3a38cc69a8e7313de260465884c71656107c6bac0d502692d765ae836b86d636225aac7bf0b4a144c3db8d8f1ae9287656a8755143a2d5456d88bd11762adc67c4f5d83021c6a7aac39d199d2d565aa8ad698f32db463c8b731a392d565aa8d669e6f10d43e54c799ae231e479b44db9eaa136a3c4c78907b51d563aa8e6115a93d6637488fe9eab1fec3474dff984236ca3aacadb15aa1d543748c089a3327542ff82ed07b51d567aa8f591df6285c7338ad71af61d547aa8f59142e399c7ae47559c02359c56a8adb150219044c685ff13aa33bc2338d011a1231cc59988471a3e35342328d471ab62db46c38c250016266425b81091dc23c945308c090e3a34644f086d71cf2182469c809701321f342c78c851e1a22ac3aa8dff050e3b4c7488d831c1220b47118851137a08d41318b6718453d7667784671a0234246398b33108e347c56a8d4d08ca351c6ad8b6d001626646bd8d87096e2b5c0848efb15b62a043208ee11e4a2984604871d1a32261c4e6817b0dae39e44ea85ff1a721f342c789e1190a3c3430482871bfe360c7058cab105a388c4de82350eaa3a443e78f5d15ae08ac0848c1a9ebb3b4c1318e1d1c2a21e473f475595aa2a04320898713aa273449b8a950eaa304c6404f55895a2b6c7ae8ad5142e195467c8b491ea937b65ec808f012637b27aecad702122b5456d80951cf230227adc3cb08193d667ac8ad716aa359a679c17f19e53a762898c8c974338542338d011a122ccc4238d1f15aa35342328d471ab62db4005899909660a1c24d84b7138218bc7338d83195638841318b211c3a2e845a98e9d1c150fd620f80d508fa0fd27accad515b61ba46044f379ae22db41b58f36891b264450d43b5876a123225cc95b1b41128664284a0894b12e425246a395421a8a28cc3930a313d5e36586a89e531f1441985a512ea323c2898f289eab2adc27b8b5891df23bc5344f538ac21792332c9790cc93d4640b897918093c464908f11092d3d3e289828e9e9b1f143338ab70b3a33b269fc5111a7d3d2e0cf81b119c93d260c287888d4716943514a8d89be2a3428484fa898b3a1426249f193e2276c4d64f4795ae091c6d245038a0613126bac7c512ea35d271ac7c51c693d1656b810919fd3d0e6558e209e8300c448a4f3f9d0e1312763c07716892d263df86690a1a117a53ccab7169129ce53c8a7307ad2efe25a8ec692d31b544908f0d118d1d560c08ad5177e25dc4b487549aa729846a948ef8a9a243c47740df820a037a78ecc9f1e393cf62138db89e3f2adc1eb85110f7e117a512c0b307b11c7e3698b1d0e3d1b9e3e085130c822adc3598ce502ba245401d8a2515a61b9c30c8e6d1e3d3cee32085fe9c332a045c187c11c8a3922260ca7f1c31127e24f84c09e0b190472f4b8397063c1279ccad70dba1e7c5ea4ec7898a2caa453ce21137a18bc4538d831d8e35b216cce011c66389c7148e2b05b2249279bca531a39363e6c78c8c9e6b151c3914f339ac23832798cb530ed1352e6a583da8d7f1afc3608ae69e5f352c30a4f2d92b613a462b4dff918e378c1b58dfe9e571e7c5984f17832e211a76cce371a6539ae78b8e5a9cc3144c3e68cdc9aa7261c6a94e5f9512205c4e6436d9a723504437836c837308dc0dc8c529c8339d4744416b9a2605ac68a42d59a7219446f18aa3184d07e637082db05a907de0fc81f717d508160ed80770a9d07ee6b18d65040a07ea6ffccef1bc6309c5ae8d899db2344a6becd131c5e345263dc165028239aa61cc015001a35f255ec9531871279641a85891579196e0bc86ed0cb526be008800f18f512de4d784b688c3118425b49b1935e26c22b9c461136112e62b984b8893f15cc24f4235846a279269ac2351cc134ce11a8e5e88db11b469a446588ca34d224dcd890935347e68f8d3295172a2c24a8ad49a43348456a4dbb82f636ea6d7c8331b5d373e7208ad8922326244884db59bfe2b6a6b5c6691ad52b3e2d28ace994f063c6534cfd848e33f2414c82915b1316e0b98c5a8def05ec37b4afb95f62b62645c8391b6925764ae8ad69247145412585e889d7) (ReplayFast.packedGroup 6 0x24343128b7e9bff263456d863f11c934ae56c82750e0533f62f9828d0bd9123641e883b012e026449f89390a8e15346f48b151a56359c4c688ab15b635d42468a610de62b546af8a15174633f42514d2b82f635d2471c23b0f4a238a691c7691f512f4e56b86dd1bfd26767788f2517a5079e211899c82ab1da47c440f983ce055407c440381aa11f46918d2a84e70f0c1ec840304e60fd27d5c64319013ea647d88fd0bd9202e405852f1102226c1574f81845637c402f47978a1a16843cb460d8f4a18347c04fa78dba298c47c4fa580760aa2619cad904de30cc0778b349f4709a41964fa1812e02643e588ab147117462128b3a81cf09b407344ef8f3e173c2e884ef0a9629a27cfc06706be0cc26e8c17b0dd21b743a38ad498eb109463a4bff9ba22b5250ecadb1542230450e8baf17fd3e7636e8f9b94c623fa7ccca611ee53d6656d8a811eb13e5e5508d068cbf107432f41f7899a07dc7cac0671d89187e31a8e8889ff187c27f42eb95b20bac13483329f271de447c4f9182e608ac3984f8f8b3a2dba7c6c42708193e2e1a2882e9f1311442ea85cf00da0ea41964db395ae162c6d94f879a3a22c46824f85821219ac56b4d2f9a5e1032323c8330c8d31463fa8c5097a31bc45e84f83929e254c1574de195b61b5c54084f88e2328544e644d78de6135a16fce8715b90b5e28f8de0808f011c38841f983ce07a40fc82d705be0f626f7c4250032006c6f7444f83da113a7a0cf4107b11fb627b83d70a4a1fb27c0ca5b07b1269621389a497cb11045f241f595b222d40fa4f7f8cd61042780c32d054e01b47804c4394c6310a53cc6dd07ae26443108a78988723046214ef595ae2adc2b54cd5846e182c02b80cf0e3113267708ed71dc6218477a84c8822320cc66a404187a204440204c6795b2319c1974f7d9a82060c6ae8b6c9ef7190c32081d69e0b285478248978b1e0e0225dcb3312e6342468e8d430976225c24b4f7987aa0f4c5714f19956e3c627bbcef31ec7212c7b14f758202107c7ad4f7395b62a8445a88e4934b056401889a49ed706144f08f6b17ed11d653484750a1217a27b8c10108663dbe20d840e9edb10cc207465787a6195a7b5c2bf134d3b262a68ec90ba1385e0c484ef1c2d3da602e8b229e2319447884c279a9e309a7b3c9790aba241a300c95b0c012c8e4558b229ecb0f0c21c84129ec725bc4b3849e987b2b6c3748c3c9ec308ec06a812e986b0e5461a4f5f8dd223d2796c17b0dba3b12237c17b0dba11ba77bcae307320ba41c14eaf95b629fc6bb421f82f6087a144c237051103462808a3501a11d26540855b0e912a8e69c8ad51a9e1b547574497966625cc6848d1d108e1b7c1b68d390ca2125c55189209d9f10945e74ea18b4e02542ab45cb92b613c42e54d7595b629846ba4e9f822e103a72fc64313a5376e27583d68baf15342eb4dbf8eaa015a6c7c7c5159935d64c888e48c3313dc30c4d6d8a3e07dc38c887d01a63b3a6afc7ff1bb5354e23d84209a631f043748a829a331da46494cf78ad22392663c2fd1d3d322645a8d52963718bc4f342d19bd225120fbc2cb05a207da4acc7a712b1090e571838283fb090c58d41f783fa07da63ecba30d6531e632189cc97fb110442d4bad8dde25fc1c5457d94d226ac643857c97431e94224451b95b61b74550851a96f3182c0e04b5995b61b745338734969f17a4147847480af182c02b83d8818b05d40624b2387a21d7c062448d95b62984246478b8f4a1e2a541c7a519ed287656d86e91505268e6f48c5e882f045c20b478b98421e2a0b6c1e703d205b24acc95913450e26571838894332b6c4578c7c93472a5c52f890293071e942c58556840334c44d141fd840207f41ec48d7971a3472468cefb1095229e312876880af018c02b486581da182a23ac9db13ba11d242dc1011b7d1e466a08c891b051dde27b8c508eab079c0698718871b0ec41c646e78dba1e743734745916a0c0c5d9473f932a2d6239ac8ed17622392373c78b16f21e4234fcadb130e235a34ecd6d09351a5606783d883ff1d646af81fe8c4f0614313871e8b2b13bc2fa85ce877f165479643b98bf602c21a9c1490f450c763168c0a86131f04724421b94d2269a0ccc425142e086c56a819908722b6c18488bb117a2c8c2c589871502386432086e710d62732184cad515b62a0450b821b0dd22eaa145cadb1542331a10dc1990872066456b80fd15b6086c5d38ad515020a2c4c38b831c8a054432087cd0a2630ec251821d13aa1acc0bd858f0ed22d9c73f88f917fa18e41df896b061208f41dc8612863738dc11a421b95aa06640a8821a861f31cc6428ea117f60b566f1887705a90ae63e78e008547107c148428b83320544145817b09450a2e56a81990872054410d869b08821a7c34e869505150a461158d7485172b5c56a8e5f0e3a38547708efb01fa35ec5c68d4d19de119c232800b15b63c9445a8303150215645fe89871d2227342ff8e4500ee0a4461d88191a322ccc4368d1d1a8e356c4cc8b6d1b0e12dc251821d02fa163c78687cb1cfe39c43b48d43050e2414432838b06a614ac6ab8d8307960c6c2778cab1da63944453421b981205ec251419995aa066450c8cf883332b5415181990eaa1efc1458a1d143219043bb8ab7063a0c3c4c189d30e6a277c4f086a08333)) (q (ReplayFast.packedGroup 6 0x21fc445845505a63e92447c17b11e91c561258cdd15a916b60a3815f178d044e2d68ad7107a25b44608a0315362a544a18a150a1e0424089460385d22f22089c817111622344498891111e29fc30181130e2a278431b89d88c070f6c7b3855d053617b2089c87f08822b1c31b81130c06160a501c8c112da254c41e815f028e2f1c4a245ad954223042d6895317d127de0398f22931302bc6ca8d208eab05cc3aa40a7814e31ca045c5fb0115260e3df86909207256c53789f70f52240a4bec4931b8d0f561ea840a92b3144c50a8516925f08ec107855691872844461411192ea0442486c17902c2035c69e49059b1a1492461c97d0b55229e01d85d489530ecc2544899846e2d7a43ac94d0a8e3462434c8e904ee0a9a42fc02f0165214e1eb850d15a520b64bf82c70a5d18367c88f8088db11b4689846508ce33bc5928d14885b10b4501409d8b1e027226dc79f0c19039e07080e6892f3c4424b44bb95b2256c26d44b3896612ea30cc1470c311f7678c8ad68fb3061470b478b8f162b5a313c1930c4d1dde0b287768f8f217c3ec47b19f3e2b623b0c7a51ec11d6e4c48c508dcf1b9c56b47578b16363a39fc98315ad1ce63348d3e8e6b3cac56b44b989722b62395ca130f8d111650b84448e532b6c47c8ba911c918ce3198ada89af199c26b472791962f4236fca0112b103161e680c483ff1d6c0ff45db91761cfa2d4c395147515f60338c668acb332456d4527803a006452943ff8046007c52943ab90a638021bdc037144d0d4656c826f06b62cd2156c8cb161909ae3bc8a631c0a313212bcaa11ad6095a12dc5011bb1095e2928d98842329a41ed880f1701041e2058b1f082902064c38a63150d011e293804719be2b6c0408017125e096c49c83ff1481011e56d80810002096c49f8939008e31ec41e826a808f149c04a8ad5020e2b6c040892f04b616a4649893f06fe24e41be837b008e084412082490816103c32580c107562b6459a835906ba1d5a023cadb127224bc64983ff0bea17cc5348adb130e011c53f88171701011e497893f15b6117456a85f5127215f42b2893f1272102456d898719a22b542fd835106b60d7c56a822703ca095c528804701121404012883305590d4656d898706a2113435888f30fba2efa2b2cad90e561c9c1d585650ec115f656d88291bb20eac070848c84d709ac56d4565883a010a246c41d082910261178d5286a337cc0ca426b8a821592083cadb0102149c04b8099012a096c49f893506fe24bc49c837b0b52041c08b844102a220cc4c38adb192617cc2fa845d14d20ffc6688351120a22ac203848d075613cc3bc8f010a7630fa083c527012a020412d85a9012e02641bf837b125e2b6c49f845d142e324c2f985f5126a24e44c38a6919a2041c24683ab0ef22b641358939127e24bc6498adb07562b641348cc7080e20cc15e82ae84d720cc289826906a2290c20384f31e0214ec11d8a170812101c11082af04963a0413544fd879629c21ffc27704d21ca456c43518a26285c40c83ff11022e044e986b10c6e2262135c6b50ed1041e1e589351066144c20e87b11a5e207413587691d020aba040c527012e020456d87cb086a16a41a88106891b17d42f98a69130e17e44798b7d14fa29dc3588577141a27cc4868bf5067e229a22ec9f914ba12321d5c9870be617d4530857d13f2261c2f985f514c2181c2be89f30d610d4660c8935107620f42898de90ad2097c2f2824b1b49041e12d85270f962b6c21a893915aa31ec6f44081927e24e456d87350a4e026404b88331c2624fc04a85a90102363c6bd810712e611946398c8517f6043c7c38d471162340442e86df1a8635744348d871c02309449c825b0f9610d46f485b11a9e0a1c6c18e09105a002c4cc84b71c4626f411a8ad51186399c470807715b6306477d837f06fa0d44293892f04b616a404a8c930bb601dc289893f15b617e41bf893906fa21d44318baf0a6a23d453683ab06960b0c20784fd136a109c52e8ef1177d0d4670a8e1d175e298c53088f514da2a8c56c8e5306a2249431a835906ba34cc71389e708ba026456a818b012e30643e58cdf0e72103412082490ead1176739845c9de315dc4864e13883a377a24ac73515b511767928adb14fe1172040cadb0a4e1f2c21a809904b624fc49c85a91c262ebc47a808102fe37a42d888e115aa01dc123849503ad384e39a8ada9bff3e8c56c4da7930e332222eced308b936764b98f871a123404220885a810b02146d3452795ae197456b87a5127e149a695c5f3192533de7af8ada977f29746ce425b927e096c56b865d0f4a149a5bfc0c115c5286e3218c0e915333dc56d445d9cce260422e8bbe8d5b0f5c31e86ac90371cd456d47b1883a10546ef826b1c26206a246c7b112050976454890c84b701b449f837f12720dec41d883d091a2b6412d85451bd210d43e58269065a1de46ff8d6684b716a449a851319fa123441e883b00da24fc1bf893906f634ac6b3898d15b6334450a825b127224d449f883b107a12346b3898d19a22b6c56c837d0b521de45278a1b11e615a412e8ad51bd210d43e584950a26038453f8b451562092c251425b86620cb4076827701821f2c21a807f07ae070412d825d0caa182c2db8c8d11ea239400185f90bee1f441d58a5d14d21ac4557857713e6) (ReplayFast.packedGroup 6 0x2f653f89871e163cca05ac0b5017a04d2243c79f1801113e39884251bde3b6c1ec4435930e3c2a215c6371c690afe0f08217057e2fbc4f0840b142e2b6c5d784c0857f0afc0f082170b4e144c3e28b09161e1f140c9818f0aea2bc447042bf842e2f440f08adb13c2063c0c28a7f130e2fdc26082bf13de2fd21e7c47b08550f2676d860c86db0f5c386894483c318144c682150426169c56d836d0efe1dd454b8a9d19be2b6c53f89790e562bfc1e783c913ba296463d8bdd11fe190c3528bb90bca2b5403b88f1089e07821b6cadb0c0a26342d3836d15b629fc56d88c112e2169c302898d1aee23cc3b88a5d15fe337c4618c7b142e216a1b6c09519be286453f881506da2b6c50c8ad9072a0c0c1c5897f118a1dc42b4850f1202154a1b6c7290c923e4c6418d39132632140cb897308ca35144cc809518e62fec0878f871efa0db424d84b715b6296452e8ad9072a0c0c1c5897f19be3a44302898d0b4e1cac3e08ad51a9e1b544638921195610d4220885a886b2b6c5e88a5d14b2337c46185a7131a181404a872b0f722bac3b28773102e0c0c56c83951ca63c9477d8e151c4226f43178e371a66121c72d8e331c3a382470089e50a6e10d43e58dff00da080c2ef8bbf141614ba40acadb14fe26342b288f514ba29643b8872b92f2230c57f8c7b14162f143528b088c93363c786461b8046007c0678a2f1d5116162a68584876f3c843098a91076e2e3a302cadb0c361dd43c28cdf131a169c53f8a97153a192439586370c0a18cc28988148e57337c4c68c468c0b29fc29b850d16122dc4663860506920c947c546498c361dd43c289588c37337c4c685a70e56051c0b0863d15b61f1453f84d70de6274430d872911ea1da44cf88fb0c911e5e56d86f31d5d1cae66f898d0b4e2b6c50c87c514fe2b647a483950e56283429b83030a1a0e2c584897f0be61e5c53488fc941b26343e28adb14fe159447a877b0a26205247ec8fd170120567a48a7f161213542f98a691702203c1ed8b9d0d82284c5df472b8f8a3d2456d8a7f1d5e25c4460872b15fe15945348b81102a203c2b483db0a1a2e745848a0d177d320e64186dd15b533263e28f48998f203c6914c91923a1b544904c83931a085c2d38cdf15b6298c53f872911fe1dd454b8a9d190617cc212840f142e31ea641cadb118a10bc66f8095042e169c641879f131a0304212840f0896285c2a58c7a99071f2c21a83d70a1e2c2247dc8fd11f617aa63dc97908ea1302630c095042e169c10788a7089604bc0608cd898a302143e54c4d81a63562044c089027130fe1d88eba985b2a2c6934a3f885228fa60fcad90a02319a5e8cbd107960f343e54ac98c6e1c4251fca3f146a140401a8ac89803152c1014bcd883a2f32032c2150b4e083c3b386dd030e01940368f830b991b6e1d380370db5147e15783a90a3d112e453844a8d1700ec345812e8a3f0aac01d851f0b9d2fa613a84a687470e8c3704bd1842e32ca2c2c5f3121e16125d4c3b1071509f67128d81025d099e133827c96bf139c01d812e965b154461648e19ac2352a447c7c50b4a3a7242fc3d717b61ce20f9cd151a26358c6b281f30ec619322bfc4251be115ae14785e904aa0f6a290ca69130e269a258cee514423dda210c41d0a41058e45a8a4c81c32b5c550817b0ad61094070839515b22b0c7cc40e182ea05dc07040f58926307a070cad7154205ec2b5865d084a169446e823b0afe3634292866b156a2b0c207888f11ca2a2c75787790842293456c889305d2217c1e880011bfe03840608ef500da068402184b111c203d409a807702c6367a42fc02f10be31c40984b25884a22ac06a8e06961b1cec3274af598022b62563c10d17752a8e2d28975051d2a1e08b8b2c840308041d4839d0f5a154429884e70a3a302a537c17314a129060bf8ce884030c0c45a820115ae22f445d8aa70dba1e741c185a70f8a1e4a4ffc277095923364558a7084030c0c45a8383130e18a45318ce301361eb440488cd13fe10741008a4117e923365378117116a338c1818383081a1eb404c8097013622ac26888cd09ce13cc60580c11e6d29be45a8ce30aa21eb418185cb0706026404b809b07160ec44bf88bb117a2c5428e8a150a260f5c40e84e7084a17543b48d5f1d02324470948cd8aa214c42ea88cd194e1da2520c8cd16c1172e57a87ad0aa22dd42e5482d942e20644164a1195b6261c661420193fe08022d5ca130b55157e2af890f120d08ce11989089407040438b452984961efc29449ef884e285c209494f85fa225a4a2cc830eb523be56d88bb1ae9222e1158eea8d2f10cc21f8ae48b5b190463e40cb87a222ac06545059e4e2b5222acadb116a35d2169c425006e03aa0cdc30305d2302456c411f8a0a1152089c4250226144441e896d102e2854445887f05a616b4460819b128a2a8456b8a7f11de261c288883d12da205c50a888b10fe16b4460819b128a2a8456b8a7f023e103c21b8c61139a1a5c55648ef88aa224401d823f072a0aac56c827714c22fbc457898711de2e0230fc3ff05c5121e7698e7513de187c78e419b942a143c2d68113107a066c4a7881712da1094448419b8cd22b5c08f85ad12da066c4c38a7f17de109456584c1090e3c2c4f086970ed51c5610c8d930e29224e56c82e90f6107660ec81d69123))) (q (q (ReplayFast.packedGroup 6 0xcbc56c81e5072e0652012c025024a071c6b981bf0c161254352827f0606016c1c581210dc105a604c898d025e04c406b807f1a221f2c2408a6105020e2c56c825b1bb20e3c1cb835d02d10d5e531879f134e173c06b8c9a8633285c4fd84f108822af43e2865d11a614ec23f876900da11ca18ac31512ea04fa18acdc108820c5432e8a17131a2f4409f85a71a0e338c56c8a611abe1fdc45d868f0c661f145be8357078a26d423f88a10d5e15e45d08683076d0c566e08407139a2b5409f897f017a085c10a820f042602d43f38dc1080e00044c68bd1042e083c2d38a610fee22ec18a89f106321db45508a9719c61f2c03f863312b62d140974319931a2f4453087f713e222ec000815f02ca085c10785a7012a1f2c03f88ef0c66256c481812f0ece2d1218aca6111762b9c4e68dc1080e085c05e8213041e085405a8ad5027e25fc1fe8df11f2e3ae418c831514220f221fece511c0227346e08407042e02f4109820f042a02d467784411a0211b40058efb0002353c56a8bd108161c747708ed31cce169c64281971a0a351c0c189991362110c3b68aa11d22338c3e583fd18e63c3403f80731e4a2fec1438115025e03ec24d8e4f00760014612870908a23cc4648444382be0594221877b11dd110e49088bb17a21fdc5308dc10882057c0b289cd142e2634205813f0b4e24a449a83fd052e1fbc03b84550f8a3cbc22147e795b23e5c68388c916f6000409f897f042e083c05e87e710321f2c03f811504b52dee6f88a1105d2140475c8dd915ce09fc3bc805e968b1ac401d85ce95cf2634545863292432f443fb8dc10882101c218843d0002057c0b289cd15aa285c4c6840b042e085410782130b4e338c3e583fd010601fc03b88ef0f8a29440978f2f0ece181401d892108a1273609f840b1502370450b864110f227321adc79b0f522b9a190c8cb0ea1071603f83d0810f2b541ad85011a42182c04381c50642071a385c6130e150be64ad88011522165417c83da8817337c10b843708152cae0c9818f1c5d273e40b8a15139d26fe1cc8242937b26f44df8d291c412bbe2898a150cce2adc547c975102637a443f4a5d942a33e2423cb33108d17c64bc85f08c4f1e7c2a88a750c4d1ede33387b6882310942084a0d95c63c32505c15d0d6527be5bd8d8286ab065c68140e581ca03b41aa49e59a1234724e9c59d1ea60f5a4e8c39d0485271629a845f1bed267e6228ad6928b01a40e18c28900f261c75747f187b6137c452865e8fab298c4c386a48ecb2a2c1818db48da301ec70146c780da31a2308c7690c211a8e120824915c916ae0bd86e90441153e50b8dc088d70e7468b43fb90661a8a1ddcad70f8a1a42066c8070fe203321bacd5b1ae10d8e70a87cf06c5079e3e6846a827f04fc56d41dd9a26345436386cd15cd075e32e8c7c827f04fc66f8d66827f04fc2d383fb0a261f145cd8c13051e320431b880d0ed504fe5e889870b4e1f1460983fb042e08541098a8b150227244d989c515aa153c289880d00ee17a4666828f07b6075c1dd813f012a31cc599897308ca002c6428bfb021e3e1c6a389991502060c6a78213042a2f4456a87d50a9e01dc1fd880d0b4e1f14289828f199a304c2f489c907b60eec7868287093612dc54581d703ba38544e289b30b563bec40c80bd1cce085c10782e9168a0d3c1be837507660eb474881e714c21b420f3c1e7084e103c0a686c30ec9079e4c389ab0efa3dc40f386e0827f2b64530813f084e103c0a686a70ef61e143348667128904fe4d580d70efa04fc7544945981629323eac51315020fec4e289b313922a2c5e889870b4e1f146098819017a085c1478ab1130a0ff456c8f8d15de29843ea8c871e2a1aa2490c4411241110e50b8a6908860f6a490ca170be61da4534844388862e1417a8a29134d0cae530832a9203263420648fd860636d247dcaa71a611b4656c86351ca63b4c5318a5914ba34e457586d5118e24844e08cab0c5e38844f38e37193e34cc7398e8919622cac79243bb8c4a29a42fc88c3130e2fdc54581dd03da196436885e3177e2a5c22e83bb1355096e174825a91f336ac71948259a721b544124773830223e23b2c4250f0602d401a85008e63202454783da8aab15541eb43fb8b4e084c10a83fb0e6103ee05a80fa8c0b00141d8860b0c0a2b64174838f07160e5c370460594c2134464380d7084e357c08a43fd817a084c3b943fb8f8a304c4c68a150a9e01dc3b283fb07fa3dec0eb860515b51d96289828f14d228543b289d291f3061472340b5816a365452844878ed2121a478c83d1151208e37488f8902b2a04411480f8ef2381419647fd8882216a3f1c98d142e0fe44eb47b99be23ae23b9cb9118a11d963208ad5051e179453487e315162e02398c217084a1032395c0d718c62ebc4d4458393c218dc2c14473930e1ff42398de701ae35ca394c2c3058e2d12352ca8b11f1192652881e915a9181654087c113b20afe4ef82be8bbf02042f984868aeb0eb46ec42bf93c239220f0c9871c3102f656d80bd14fe078415f8217181a10d470640bd83c22bc405e455392e21f147a88e9d0a2620f441d85631e9a25641eb40bd817a2b6a1a4c80f064a0d2423840bd842e07842058a17161e02f40f08d91042e2c3c2058a1715aa085410989790f8a153c65784930fc5) (ReplayFast.packedGroup 6 0x32140cb47598eb226c40c18cef08ce11946a38d05190a065a3cac231050d1e366bd87bf1af2162c6718975073a37f409f83b88eef1d94677846708ca1d0c5998d048ecb1d942328b3312e51d9600587b50eca1ddc3b28d390f1a15cc3ca8d7a8eef1d644d883750eee351a3dacd45133215cc4d88d7b0f721ed456d47b986ea2b6c37487568f6b35e46bd8aa119c51eae0cb89728eef1ddc56a47958f2a338c5508ada8f2b1e7432e858b0f291e6e6a38d4316c51e363b287430e061dde62d816912e632140cb47659af215cc3ac8ad71a721b4c4ae87bf189e169c5ec437595aa353c36a83748c3b2b6c55085a5130e330c46488cb0f3e1d4230cc6d302c2198430e86188eb3353c56a800b0daa266a3a9c4650e87002c6a389988e7b351c6ad8b6c8e132b6c4c688148e07353456a800b1336266443b8d391a890a961528e0082bb05745bb40f581be03d2357c9870d49194633386508b5f199c2d746518f8a256214ac6510529061e21281868d0718f462341e38a2e18f435781e319490b5631e8570852b0b54613428d851a0a543a145ad942a1efc2d64649942a3c7a065cab3019518ee2ed83d68c2f2b64174835080c7008400c822d0c16018c0b9887c8c0b2b5c55b87348be304247c28b3085cf29d417345e18fa62e941d4838a8bbf09dc40084ac8bbb10e442d45d38b4a2a8408845b98b4a04422d1c3b1070d16560bc85370eed15f613784251449104e20f8101082515e6531898701020f6c5cb8ca68a7f2b5436987c10c2d14ee5a18e328a5707a41af89f68a3f2a8472a44f580260034267848489df2b6c36b8201181113a6320871089c738cc7138d291249126656a87cd0c76126226bc59f0ac23a72258c22b0f05079e4b881e6892b1bc4721447b95123712239ca7f1f39117656c80610e050d3e17b8cbb15b101c6038834e872f11ec11c839712111156012838c888725fc4ba838a823f138c08f440b95ae16643c64407846e1d1a1fec8ab16010a2e56d851b17620a2a1f8c6f30f8a2a0a1f7c0690e790f262fb87ab16590f1645382a8876f1884549438f94fe2b6a0cfc1b1033e13520f6c75903da2b521abce7b122e39f2197c41f01aa06fc0368db6863331b4258431588623dba189c5070a550c4628985f084372b646e78a6104350a1e0808037084a216c0a48130850320e46b5421b93fe1c8a075c037084a0e74075421795ae15a477a41c5821219120c3cab3081d05a668088b113c904d67be8d8682432b540b981ed03bd040e115810281f70fbc1f888f681df243c7b340af8032008402f4025804a359a043cb030bbd0196280857d07b1016e72688c6804b2b6c3fe8d01004a380402d809518e62ccc4b9846517f632140878f871a8e27340c18d4f0b4e2f44205898d1b82285c18a80bd1a0e2b640328f0d050e126c612800b133226c47288e9115aa1c747708ed31cce085c10a820f027e084c21e8431080e3bec05a8f25010e3c9404a8c7316662fec6428973021e3e1c786828717a23b4c05e8e67031e06042f9854d0e363184384879f02d1021e0438cef1a9e2b54648852716e635f40028605131229445458faa810f1c2462a88790b0501965308bfd1abe19743e2847f11422e84273856909fe1f6c1eb405b939a370410b8215041e084c02d8087015d016e02d898d00ca2b647cc40af880e02d2043c05b15421d5a032c0250afe02f402d8025139a3704205813f042a083c109897f142e1094550850100ca2a2c3b2831880cb2b5428082810f7202bc02883031db60b2c137881b06263c1c0e28d7280b7009418a89cd15aa04fc4bf80bd042e085410782130dba15a41ee805b084a02d40328a8b01de37c404387b9015e0a040288edb07a20c4c188818681df169c05e8213041e08545e88217027e37044e680250ece1dec02d8425016a04840328a3714522a2c3b88ad5131a2b644a680ef00063a8c08a827701ae3b2410d40ef815e0dfc0028a8b142e25fc3da80ef01ca147c2f087690ffa0b72032c0bd027e085c20580251542370450b805b084a2734109820f042a02d409083150ad20f7456a898d12fe207c56c8df10a020a0418c805106060f44319808300fe1de4324813516be019413780fa86332b543da8dd9160e206413f8c7917fd0a0614080e31bb1048601b837b011a03041ce82a680b70c542b48dc1142e102c22080950ef61dc423f898d0ece2a8409f84e70a1a168c35589270d7611742dc86110d623722012c02512ea04fa012c20f042a2f4409f897f131a370404a8319042e169c2038abd004a04fc02d8315156e1dec2ee87531a0e2b6202dcdc108821f1409f8431087a083c10a8bd10816273450b82170426016c56a898d032606240c8860514a2190c607405b93860482012c05b0242277c01241699a7225a2090c13f12fe02546e08abd080e083c10a8bd1131a0c6410b85a700b6083c10a8bd1027e25fc6e080950632085c2038abd062a169c01289e1024204fc4bf8095157a169c27a85cf0f521e6c7314121825e035c26b81210f521e6c73141218b9e165410184e90a7e0f6a02dcb030bbe13bc5cb8356804b2734107821517a202f409f897f131a370404a8319042e084c20380b5157a0264218843d15aa169c0b484f50b9e174c3b6876700da009409a80d700fe34443e584810ef22984060838b0386)) (q (ReplayFast.packedGroup 6 0x2ae0b9822d1be9010656c894b07ba088c2c681731b022d843c585470082176c58a404188fe228402081e304ba297c54a8a0112c5010638687ef07ad00ce1e583cd0f9614e40168059115630642bb8ad9083a034c32e8645081e01044a683cb079a1f2c29c858d005a0164455802915b615dc56c8c11083a05cc117822701ce2b6416580ab00663302073c2af04e200ca069c51302e62b6c2bb8ad9131a0f2c1e687cb005a016460c88ab0a7225343398ce500520f74608841d0f161b3c06988ab0796306460389af0576192a069c2230b1a2d844508005006613cc157853115e60b3c16685471bea0f5c305822f0fde271449a86a31562120c36840ab859e182c21e8841090611dc0e080d307be0f641b2849c8083301c15d89ae80670fa41f28bd716f100b62bb8ad907960f343e580410a7225341e683cb0f9601041c684810e6201b420e802d047608b429884f100760aa401382bb0c9500b61e583cd0f960104398853902e62b6c3228a090eae0f2c1e687cb00821cc45558673147a191432e847f0a7216940b98225049215dc56c898d01560e3424083dd00da2b6c60883c3083a1d9c2b4834501ce249401983cb079a1f2c1c6802d090100ce013851509aa1adc14786bb12ee00cc56c86df113a1a62019c03307ca0a9a055c1b30a361912020c17300da0ea405583b107960f343e58219070216342bb8ad916c2010456d8c110786263450a861100da0ea405583b107960f343e582190702163464985f90bee17d42bb8ad916c20104123824b15b630441e1898d0476081c0d385310ce600ec1928ad9004e145435a83db14c20d02192c8ab00ea0c943b485130d69184612383a9021228243228757068a2492192cad906821f5c1928a5f15162a0453e87011cbe076a10cc041048e02ac124824104960ea40368adb0aee2b641e583cd0f96304420e8ac50902088c339853109e200ec1c880270736145429a86b50c86190410c806d15b2299c5eb81b306823844322421984560864218864a87e310c432542198ca62b943708b1707be120c76e404181560ec41e583cd0f962b6c2bb83f1075201b43e588e30a6200ec1808ac50902010410c8225004e1f1432e85150ce6069c4e243f187e2042410c43f187022b6460888b70eae0fc437a89a2868b0d045148325864a0d1447545778aee0f1c1e68dc28aef10741e3882b1832103212eca7714fa13c42c6861118ee17dc2fc86b10aee1c044fa825c924b1f1432e88a08f17092c3e2821880530474014448d878610dc246416182c2059437a878a8f2b2b5c1108e5904391d8620f87608eab00ec29842338dd22f52031c7951a3a347c59388468067018c11682330eaa35b42668271153e00cc6df49218a020cc248bcde314a63af2487cf1b1b5a201c45cc6d5117124361cc8a2c921332145fd885c84b72e3468e401d8762007413f825a920703f47a348f788fa3492348c7a50d21102e2058ad691df19a471a482798421e9441348d3930e2b6a463c025044922fe3e9818288172a9c20548b99a9a3af21fccf8d07f23752383cad70b4a1c1a329cae50dc2194a43acad51a9e1b546ab869c8fe71fcc56c486f92ea22e20cbc1971a3a347c5938f1690db1eac6848d1f02d233bc78b47598f363b044588cee826b264c09a43058f721f4c4cc81830eb10bfe31b89d513d20bfc1828bc51d35043e3d5810e90a738e469948399c7234d211ace39046920de71b8d34903f32ac4de48159956388a407cc251379126e6b7849a900f35bc6c1446d88da35123f3c46d1a8d002e236800a88cb11946a247d388ca351a3dcc4650015132e265886e8f6b132c463479b8996350a3cacb3310d91e365998972832f065c43645ad8cba16b2066c0cd07ad1cc6562838c80cb019456c40e78b4a1cc2061c0c301cd19860c78f6a87e319841f8410382062b5a3bbc179151d1d960a3890c8b3f167c43a44b38b3a214a24bc4b3092d16be2d78ad68d07265c34142e785ce2b62057cda715b5007e00f80ae8eb7201c56d47439f322b6a345c0d70d151cf67d38ada8e732984407470382ca23ba0b1c16315b518767ce8ada8b2b057c2ca4495917a12522f8c24b00ee17ba2dcc5a7125d15ce41a873889430a3c47040a7814e2b6a230c837117e1d6a0dcc83317cd06de4c38f5881c7261c6f040a7836e2b5c053865d0dce06dc56b8aa1014e19743ce87c51d422f62053c0a716663412053c42519de119c2328037036e2b5c36e8d790e8611846c385730f3616e425080a70f3e1cd42f880a10cce19a451381b915862ad45068a6301c60304237832c8b733ce41ce853888df302c7ac41b799c632140cb897308ca11bc3818d4d15aa06dc5678d7b08c2361c39e8169159e30ec0a8885a836f06dc7008c85032e25cc232846f0e06353456a8d05006e08c439e84b71b0e35ec55085b915b201a43c64135933204d2237cce3036e38042378513012a071436e8acf15421f142d28aa3158231d450a86470f2a1b0a237cce30eca32140cb897308ca36743a1846f004a35ec2308d870ae6298c6f0446f99c608c4084864508de18723b2c98d1acd071611881c48eb3361c2304135826a11822b9cd47030506de3b28cef08ce11943ac876519de119c232877713621ed43b287770ae635e40848717036e00dc118878c8f6b34e46a28f7d1a0a) (ReplayFast.packedGroup 6 0x22fc1828d87009a3b4c043871d1c02203c6e58dd307d238240978e1d1e4a0fc41318e511c5238ac44f82e9072a228c1c5897f199a1f242f1864f0d362cc2026cd7918e61e343aa8cef00c622fc6c383050fde14c456d82eb0202109457089870dd62e342c58e1514ce154477d8a97153a3a443cf8e67102203547928e011456374c4078dcb07d238240978e1d0f460bfc42d843f084a3dc43758ad505d20e5424284870b520e2c57388cd075a01d4026807b072e1b8217fce5100da39cc1f58e0f05ae33c422585f50bf23adc7448cb1098e18ac56e8e851cde396c7198e2b18462bac4518a770f8a0bfa3aacadb0fde162c36e87c10202261c2128ae10c4e066c5c18e710ed202941c5453195b61b743cf858b11b9121e61a88cf0ea9021e243853109be162c3cf855112b6315c1058087108a285449641d78c6e075a408c101083e162c3cf85511c4a24540a4864a8ff72eb414747f594ea321c5348a7a8fdf3ce456d44878b16063c24347b39cce260402c8e728f47399c4f689e71ce618d4728806c80b320dc02c88388d7f1ecc1ab86be8c1f325c3078c948633207c3b6862f06311e467318b4e87e338547048e1d1cce203c6e5876d0c5e39cc7698e6713da327c1318ed300361c0467a83f08d7f1afc36443f19d6e0fc23b6ce151e861b7a1afc07306be2d0239ec27715f9112e2f9854b08951cc63e089d28e4725fc2f4453b9c16387429d470d857222220f6cd6503da358a383c02300421f0a380c181030a308a0c9c1910326308a00dc01900361f0a239cadb130e11ca330c98710b6285c7858425006e1bac07584ad0dca09dc03f866107b610ec517823702711b9625686eb0182082236fced9057201b20dbc1b715b51a6656d89871eb1194e42d86990bd710945ec8f791779104e21c83c30825152656d8a810ac911a60808425006e0e7416982a704ee329c2f541438202109453a846900ee216c0a189150f4618a42a44143827a050a2a4c54908d2134c75f45fd8ca629222f5c3db087628bc48a44a78bfa17aa1f6cadb14fe35fa1dbca6913160eda068c41f15b209d453883e707da30742538a2b0092034401788aa8da33c6c1f246cf89c6396a298c1850a61096e684825a890f064424346bb8dba2b6a351c4d30c8629ba34cca170c710fa66a783e915a91a465c68ec08cc732140cb8dd30f5622fc5c686108ca71f8c2074225848e02f4112461f8dba2a8462146119d8221d22ebce33107106e62cc8aa1037111567a1845480db382403643e99d820fa20e8cec11e3506ee0e881ba85d7110442d40a587522352050cad9072a0ba401b80a10146029403f89d1026228d4175406d902a01b2121c243079a29222bbc41d1bd915b656d8c0b16b10fc650f83f0837706ec2ea456595b6261c39e4547830a063c298c1930af113ce4a9852507f508664188218837323040dc428987a22acc14444f1884a12b422544e98f6a378c7008e970c3e123a25cc7c5186112860a3815f104d02260678088893b31cc5fd810e88ef2b546a786d51dfd115643d8ed8882b1b543c843f198de3d8a1f4cd5707cb1b546d643199ce627ac7448c9f19620c621efcd39121d0e864398e671cdd0e4e009800f020a0ff21c6c10116d50d965508706868b243456c432595ae1b7439a41b992a606e2180c3a9072a1c8a177ce0b10a10b3e3218bf6859b2a042b642bb95ae1b74627427f92fe220213ec8431dae287c77288611671097654084e8845f0bbc6d4422d97f61ed2113ca6515b508663fa881084132b8c5ec42078a26128461841e38b161daa0e5c95b1b9d07263488ad6838304042128a5a834f2b5c32486e50fb905a621b8414825f0c6c02c82348207162c3e28ac081cf023c33140ad80c605a467740ab83d23e52054cd0110d901b676c885300b334a470e4041821208ac112402d876201040128d8b15b601040128ad9182200b44c38109083a03545a5805902e608ac112812f022a162c01d80ab05fa0c04056806d051202a406581c910f901b60368041004a2b6402c802d083a05cc084822b044a0354097811501560c0417e81c91856032a036c87d00da17343b6876711c902b65308ada815700ec115802516962b6c6088987076222dc22a8381015a29840b98f730aca1d9c298806d10fa37d413f81ca80b301040128ad915b630444c383b10dba299c02c841d005a042456d89870082009456c8c1116962f5c055879f0aa203541808b5907fa1e1c115828904f902ae1d88cb3079a146c2078381182a120202cc8b711c90106084804104561912020c1090132025c1fe403395b222f479a402d883a00b4084840c805b0f2c1e687cb005a01642bb8ad9183200cc5fe80410ce60ea456d8c11015605cc073857715b20f2c1e687cb005a016460c88ab00662ff456d8c11005219cc02087c50cba02ac0b980051bea182c10485131389039e49280d307420e4c535822d049221f41f886e081a7162c5b040ab95b2299c5ac87870f3a0ea456c855106821bbc4924041879600b402c83cd0f960104597810280830f2c1e687cb005a016460c821c80672a1c56d857707960f343e58ad9182200b402c8c19115600a429c8673006626341e180410446034c56c80050ff612e405540d381a61974116864481a713c42c68ad91296034c1258a6a81a711fc45087690bad))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc42a0862b902618aa22ccad704561162315c4f7059b285416643e587ca17aa313ccfd1a55188620e847d185630e4455445d99320b7c5c3893112810bde56c82f708b918663208a150a261f3429a45fd8a163d5a2f5cd4d1aae2b546d68b5d121d02b63c680ac8b7332c426383f11e06108e1568ef30846127a2d4cef31daa3b8c1df899c834b06945bb45319e062504779895105563b5c430883f0a61164e14d849e8ae339bc1b245499c121e8c3d9846e8a7f131425a84688a630a6c25244cb832a319a253cc231d2d10664ba858d1c9102de20c8f6c800f1eec003404f816e013a1b9c9dd13b611d42ad84a680b320dc1b98058825f0c6c09783738f9e32721b8c37106e62b92261cefb08d1121e1568486897f27ac720846e89530e5c4a084b51e7e11a2250cb8d13c912767378701039902d65c680b48923288c22a444b855a112a1ddced50775122670a89c10572203a243c4a508e33bcc211446f993e32c4234ca1f1bd611561568ef30897127c211c84b0535105e2618e87097d0fc64218a2087c7210c77343bf98da28821ddcc6d1dcd0ede73a8e8a872f39cc4f643659ce63a2a1a9c7b913350c764c9899a85ff1ee44cc400b80162662173c99313310ab6792896485573c944b7429b9e4a259a126caa115b5039e00980e680eb124403a424393062b5a119cbe915b1008e2c982ac803b008c00e416182c22b5a10ac23315ad084e0b28776841f0f0c5e6420b85e6290a0ecc1d915a9080e4818ad683bf043c26541cb88460e5a0a5c15f0e0504f67c28aca824311543b6410f80c61e6a068c3c30872034205ac10f1a39029647c8e5a809b01340138adb0dba32da026c027014a013456d84730c3e0c0c5d940a595b20e64375802707c60f2c56d84730c3e0c0c121404d8a26009c0528817009a285c42d40a58202009c40b897915b200dc21285dd0ba22b842898881114a2b6c5318a7f0c3e1982026c9790a5d009e013843910b5009e026836519c6013456d835315b2299c36e831d131a1e7c2a88027014a357c100862915ce1224269858b10121c7c56a824702e6048403d864301ba01dc2b8875d016a0ea45a5813f0132120422140b595b208042a884a118ba3682052c0270e3a3b4c639878d0f720d4c56c85510f3e01341b28e9115b6299c72886dd1dc20c744c6811719de162c03187d31332052c70084251ba61a445b189b1039600941078215027e084c04c8e1512fe2b8479280b50c4e066c5c1838b0ed2029205ac0b50cc6203c6e5862f03be01340e5831d15b61b741a98ad914ce009c2c58213042a083c21285510f3e263408b86ef0752315c105803b0fea245434584d109121d3c09e8e9e83bf110c181848115ce020c77d81df150a2c820e5c04d0396013456d86dd06a62b641b2858b0f3e2d2c5488551041629a4212811715021f040cd85fd0fae0bfa0e5cf2715a9052e56c85510f3e0efc4ad820303960b9c1058c0b05360eda013c35315b21544026836515b6299c18e898d022e2f445a883cd0b16105c2e58b4b0a722bcc250839b00760eec56a8247004e2b542a884a115e61e7c53386dd117a22ec6058b570d461b62013cae71006009c1d9897f15aa0d4c56c851315b6299c18e804d16b22b9c4018775055605cc55883f0804f192c12682ab02e60e040fc848114a2052c0134417809a2f441a98ad90aa21e7c08b80d5169608ac60b43f183f201ea1ddca670c3211ba1b2cadb06a62b6436e828a86a701341a982e9066b0cd424243538f3e2b6c36e8aa10b16284446588c90ea10cf64ba813e866b0e54221813e863b359c02642ff87020bec738862715b107862cc897503c1093e56c826d14720cf419a4143916a317a068c41d082d02861748bc880eb093c254404d809a10e442d404d95b61b7402680750f3a02845508bd90b4e0eea050cadb00ea19743734075809a2b6c080842500ea034455086eb01422f62068c58b15b61b740268037084a0404068885a80eb2b6c2128101009a0bfc03a8aa106f61b9203ac2ff009a1094080807517b21bac372807f014501d63fe8adb0dba298c4c387af0d3e01d435782ff063a013401b8425020203844ba8513073a2b841548adf1d0209dc23488a509f622044d989a7028618846f442ff95b60c744c38a631002329c17f431d9466013218cc80d111a11c217fca150bb6261c36e879f0aa2256c30287350fb21f6c34d8c0e84c72c743a44075820201d402685eb15b62a84131407595aa2b6c36e804d05fe1e741b28bd90b4e066c2ec897f00e90bfe0268101084a0bfc18c8bd901421baa18ccadb1542098a17fc10115b61b7456a87c115a214fc540804d14ce0bac46189870d3e322454b8bd90dd6216c0cd86990ca6169c2ec8199031214244bf80c10ad611d427d8209063a01fc63581b10b71098e2a48ad481a30d4c46e40878d7e1aca026c04d0872216a026cadb0e0a013203ac1e102021094565404d98e61e343dc87ef0a62013456c8c85093a235c3e9899917f60ba41ca838b12fe2b6c7cb858b0c6a394c77d8ee11d2235e47338cef171a04042128dd30f362b845b18d87096e01d43f7804d15b2040417480d1090901d6769871d03c20fa418c8f24809b2b6c38287551af21fbc56d85310b160bac70a8efb152e144c77086dd1d2231cc3c6879f1cce33bc5c6898700c6) (ReplayFast.packedGroup 6 0x1164251858f049632145fd822d0a76382c02c89eb018637f42f985f50bf63bec6b38a690a5618842608d891da6399c3d9868b096a140c23440c39c2a1e3469c8465015a3df46bd8d871a820c4425e8d4f1aae2b5436a8dad1e8604d4244812f0c6a08346778ad7021205cc642822d0a7601644f58e0b0a26116438e8987142a3b8474882e9072a1a4422187b3018632c476984c71df611a2106c311130e07845308a15041a25342cb88b30cc2144c2c682f9094e083420b8ad6894f2b5c18884bd15aa05cc22c42f99abe2e8c17c81850b3e2c5435642f994c2261c6af8a6907b62fc45be863713f227cc46f8bf70d62324a106c8b11c2a31cc3c68d3908ca02b47be8d7b1b0e35040f08311097a353c6ab8ad50daa36b47a18135091204bc56b8987142a18d46808e9105f60ba41ca858f190a110c2898bfb10ba11dc29d80c3041a29844c38d5f0a2628544ad880113f614bc5b08c591a760be44dc8a690cda328a106ce01094e0a3c31387d10f7a236c4ab895f0419129e7698f4300b21c7450a8ee11df612fc2a48e5d173a129a106c61318b1030e04c8097072a05cc23e841d115632cc08d8c19041a3e8462680c2897b261c50a8a811c8a2e0c3e6841905f60ba41ca858f08861b9220bc41d012e026402388ab1bbe21bc10540c3803e206429780c286232fbc56b430f9a020c3a168ced308d107860f08ada84fb162c3e2831083c31a647298ad91c2a34e463980ad1a821e342328f7d05fe340413e85991542078456a8d4f10ea1b546ab84b7091218bc1688ee10e3a14c4733863513ce17046bc8dad0eda2cfc642851317f61f14382835110ba37f45518cef1c021a8c2fd8e5b0a5639bc6c48dab098a105c25e84c707e23c0c77d84c88b832b6434c827d03c2285456a85990a261f1432882131bfa17ec29582570aa63e44115842515b20e5430b83d9006a221c3c14553954216642cb85691599095e4ba883304ad14c62cc855285a3394c639878d1a7211940568f7d05fe35040f08875096e12243178d4f1aae2b5436a869904fa2a842cc8ad91c2a34045f78d791b5a3d0c642851317f61f144ba870506a2038442e8dfd154633bc70086a30bf6382472d82d10d3209f42cc855285a3399c3d187b30c6a124c2958e6f01b61f0c6c484c5082e12f42638efb0cc508566d586d883c31a6413e8aa10b321efc37481e1042a25542cd86670a4a37f426b89750b820b420f0c69904fa2fbc50a81e087cb261c61e43518ae62a8427986f31b1909f634c8e5315b2385469c8c73015a35043c684651efa340474883e51dc228544c3871d0c6a0ba41ca858b06a20cd46bc8531026a361c54e8a9709123bec1c5862f190a25fc2898bfb0f8a1c1437284b9169e21746778ad51a9e17ec26085eb045a1b542958e670eda14ec52989e7167e396c3458cb11cde25042638c9912a209f2298c3e51dc21c7456c8c730f1a34e423282ff015a3df46a086990c6a394c17483950b161b9c43a8d4f1aae2b5436a83351af236b43b686ef1cce2cfc25b84890c5e27ac7488cb1098e287c1a88e151a020e2c642897f17f61c1442e836b097233bc6f185fb0a7614ac72d8a531cde1a2c64c85308ddf0f9434c8987142a13045ce89df1c190cd617483348dcf2b641748395130e285434c87bf17062a047228e7107151b4659f8cb1098e25044a88e6f1932198a188c55d0be60c42247cbfb091d1a8e70a8e011c12387456a86d51a9e34e416c469b9da60eea331ced707c61c74243422d95aa1b546a78d3918e608b46f143e59d221a647298ad91c2a34e463980ad1a821e342328f7d1a0218d417483e51cce0e542c58c8506a20e2c2898bfb0f8a0cd44bf885d1af21c1425c828f026a361c67785fb091217ac317876d13ce2cfc65884c70cc610945f68f8514b9198e56a8d4f0daa14ac1b58dab14a6378c444853b1282396c4a88e6f19323bec22544559da611ba1b5cebd17961ed2187c30f06d6378a225ced707c61c741f8845487cb2b6417486351d221a647298e151a7231cc0568d410f1a11947be82ff1a020e54242858b190a39841c58d0f017a144c5fd87c50e0a2b546a78875068635e442e8cef0daa355c25b8489166a08b41f286630c5e09d46f1876d1df61a2c769853b13d6327c72d8e41129232c464c844a8cc72c2414785fb0a563622225ced507c6198c351844a8d332b6c56c86990da2394c639878d1a7211940568d7b026a3df46c384890c5e18d46a08bfb190a340442e85eb0eda27ac77d8ad70b1a25d43728ad502e61c744c38a151dc204242898635045635ec70a8d39183636943488ed30496399c6fe828f167e17ec25a852b08d2362426284770d351b964c38a150f9a2a0473f46d99b1211dc74b44e9891e2d4c27446d197de2b5a1b1ce151c3a0d8c16c45d584aa1752351c71d1de5108e77d84228d3714ec766448787e2121a34cce5318e61e3469c8465015a3df46bd8d871a8232145fd8d0110ba17ac3b68135091218bc7488ad715b2042421289011df62fbc6b38dc11dc2285c38e86911cce18d417d8397167e025c04c846f11563b4a2f5c5eb07ca1b445e581de8d23144c56b822b1cc213045ce8ad513be19146d287690b1e092c584468b9c2a1c3424746638e3a0efa211ced507c61c741df84228cc3144c2c689750c4d194e35a876a8a83)) (q (ReplayFast.packedGroup 6 0x194450a8ee11c2a34e463980ad1a821e342328f7d10ea2b5436a8d4f1aae2fec642805b1c5a3d0c17f84b7091204bc3e2858b0a260784212806702f62e4c37a81a9061e38047488e090f46387408187670456359c084877b066a135416e8e510eda0854719819305c61da40b3868508a108567338efb0f660d8c72d85b91da639bc64c83e7189a3152081ce1515aa1b5469c8c73015a35046a78d5717f6321402d8e2d03c2030c03381a91c02382470e878d08ca3df443a8f4305fe12dc244812f0f462e4c32886f5061e3a4438e8ee11cce340442e8efb1af21c1416c8cef0f6608346588e5d098e39bc50f82ad094a0a6c4258ef31e0632645fc821480cf109438e898703c2298406188c3142a3b847338e151a7231cc0568d410f1a11947be887515aa1b546a78d5717f6321402d8e2d1e860bfc25b8489025e1f142c585131df63dcc7488103152e019c0b9822b1ace042419a87851ca2135416e876d0d7e0e5c59f846f1da62f4441083e71696010429c832f0492090467587690bee17e4226880d0e15019e06181e11df634e463980ad1a821e342328f7d10ea2b5436a8d4f1aae2fec642805b1c5a38547a182ff096e12240978ee1084a040c54b898714c23dcc74887c50e3a230c3288e671a0221742c58d790392378c6778e0b0a7601643d98363072e32c476984c709223c0c1488e6f1cb63974728820d0d160e5413a847d0bb6149c1ff88ad10be019c3ed8d888523399c64c863508d1040e4c38a611ee63a443e2871d1186194450a8e670b16144c56a8a4d08be0a440a588bd181605cc19a885f0ea22adc4778e511c021ea426a86430eda1e8c35f8a99167e040c22a42159a72396c7378c9905be39ec73e8b871282247c10a4471956e11c2254c651094f15cc4ad88010bb612ea234ce5114c2285469c8c9905be39ec73e8b870d7e250448f8d891b5611dc74b8e010ae6256c40085db00662adc6aa83d6883334e459f83651cf639f45c38e6f123e362420c8e5a88bf052c526859b117a2ada224c53b1cb5106623b853a86c7399c3d9839708dd0a4654587ae82071d5c2c581030f5e0a443b08a770d9a193401d835b12ae33820d4c6f30dea176c42f40c398e61e3469c8465015a35ec09a8f7d1b0e12240618e510c5e2b5c70a8d411a0204240d4818503121c043078b7306c63bec5f78ee11e0a285438e86411cce32143e6861910ba10642fe8cef121e3a4415182951e861db47698e0b072e387471987b308dd0d8e0d48b730c1e142c0c4818515ae04241158c730f1a34e423280ad1af604d47be8d870912030c728862f1c2a35046808ad51a9e1b540b986451b4a355c642858f012e02641258dad0bea21743b98b711e861db46fe85f108ee25fc7338e911c160e5c1b187b31962131c07a8ee10e3a0b4677d8c1b05a106a656b8109045606a45f787cd142a261c540863916ce156c2c785890c8a14ca0d4c1e1089233bc56b8d7b1a7202b46a08ad51a9e1b540b98d571b5a32141168e0b08be06a477d80c31ca234e46808c73108e35ec1b18e5b17f61e3423280ad1efa361c6a08d571b5a1db470a8f43190a2b5c084822b026a122431781e1084a2fbc60d8901027a3b8476986910e3a399c3d983971cde12a425a846f0d1611a47488d15098a2a5454d86be88bf030c7288d391a0207842248cef108e35ec56a86d51a9e02b46a08d571b5a2b5c0848173190a08b470583631cb61e342328f7d1b0e1db470a8f431b4a092c09a84890c5e3bec2898ad7021208ac2128bef183624042078ee11da6285c38e82dd0d221c6c73387b313d6117a238ca150a2e18ea22fce6f0a7d112622f8ad702121094480822b14c205cc322858f089219d433786770ce2306c4d584510be629a2224cad7021205cc2898da5049608ac322858f183613546af836b0d0a1a04224445f8c322b521b5ca150d6906a62388e6103522fbc56b430f916a268a0d4c1a91a9a399c23881e118e61e3469c8465015a35ec09a8f7d1b0e12240618e510c5e2b5c70a8d411a023b8412e8a15130e1c745408641101a39143d7860902f61504288861919de042422c8847190a163c3e685eb06d62f0c35086a908323bec7a1876d061e1c847178e91072e382c6b282a306c61ecc769846e835311c40f08ad717de06a21eac11b07a906a612e8a15130e2a0440688131c8a1ebc2a087330e6e144422f81a90d410c2e4a4894105be0edc65884c70da2198c73d8e7d170e0da448f8dab14a60c2a238c47117de2b5a238cc73018639442388ed317f61c744c38a151dc21e3469c8465015a3df46bd8d8715aa1b546a08d4f1aae36b43b68e151e862b5c09a84890c5e34040848c850d2221741b58e671bc60e5c70583630f66129c7488efb08dd12ee01983d6894f2b5456b8987142a04243488e670186394469c8d0118e607842388ed317f6321442e8d7b0daa353c0568d411aae36b41b58de31c160d8c72d8e6f1c2a1e342328f7d1b0e3d0c3d9817308b21c74770876d026a122431788b5028636bc77d8047095233bc106447195aa2b5c0b9822b0212306a20bc6371b450c4626c84ba85f3127c1f18470841b380470a8d0109d1030e70a8c730f1a34e423280ad1efa35ec6c38d41062212f46a78d5715aa1b546d68f43026a12240978ad702e61c744c38a151dc218d4680820d19de) (ReplayFast.packedGroup 6 0x55e52a8367019e055a30ac79f172a2c3c59845d595aa0da475b8e950c1614242fa85f100f515be6588b3f06ca2e1c1b48e6f14a6118a14ec42502921f3448a829d07060e2c2c78e70814b2cfc1b28e7b1cfa2e1c737891f0149001e11e80068613162c184455f915e157c5a3431b9cce18d415c887b0635131627682fe86a708ec626418f9ca2063a106ce67098a083479f41a999622cfc1b281a90c4106060c0861504be122c37b856f0df508fe6a78ad50daa0d4a0ddc1bb110208fc2ea453392f2081a271c96d139d0ae670a866106360ae45cc44299c2a3acc2714233885209d41ca8233125619b478040fd81fa08ac06a8ead0a6519b611d8a3e8a930774426430b8be60c2a22ec54915b5112617786ce85bf326416f820d970e0da41068940831f19b40c7845c8357077448d8d7c8317385422440dd95ae091c04c87cb0316037411081ab14a119b67288ad919323d7422e44bb990a353c56a8cef1af612ea22ece1508b90d061a08e1e8cbf282c35346158bea185223fc81d16ca11fa25dcc7309762132315c1e107d1188617786cf1cdd18461258c1283e71e3405a87d30306353c25581d50c2207cc34e45f78f5a2022271c5d70572138a2f5c59b057217aa194c6350cbd07e630581f91bf10c7e19487e9134e0c7c44243638f5a17dc1b144978b1e1f7c5a5862088c70a540e6439f96c20ec41cf838a879f380473542719a7209c21d2c50b19610a5624b82951c16118a0c8c181032108e61d28239079d05960af81650c55039e00680e689431e3425080ac84b702a43d5825a85573bcc15546639de623421cbce0b10290ab677d82ac846b08d41cb462f8c5e0e5a18dc31b13cd198611a89e68cbf08d44f5410f821e2d8a313cec116c5138e27188388bd7138c72e459b9c66397224cc49913a915062a08ad684e3189c2f5417782ee2b620b6c27102d90f7e31383de831b06342cd4021886e008231dca7f15b5008e37180228c4f02d43ac4489896e1222311cd87026a12222e6c855109e1732310cad914ea38ea095c12b02523772309c101017a3612032c61700c905de030817708dd183e2128ab317d91506598866b0a81180656d88c5131e18ca2fbc6d70e9a188a16cc39105b117066628ece8b73025c27a45b795b61b5c7cd459f95ae109422c8cdf179d166e43488e68b130c0c46084848a97139c5794549917a3b4205ac0b5015915062128bec8823331420843d587aa0bec52587ca8a7f2b641748c1e8a771c6c59e453384ea08ac51f8b348a6307c46d6451795b6261c65a450b9cce18d459f450398e632145fd87b487bf2e341ef44d395b6134c47a43e587ca2b6a274c5db0c02217a24dcbb5156a155a0aec5130b1615cc3df810115b61ba460486410bb6302c55b87651cda057424d43f182962f4a17cc3f11df6104c1568ed31daa0be2238c7c50ae6144c2ed847081f3036407c44e595b629fc4c38a61115e18ca188cad9115e298418844d3975e23b2264c3b11a6d064e76c806d0e0e064c75383e88923353c6398c85021e12420eac10f1aad074e0e981d5069512fe3d6862909a512f656c8c0b15f5098e3208a811e76098c63f40e395b6298c07141918322098a25dc2031a01098e36b82628937190450a86b28933332c2a58c7e871f205c31b838f0e21116e733863508b5098e32087cd04c512466ab89ee891f120c65844878b1e162c59b42ed9a2a2dcc34982ec890718d472040f9819e03e2237cec50662219419644698a2a2c2222aca9d12f511364f08d48889713941ed440592e22bfa010ca171739006600c8ad500422a6458c8e9480eb10fc03a4403879632ca1fbce4b15ad0bde56c827505ed0f9e2c583e687eb17d477c43e78f822d9a1f1c4eb0b162a8446c84f2842b085456a43c380c61c1467743af872a3ac21b1c80907b5006e737801b03990cbe2418cea80bf001402f431382f62bb217fc5f50d720c4a157c46505fd09c620e827105960aba17bc39505ed0c2e2ae85b681170f64280808a85b30ebc1c24291821208ac60d42738d963aaa106ca53041908563768498841b31cc642848e83c331cc48441a99a722e1c1b4891703da335c62a404980922b6a097cb5509ae2bba081ce151b0e372c36f8ed91b5a07b417140c38d3a22e424d4071942a114a02cc62b00b1019e5a58e3e80b31944324404983c2030c02486e9181222ec45e86510c91012602480c303c228645c98cb6809307845308e671c2a34e463980ad1a821e342328f7d10ea2b5436a8d4f1aae2fec642805b1c5a3d0c17f84b7091204bc061806717de35e46f1853b00b20e5c70587b30e0a33bc2128d0110ba1f142c585131df6285432888c3130e1c740388aa1152e2e4c7488bed19623e1426386a709aa39b44e586bf0c6622ec45e885f041a3974737829108960fc44a882ad1282127c728829b14960bec4258ab300923bcc201869a80e31c7406186511cce385469c8c73015a35043c684651efa21d456a86d51a9e355c5fd8c8500b638b47a182ff096e122409781e100ce2fbc6bc8de30a7601641cb8e0b0f661c1467780df084a124c3e28efb1a02117c0bd86f503520c3c700820d1d223974281830b1cde131c72883950c6a292c1748c99090e0f8c76a8ed30786035413a847d1476342c32f83f5080a1e841e8827307ee01c2033c71d0186))) (q (q (ReplayFast.packedGroup 6 0xba42048e910c6a399c56a837502e6361c2448b1b193e034468080b71caa0fdc0d981b50995034e56d800905f6163c1d7897f01a62fbc37240d39da63a4400486351cce030c7298c730f1a32145fd80b50ea61f4c677810f066a35ec6c384891636327c28982fb0b1e0ebc4bf8ad5092236943b6824b0a160a3c6188cb10bf614ac6c484bb031639bc64c842281a31c747698c73190a2fec05a8e9103c20fa43b6850b19620efc156849f0536198c6f58bef1dc1030e00480c3021215ba061c109018613bc56a817300120bec1d783b3072a0ba4204833501a602dc72a80dd07ee06540d981b501a1034e00480c3066a13bc56a817315b6299c4c38d5f0a260bec2c783af12fe2854329824b09450346134833681872b6c00482fb0b1e0ebc4bf80c317de1b92061cc730f1a00246428bfb016a1d4c3e98cef021e0cd46bd8d870912042428982fb0b1e0ebc4bf8e1515aa12446d28f4304960a3c61885fb0a56362425d84290a162fbc1e78d668013002420e8ad9142a2b6c28980d10012107456c8a1515b6030c28e80d315b614743d68ad914ce15445e8865d0b162d2c2a58c0b004e11fc1a040d381a62a0430c8191022e3d944c3836281a72b540b9829081a301244c38a61022e034410984031492103c1e6814902a20a8c2cb87cb02b9034608b8adb130e144c20e8a1501a204fc20180b71492103c1e6814d087e05443e58539169608741c8839b01a605145408f3b0b59057656d81670439051656a81731c6104fe08b841d18560a8c0a481451b2e005404b888a8187002420e8ad91856042411580d501863d6c0bf8c1a818704242a8879f17a22d2c60b408582e604241158459012e2c9465940098186012456c8adb14c2261c0048d5f010a2b6c32d87cd092a2a0428989870bba0572042c0c300922b6456d8a61130e00246af8ad502e6121c03a8247022e02dc2898adb14c228541018f270dd6216c3e2813f0132053452881e503d633ac221830309022b9c04280771c3617cc0eb876882cf36ec7b9415d82ca113412e83d70fc221ac38940c395b200242778ad502e62b6c53089871abe08ac061894d07fa16345b0851f0cd9030e0048ad90b96380456d820109de29844c38d5f1162144c5fd871d1da628546398e9117de321477080b50186009c32e858b0f8a117430e8207152e1adc507896b0bc5030e3c687d3030608fc56a8e5115b2399c6bd82031b0e3404244862b0149002656c8adb14c2261c084822b001201240b38a81018613e42d581511b81030e56d8ad902ce125454080090092070430d8e4f171a31cc3c68cef00c61f4c69c8f7d0ea62fec4c3871d1da6394470a8e671d222fbc6428dd31dc211340ef82e30186122458d8c9f143e0ab424f829b0cc637ac6588b3f0eda3b641388dcb1af6057470041678012012469c8ad502e60cf43c68cef00c61d4c3e98f7d15aa1b546a78b130d3a122412381730456109438e8ed31ca22b647338e9117de3a7c1018d0d0a063b840a4813f013238b476184b112fe029424082a507150026639878d19de018c3a987d3045604245fd8ad915b6261c50a8009150221dc07185b7092a1f340c886411d220c0c45d8bef1b8232147708639089a09745c1810f1032164c6bd8d870912074c6a6819903aa0a7429d82730349002656a817318e61e3467780630fa60dd46a78753045604242898bfb15b6261c56c8a15190a07cc0ea848902ce07d44a6851b07fa16344ba800914121ffc1e48a950a3e2fbc251824b1bfa2d3c3b9876b0bf218dc3be82e10cb21b042f1849882cf05cc36a822b021210942898adb130e1c747698e5115b2285470a8e671d222fbc770853b004e15ec46187c508ba1e1454b82dd09aa059c36482e31636327c50f82ad093e0a6c3318deb19622cfc76c8dcb0a8e38020e9c10902e6074a2c9c641004e2d2453c41d388b236942c78e7103a5151e2b984bc88bb1174338453b8e3a3b4c7288ad915b6399c6bd84591b5a163c3b680a50c5e380464f895b1606151c29d82d089873b8411a42ab8cc60aac2c943cf9dc2130a1b1c1651e761f7c1b142359e06288c1568235094907c633a8ada8207361c081400994fa00220f6ce151ca62b64403876d0a1612d450f82ad093e0a6c3318deb08b6062c6f18d631aca07b40f8876305c6191c1e743218b1a2b6c550879f0dba0c8450846938e3a3b4c7338e5115f6380405246919ca2062c73783b7196228140c786859e06288c156849f046b0a6c38e8662814b38546e58b990eda08d464f8a1f055a127c14d86631bd60294658456f8b720bec04c85a889873a4465885b905f60c6c04c84c711563b4c38e84c2831f39440c58e6f031d0ff656d8a67116a050c40d883d107618fa0f7cd071ca20424212840f087a0c541d8887b17de3b847488bfb190a399c6398ba907020e441cd8099012e07bc1fe8ed30e3a327c50f82ad093e0a6c331856f1bd519d656b86dd1b6519c656d858b16b21e7c36e88bb0ea117861d88ba91bb23ad42f045a9915632ca0b7cf031da61c742d44035806a05bc48a466f884a0404570433d848e128c19e8f268cdb153c33688a104963992336ca610ce219bc33b880917e9198665885319bd6198a081c76d0a62040a310c97f1d8d04be3df8a15025d002e1b3800a894311b4005436789421f9a12dc25b0fcd) (ReplayFast.packedGroup 6 0x20c2208035083a3a7a041c08314ba3e1401a841d0c3230ac201817f0521020e56a80830a2605cc50a80350212116425184030132025c1258e8f0195020e042803480b7009456d8a61182206dc2824035806a00242208dc0808305cc251403595b6261c0048a1500b6194401a8a8114ba2d24374878511ea1a7c2928d0715b100d602d87c50ca2144c50a8adb130e002456a80411a0e095c55180b7006a165c2a989250a4a20ec4024035801215fc01a404180b6162c3e28009004a144c50a8adb130e2b645308c1116962d6c0208d5f1249010656d807b001200941d88381158a261c5308c110c662a2c29c839b05b22b540b987c50a2628541158041049237046b3831505921b845dd84c90192020c5bb8a99040a193443886ab12221e1433488a8816f2b6c54584930185016e02d8a5d1f0a1f3456d8a81016e2fbc06140b78f9a2b6c5408513142a261c00483b117de37041668f3b089a0b2443c876b0b1e253c5dd8cfa80b7002402d8d0715aa2b6c08480b71516124c061824b1b49030e50a843512ea1634289828f0ee6034a01ac22b021210940048d0712ea163456a81730a2628546fe8ab10bf600d42958769000a0f643058d9503b502de004805b1a0e25d42c68ad502e6144c251824b15621ca46e040358456042421284470c6e105c35484b116ee00d401780c90a0208bc5a0405b95aa043c56d8ad914c2144c00483b1016e034402d80c30b1e161c5ba889718222d2c5628bab1b7a334c3ef86f712221fdc37c8871052e094424585e681872b6c4c38ad914c2016c6af80d1016e002407a80c304962b540b984a281eb2b6c5308513142a261c27f80f511fd043e2c6897515b605cc2898a1500122fbc25184591b82092c16382c315620a3c3b9810f151610d4069410f86fe0d2a069cc810c6e1daa061c51319a60dac0c0811507b60c0c1cf405b9d223b4c7338d7b18e62fec64280b50f1a0c143e983751b0e34040f080b704e2207c728800910f62b5436a8d4f1a72016c6f183971db218bc64f871d15aa05cc2cf8ee1045604246778e911a9e35ec73380c303de0b4419c8cb11cf62cfa068c10901a22b6456a81730a26285456d80d30b1e1e2c66985350fbe26d409f40d381a22b6456d80d3146e261c5308d5f016e002456a8173022a092c25140d381a22b6456a81730a26285456d84ff01a6163c3ef878b0fee043c29a40d395b6034427f898715b229846af8513142a002407a8adb01a213fc4c38ad914c2357c0048ad502e6034c12584a281a7144c50a836b0ca621c4433871312220f5c29e80d2827f1fdc62c41158a262854669836b0ca606043b4887107b6386c38989110aa9043e4da8c5881eb0c0c45e88bb18162ea458a871309ce0ea440e886305fe3a0a069c4c507b503465458e911da6399c6bd8c7317f6321405a878d060a1f4c1ba8d871a02078405b8271103e3944004887b15aa1b546a78d3900b6378c1cb8ed90c5e327c38e80c395aa05cc2cf8ee108b202641158109084a33bc7488d4f1af6399c0f78d6705a2120465880c901062cfc08a8e7b06d20cec72b40b795aa04240698adb15b2298456a8173130e02dc6af82010a3a0344061824b0945030e56c85f70f5a1544289836b0ed20f6c70d88a7084a0a4c0c640b795b629dc53e8a8b15b215447488e511af631cc3c68bfb190a02d43e983751b0e2b540b983050e3a3b4c0048e6719de08ac6d2822908b2167c24882490b1e3b8440f8dc1062a0b0c15e80b706060de457d8e0115fa01b45eb862f12be255c64f81dd05a212ec06140d3801228540848ad90aa22b6c5308173130e369411484590b3e09242c7843501ea1bfc6e0831505860af406e830301a62ea207ac58f049200240848ad90aa22b6c530898711fe0c0c5d48dc1062a0b0c06940dd884a2b642a88afb05ae09dc65383010ed20f12069c32f016d034656c8551092d030e65882ef0d9e15c205bc24b07622b6c56c8a610a2628541a585e10be22ac43ff876910f2160a03dcadb1542261c45a8a61116623c40a1402395b622cc65f400980462b6c004858d12ea2fbc37240238046012456a800902e60cf2004c0230092002456d83af05f625fc2c7807b0dca337c578407b80460124004833504062b52011c0b701c602dc0118ad502e62854289821306420a42011c10901862b6c28e80b70b2e149431480e315aa05cc5318987142a144c2c6897504260f5c31f80230a8a13e440d8077097e2a2c49f8c0300f60c7c32940c38186394c05b80e318e61e3467780630fa6060c1158ad502e608fc6a7871d1da6002431a8a151cce16346428bfb0a2625d419e81f303aa084c680848906422c6c6bd845904420df404c809704960a3c6188ab10bf603d42958ee11b1224740f640c3816e038c639878d19de018c3e9818304562b540b9823f1a9e2b6c4c3871d1da6002431a8a151c2a399c28d8d7b190a361c5fd851307fa16344ba84890922147c7a182b904422fbc680824b1dc20a3c61887730fea17ec2958dab1b1221342148eb30a1612d450f82ad093e0a6c3318deb08b617ac49f8e970756323a05bc00905d20e541d785b9197a030c05b847d1156093c70940b78212030c00482fb0b1e0ebc4bf833515b6034c45880b70c321b9421c83d4816f3b4c7298c730f1a32145fd80b50ea61f4c1d783b31af6)) (q (ReplayFast.packedGroup 6 0x302202dce010d21001e025800915ae2b6c374858b000e1e94121400780b6012c0048ad70f822b6c461858b004a1ba40cd8a81130e020c54b8006810710940e08ad9072a3e4c3c7874b00c9016e025800915ae2b6c46180250dd2066c54089870d3e2a5c003c7c10b160f9c2ee866f1706113431c8e7f0d421da4738850912d61cec397838b13aa0ea43c88f21000e173a02cce151e860ae2025c04b1a0e002456d870500960ba41ca8adb07160eb40048ad718e61e3401280271a7211941ba82af1af2361c25b8ad50daa353c1e18b131b5a207c70a8f4306362fec642863500ea1c747488e6719de10940808b8d10b6072c2ee8f711ba63b84370847708523acc2858cb1098e287c34282ad1932127c737829b0bd6198c3458deb068e3b4c0a4814d14a213f47748914809731cc3c6800915ae00940138d39055e11941ba8d791b0e2b6456d804b05d6122470a8a97153a28545308e5115aa1b546a78e911cce1c141e187c50a2633bc5898b8d0bba374c6d68ee108ee1db40c5862f08321a447378cb11c02131c342895b0bb6200402c8c9900662adc31e80868097394456c8c730f1a002456b8025004e34e42328375055e35e46c384b715aa1b546a78e9115b6399c6428bfb0e0a0f0c3e28cef03822c4c22f8b8d095636b43798477103e01641cb8e010dbe11243178e6f076e32c4263805b00962f9420983e11dc203e47878234809739440048d7915aa1b546a78ad7004a009c69c8adb07862c4c6d68705171a2fec6428c7319de12ac23b8ad90f8a117c37980591c0211243c6846506ea361c1cb86df1cce39bc1db82af096e207c3178e911962131c0bd81c10b161c74769804b1dc2124c17c85d51931016e72880091af22b5436a8d4f15ae00940138d3915b60f0c5898dad0e0a2e345fd8c8518e633bc255847715b21f1422f86f300b23804224878d08ca0dd46c383970dbe399c73783b7055e12dc40f862f1d2232c4263818f00b6104c261405b9cce3a440048d7915aa1b546a78ad7004a009c69c8adb07862c4c6d68705171a2fec6428c7319de12ac23b8ad90f8a117c37980591c02063c72884490f1a11941ba8d87072e1b7c73783b7055e12dc40f862f1962131c38e816f05f23b82012cadb130e002456b80250f7e016c56c82e9072a162c2128a81142a2974335838b17da3a3202dcad70ca22b5c56d86e9181200d645e88bb0c9100960048ad7004a194402d803505d2002456b83950b1618d46bc8c731a020d9c0c18d871a9e2b540058a151d222b6c7338f9717260e2c70a8049091232144bf879f0aa22fec38287c50a2612e4147854119de17ec77084910a563d0c6c48dab063621342148eb30a1632c42638685193239bc2cd8e971c0213a42e688491105016e01a800903e2341c0244025806a009402d8035001207c4683804880b711f460e82f700122b5c56d8f97009206cc38283250c2a19ac592405995b229842534035806a21ec7288025001235e463980ad1a020d9c0c18d8715aa1b543c683051a9e2b5c56d8e67190a2fec382865119de07546d6881f00b234e411683971db218bc0428e010daa3a440048d7900b63b84041408595b22984254408397f631cc64281d51b5a399c2248e6f076e083426382df0d09016e1d8820f050a0a0c24980df021a371a02ccadb00122b5c3e2858b07622b6420e879f14ce15441928059093619ac33483930796103c60582c3057a2b9c6e382d7005e09dc1808a9e80b315cc56c895b0aa2299c3cf84e90fe6215c019403580922b6c0048ad7004a15ec2a38d7918e602b468083670306361c70a8e011b962b6c56b804915b200d454b8a9d0af6261c2a88a670dba1e7c00584891ca210746a78ad51d22399c64281e117f61c142c587c5064a1504677849b0cd23b840c9849107d6302c31784f10c661a442fc8a770a91012e036862f193e287c15684a50536198c0d48dea806b2b5c2bd8034804b009468380091af231cc056878d060a34041b381831b0e2b5436a8bfb1a9e321456d870519de07546d6881f084a2b5c32888c3004a21ec38e8ed31d22399c56c8e5100b22b6c56c8a610012109456b858b0762261c3cf83250aa219ac3348b0f081e12f46058ae705860af416b80dd04ee03045eb800506022d2c13c82a9009609ec017809f0139016669c822d072e3b643178c9f00b62a5c02c8ee1143e0ab424f829b0cc637ac6588b3f06ca39ec73e83571cde24640d5846280b73b4c73380091af231cc056878d060a34041b381831b0e2b5436a8bfb1a9e321456d870519de07546d6881f0c5e327c56b87c50e3a117c37a84711c02112473783b7041a0efc15684a50536198c16f83ba80b30ec414280df02d22fb41e9810d12f900d656b8adb0dba0fc2012c00915ae01242bd8adb0dba1e7c6398d0100160d9c0c18d791b0e122470a871d1da6353c56a8e91190a2fec19287050b161f14289866919de15042488ee11e860094174839506361fec1c58c9f12fe287c25c82ad0bf6127c295829b1b12198c4268deb08520e92012cadb15b2302c349400980120094041805b15b2341c56d8035005a2b543748a811f2e134c46488cb0b32261c6a8847d022e23ec07e8232804b2b6c0418035001200b456a80250f7e285426b8b49091a0162012cadb005a2b5437480250762066c1c040838012) (ReplayFast.packedGroup 6 0x249203ec0c700fa3b7a08ac42506f5043e4c888cb09a5012e025800a8207261c7c940f785d22eca071cb6f0c4217ba068ca4115ad02de56c826d068900f608c803c81671974059407f807208dc03f8d1a816719ac38b405b884a00dc096404d846e00dc21280b318e22452025c03f009a2b5a020c0e301b5002e025800b0b16010456b404b8016163c02d82fa8017002c0818bef15ad002e003800b196e1bfc56d8987115e29fc2a880d1102e25e40778a15173a06ec06d400b8016040c5f78ad680172b64003800b0c76012c13a841d01a228541ca8007102e25e4289830b01ed012e00388171591002e02d8103000e2b6408780d11e0a2b541c78a1515b629fc21a860918e63404005878d015a22fc6bd8d870912078436a8d4f0e3a3b4c7708e531d22385464289790cca02dc1858e011b5a308c025410f8206001c57c8ad91caa06cc0da82e900b62b641ca800707160d0c1984103800e139456c800715b610bc36e805b08e60c0c4628485017a181207bc88110161fc202dc00715b6016c00380d109c618fc41d8f5081e725fc18540e3800e1f1420240dd800e162c66440db8422001a068c00715b629fc06880db1f2e159206dc0d11a0e03740688ad71a0e05cc06d40dd81c62b5206dc0070b1a25c41858adb14fe261c2a7802717de2e741258dc90f1103460038adb14fe2b644578a6701a21e7c36e8633131a2c3c0208b3081a3010456b40a7846e00dc55f40a5824234a476c407f963e04b202ac03f15ae1f140528055112a0bf42128adb0dba2f64104840d0b4e01fc62780a2814b00fc56b8adb014a1b7414540a595b20ba402a40858bfa303a02ac08517660152042c0a515aa038a00dc50b0035015601f8ad7009a28540528ad50da615ec02a8b49010901560528ad5007e2b5c0268ad9074e04bc52e838b0b16039c587897f07660eb4384805515b5029606d8bb301a2036c56d803f15ae01342898651142a0e743e280dd084a00dc1548d01190a33bc78b80eb04b602a453386dd01ee3a440538e011af20e2c1c1897f01e6023c0498e81040e3a9c335866915862ad43138bed081e15b460583ed1156361c77081271eb23b4c407805507d2029207ece81040d03de1ce803f15ae169c1c140f58cd232b200dcb991cce006a06dcadb007e3ce2068c0d115b2036c68340dd807e2b5c32e879d1d420e0a06dcadb007e2b5c0688ad901ba1b7455087d506be036a06ec03f15ae187c56d40db807e2b5c2d287c5074e1b745508acf0fca36c4335823b006e37bc2be8c4a81a3034456c83a7007e2b5c06d8485011e169c1c5897f07660eb456d8055807e2b5c02685130f8a0a3c50a83a7153a2a5c02a82bb0db600dc2128c4b05a6174413b8269130e298c23a8e811566061c4d38ca701ee31042b58445110e0b9206dc0d1007e2b5c5508ada81a32b6c01f867480ab00fc56b8aa1090a023c25682690c1d014e1b7834d00aa014c0584065860622d4667403f95b6019401f8bef142a261c3208109012a08c4294861904c617f463a40a18b8630c203dc513142a2a3477e8e98807f00fc56d80d1186e2b6436e828b19c500fe01f8ad901a22b6c36e809505162f6201fc0d1012a0194050897f0f8a144c50a865100f614bc409880d0b3a081c3c28ab7007e284203dc065142a144c3e28adb0dba0cd45678109006e261c63a85d100f6105c73b81e281a32b5404a81c4803703440c2801a81b325d42898efd180a20345e384fb06d615aa052ce5115b2399c0528eed13c63bba069c56306d9006e7338e5115b22cfc1b2801b1d6d0346728806d1732394456c8b3f06ca127438d40c3942a3ca205bc1d517963a9204fc9751e9d02760bd877f0a85022e56a81e7042a2f1a041ce4107420eda032cc5b00c901ee49c893f044d01966718ad501c5016e56d8a630a2d012e0818b991b960022020c00715b62b6465b88af09ca1bf40bd8a671216261c2c28041000e370401384590042092c2c787888083001c56d8ad9196e1b5c2728ad502f6205c50a89790a2622040038979102e29fc6b38dc1008211643f1824b0b1e2ab2013c22b0212231c25140098652327c0e6848f0011009621b8410801337ac1df82aa800f002456b8adb000e2a84012869f07ca232c464840b0dd2069c4c38a811aa216643e08082804b002456b80250f4a2b6c0038aa1133d00960138ad900122b6c0038ad5004a07042128ad715420e5430b860b00b61d2c06c804b02f62ae4125800712ea2b540048ad7016e081202dc02503822b540138ad9072a185c30582e9000e25d456d8009130e2b5c2cc8aa100ca14041ec8779160a2cd421d8073011609dc02d842501c206740d182a11461016e00c8a8b09261a9431986f30dea24e43f6850f0bd2092c3b78a51023e0b3a025c23b15ae166446e40278012001c03d8ad6804b285456d8009000e3ce40248ad5130e2b5c2cc835112ea01ec07087c50a261dcc1478ad9016e00742bf8c3f0c16111c06d8a1b0409001e0048adb0e0a00246bc8c730f1a2b5c01280271a72119456d83c31efa361c09a804b0f82162c5fd8c85000e3534374819b1502261c7488e6719de10940808dd30f6a0f7c40f885b0ffa17743378f71087e3b8473f897f07160e541c8839b15b239440fd815703321db46f18b1b053e016a043c5dd0cde39fa042cadb1816)))) (q (q (q (ReplayFast.packedGroup 6 0xc9c76240af934a0272046c0230ba603aa01ec08d004600f456c83991542021c212861715b201a43748a81130e3e4c0b787b1146a027611b81010e963d02046c6e915022a8426988c9119623ea01ec8b5154229844c38a568057008c2d280ff12ea145401583dd1542012c11b8101013a008c049803d07ba2a8404380cf011a045454086e915b2043c7c98069030502360678023012600f40438ad518b6023407081a30342174c0c18ad8811b2b5403a804b0046316c0678975012600f401583dd1542021c11b8101130e146404680eb0d8e174c4198ad90732072c1f7850101da056c6cc83e305e2245413b8f3c813b02742d280ff12ea14541ee8aa115021ba43e08b6f191a158405784f70f5d02be0558ad8813b2b5462d805f0ba62b641cc8d25013a0f8c2798779124617b409b86f30d5e01dc09d81d881570e6404ec093005608dc03483b8811b2b54550804b07b2015c0ab80190ef21abc2de88f2810f008c025823706060dfc1748adb15b22a844c3812f15aa316c043803d0b4a044407580e100be033c02b83d90ef20572043c30315b62a844c3812f15aa0ba456c8023090203242e9805e80c3205c0118adb0eb6230408986f30dea15a453987f90959010e363805e808305a456d402395b6261c0038a7f1182008c319877909ca2b64005875b02f6287456a80ab1542046c3cb8599008204042128113037237a42b480cd0ff2010c003802309ca0ba456c404395b20e54153803b008630cc1ec84db088e0552011c0410202001c56d88c114fe261c56b820304562b542c68971102e044c23d802315b20e541b088290f2a092c043404180c20234003800b009210dc56d898714fe00842cc80dd008102360058049086e001c56d89870042001c56b8adb14fe261c084822b011616344b8800106161e5430880da80c302340038061000e11841408adb0ad21d6a030c09d00160124003842500c210941158109017a05cc56d84e51412230456c80af072a3b6c3bc860c80c3018456d84e5154203844608ad9015e0e543bc80ab089e048c207406180160124003842515b613943ad8aa111822b6405783951db637c43bc82a70c163cb41348061030d027656a8a1c811b370456b405f806e03ac02a8237084a316c0808139145e2f8c0708ada803f056c0994015971a042400f805f19c62b6c550801511620234212809d038a2edc0a2818717de240456a824b142e2a0432082ed08a5005602f801300290236084805f084a0dec00f814d011903ce56c8a611215017e02f898d1acd017e00f800b171a012402f8173004e092c5b98109045634546898b2b000e2b6c53f8bef01b603cc3c3809b0c8903ce2f980070aba386a02fcbef15aa2b6c0038a89171a190400580490a9e2dcc68a8d13165617fc63f8ea70596017c0038ad51512002c212822b062603ca02fcad9062213644578a610a9a1a3c474873c803f007c02f80071431017e0848adb024a017c67486f30dea007c04a830f17b1049656d801f024a298440d412595b6007c45a83031bf5017e00f8adb031622d41818dfa803f2b6c0c7800b171a01240038ad916a62dcc53f8987003e05ec0928ad9031e007c0bd8987000e29fc0058b8d009208ac5a983ff0a4e009c125816b118225c42c688f302a21de402f416b971a063c005804915b2007c0bd80270492001c53f8239130e3454689817116a62dcc2dc819115b20e540b5843b14a609bc1b882e9166906466c480db015617042cf877907ba18042b4412595aa1ba40928b8d0016012400f817b000e29fc212822b07fe10ec26680f2824b167c06d40f38876294c1378ad516e6149c689819303fe336c09283950561007e4c3800714fe002c1158d151a26040c5768173003e19342698d511182162404d80f319cd063e56c8adb032205ec0b98ad51502040c034818f0a4e0ffc2808399066103b669680ed0e71064e56a86410f9a156c3a0419195b206443bc852707fe140456d803f1132261c0c7806904562dcc0c988b1045604240c881ad18a5064e66d80d7074e0ccc13b89a714d210ec6cd419195b2149c1ff8501031e01a41cc8330831f0ba456c418b95b605ec0b9818b09a5042e56c84790386042c198418d94b22b6a0c5ca8115a9060e1cc89208303230456d417f95b6040c47e833082df2b6c374811f11fa34b20b4c8c1015d059e56d8a8111ea04bc10f415d95b623cc472817b02af2a2c5408018829b2b6c0a2caa1028a2a8456b810919fe05320a2cad71b82285c003898717de00045ce808b800e29fc4c3858d12e20c2c06d81450a0e3d24045824b02e6009a0a6caa115ae053456c8a6115aa2a040ab898d09f2025404e41579542359c56b4151880a3c220a6caa115ae042400b8011012a33fc1cc84cf013a2b54540814d131a030439c84f8829b2a846b38ad682671cb40994015801a005467940098bae3b8438e800882932b544ba8299051a1c9a0a2c509102e25d450a8c050d0622045e38de904aa2e2a0a1c00b009104fe08b822517e504be56d8a8119ed047e08f8ada825b2b6c13580ae82372b6c46586f511e9031e08d817d018e33a2093cf7d0c45047e540882282332b6c5308c0b1971045656d86e9150222d455084d2818f2b6c56c8ce319122b5462d8a61023604544c38013001e005c3a18e131abe1dc42d28a15013e) (ReplayFast.packedGroup 6 0x2b6a0a6c72b15b505261958ada828b160c56d413b8e722b6a09cc43515b504de4618ada8227044c56d41339d422b6a097c74515b504b639f8ada824b176c56d412389822b6a08dcc1115b504566dd8ada8223316456d410f98162b6a085cbdf15b503ee5fb8ada81eb2a9456d40ed948a2b6a074c62d15b503963828ada81c314dc56d40db8bc62b6a06cc55715b5034e53b8ada81a32ec456d40cd932a2b6a061c8bd15b5030652f8ada817b29f456d40b9974e2b6a057c8bb15b5027e45a8ada813b261c56d409b952e2b6a047ca9d15b502365c98ada81131bcc56d404b8f1a22fc1ba80ad08ca012c69c408795b61bd445e881a80ef2acc5f040738e0a01ae030801919c50186272800680a7169c04d8ad6808f1944023404f8a261edc3df87311f1e19a4470404795aa195432440438f8a28544c38a7f1e1614ca020c7c5040d00c60078011137d008e53f8a1308a900762ce8ced07ad0066011801915ae0424674801d128624f40c5401d803a006456b8adb00463d1456a8109012a39e461d824b0062010400c8ad70046042456d8f4515aa025461d898702ce05140688b69029e216a018c5590ab600c2020c01d00322b5c011810915b63d1456a8a81012a39e461d824b060624ec45a88c915b20e640e5806902061464198814906ba00c47b881fc80632a046fe8641142a3c4c640401d80322fbc56b4019803a0064011839d1bde015456d8aa100c2261c1f28ad50062007400c8023073a37bc02a80eb00c22b6c55083e515aa182c4c38237006e1094447807702f633543bc804111e62a2c02e8b9103b62acc0448c3f00a500c640d8a4d0ef2381456c806b0a7d008602a80fb1b7d007656d898715b600740398ad8803b018456d8aa1025e2b542d28023010e025403a837f1616024c11b8019111e01dc0348a11011a05ec12f808f111e008c03b80610032021c2d28adb1542023412f817b1422072c04a807506fe2c2c21e8431086e00742ae846114fe034c0108ab70692112a00ecadb00d204bc56a806b046e007402183d900622a2c023863303ca06546964031806226145a082b3058231240278194811f041c047837f16162b6c020812d16fe1ce2047c08f15ce261440c8a730cd21434645408f8ef21ce40608aba811b2b6c5508a11025e2b54269875b149e2a2c6928b9101922b8a043c08715b6174c56c408780320ec4301802280d708dc0678dd1149e3492023ca8b14da05ec4a24019810e2b6c55080190f8a1694011808d095a109401b80c100d602540478ae300ea2acc513804701b101ae011808d046e12b413b8037073a018456d87c50b4a37f42fd85c501623814035408d8186285400c85130f8a0b7432e8f850046109401b86c31229021e44780870f8a2b6c55085a504be2b04212840c810f00643e285a5013e25d450a80f515b62a840438a150032144c3e28aef05b9021e043883b1ace085a043c51312ea323c43f83230ad501d637985ae80e701844a583fa808b12b40758425006e09a459d875f07a201140648ddc80c3223c1308939127a24cc00c80230f8a018456d88b5119202f456c8ab7186e285455440618046223c1308adb0f8a24e449e893311921bcc2b484b30a1a16fc2f4405781ae0354290405395b61ba456a86dd00ba2b6411b817b095a10941ce803704ee37bc154872500ae375c03987790192014c1ee83d11c7a2e42029cadb0dba05ec3748ad51bae032402e83b1046e1bd42b48991000223cc55983d115c62a2c5b4868f056a014a02fcf170e0a33ba021c35f03d22a2c4a2403d81aa23da015c10d01262da200cc01915b5007e2fd80b08033012c550803d15aa008c00f8ad9116a00ac3bc80750032033c20386c700bd0066550803d15aa008c00f8ad9116a00ac3bc80751c7a00642ef898718b616940218023003e2b642e980ea80870f6402185d300be36e434686770e1e05841874043945e08dc08080ae8057007c56c88b5007a2b54015802318b62a8404389870bbe2984021804b0046017411b80d5083e2c8c455838d02c6099c03040438086035c0678db900ea02342e980ea811b169456c8a61130e269c4ee8425116a2a8456a8e3d009608dc02b801900060564534809d052e19dc4fc89471186291455740438046012c11b808d1652010c0df408d8e3205ec0b1407582f6206a030c17b1b7d007e043802300d20e64046801f08f203b200fc023003e056401e8ad5046e072c03a80b901c2018421980db0d2d0186080840e803f02340308087007a2b54025802b004608dc034898703960e6406687470216140459a827701ca1bcc37a87ed003e008c1cc804b00d208dc3a38501166a09dc237877900ba03246dc83d1084e0304524401f9bba007c0748574803f01d4011804b046e04040e3805f03ca13ac00f40e5811a021c01183990096018401e8ad500d208dc06687470a022cd4237802b00ba261c0e580751542040c616815707b2099407283d1075a03247b88e6881db0d7419840e182b208dc20d872d01b709143708b9e81730e641d6835901720b6c1e040cd810e2a8401e8ad50046023403489870732316c0bd80cd15aa012c594817b046e01a45508501019e06f405e8a4e819b0cc452780bd95421f144aa8904811b00f456a804b004601d462d808d0ba6072c011839900d212b4070842503f2)) (q (ReplayFast.packedGroup 6 0xc5421e8241012e00240a180071a0e11840458ada801315fc2e8812b02523b6c1d18cda800b002c0b4813f06ea02d456a86d50d3a353c69c8cef0a0638b4003822b01b634046398bfb002a32144128397028621ec17384b7103e153c064802d1da600147298141013a13745f78009173a0bbc14a8e011af60d24706402d805a001c332803b09ba02742468349083a001409f8ad505ee30647098673013230ac5ce82230ed201bc2c68c7680df00b40038665028200ec00282f71832384c04c864b0c620b14563403b800e00b433283c7028100b609f803b005a2b5201dc005028204fc56a8173013a001c26e8143102e285402b806f13ae04e44d08769007608ac31980d480df050c08b8439084100ee005847d04ea107409f8ad5000e0c0c0c08103072a30d46858c3300de00ec1ec83531f11001600280068283001c0028ad8827f001c0028ad900320ba4574810380a6121205acc85001634e40038c7317f6077c05a8cef162603944588d4d03a221740818d00827b2bd4003413b8d0e19ec69d41238d961ae411b805a822b2ff405641139cce2b647288eb71635041e353865f020204c207ac9ad134e0ef421682f5076a281a041c08309062b6203bc7c50cba01ac0308651008e1af4340807701b200042ce40f3849a2f62077c5df156637544d640d595ae05cc5f940c181aa02ca04fce671c9e2cfa040ccbb010d007e5718389003e1c8a02aced3196212d47708ed30e3a027a023c5130f8a135200dce671c2a1db400d862f008d00fe01f8ad70d76030401f8ad70cce02040b2805481a3082c41681068103006400580e7007e2b5c3cf86bb0a261f14060858b05d200c42ec897f18260a3c077800b00320ba42ec897f00aa034402a89fd0101034609e852f101a0342077c41f11560582064c0191d2102de56a8d4f082902c656c82f3016d028e1f9814c812f2fac23c81f680cf08dc0648c6a80af18dc4f088d312c100162728ad70212001402b84ed0312061465b817b09ca14242fa80670b1e2dc4632845080cf015c28484e5196e05ec00289790312061456b8ca91b7a1c5466981430fc21314431891080af25e402b800509ca2b5c65484dd1976027440b8067012e026407783db0b52357a033ccb709ba205c654805709b2241c12f800509ca2b5c65d8dbd00ce044c45981151d260f5a033c2fb00cd015e04e80050c4a27846b48ae117da048a002ccb702f6139456b8ca909ba205c22c84a30b1e092c4bc80ef0ee6001431b8bef01f500162728cb702f6002c251824b08b2163c4bc87731952205c26e80ef15ae08ac084842519762f040b180050ffe03cc56a80571bc9011e64f8046813f287c04f4047943e011a04fc53101e9011e33080f4808b006401c8ad9013e00e456c839505d2006450a850f07ba057c2d087c50cd204dc02383350d56036409f823b15b20ba41ca805500d22bd402e8045013a0c1c33f87a70cf21e444d589a904ee04ea022c037084a12b4022826901622b8c55980c9014504fe5d48142813f2b5c6718d07028500e600c8039013e00e421d850f07ba16843e2806119c60e74147897f0bb21204072813e813f2b5c6718007013e205c65480ee827f041402641038c26080a07ac183055901ce0398ad881c72c2407140db82e604fa03acad700ea2b6a069c10315b5034602a857915b5020602a808115b5030601f8734817b00fc650407d807e3e42024cafb00a900e6024809f02e202f4024809f142a143c0af8141028e168432487c50cd223bc569842b09aa26d44e4823d07b610941ce809f00722b54545850f07ba0a9c44882a904ee25fc4ba89791cee226c41782b71232338c6ec848101b205d403e823b0cfa31aa05ec049013e285428783dd0282051c0d88de9035e3d2c56a839d19c605c402e87c511de10ac0cf80d9139202f4060817509022ea413f85d88183012404f81b1028e05046f48171142a3d2c56a805d0f8a10ac0cf8ce3035e036405e823b11de27243218a8b0a1e2a640608049151628547a58147028237a404f84dd02e223bc3218ce3035e06c43e280d904762b5402e80d1073a143c1ee88711562076c5c8816d07a232ec0c58040818322044b580c101a6029c3d380f481a7012465d8147028237a404f8ce3035e06c40b887c501b208ec06883dd031612040c340c1924a0f6c717800300b603ac34a40bd860e034c05e80d10f8e1fac1bb833f01b61e6406083bd014e379a0c5cd5f09a2035c635409f800e1372024c09f15ae015450a815f028e05c400380490fbe25e40898ca9013a32dc68380f302f62fbc0138b9d04962f020b8cad70032338a04fc171197602743198303013e061a053c0a70959061e3e285a10cd201841ce850f006e109415480fd12fe176207eca1501f905c60308cbb013a04bc319405185fa0ba40c3830315b205c4028816b0a4630220c3ce61000d058e2b38167102e25e41fa816283070a6c24f417182f6066a0b7c97f126e0e120b5cad7183233a201fc03f0015015602a800a82d3002c69c878d08c901ce0398ada808f011c56d404380862b6a079c0f315b5015e02b8ada8047008c56d416795022b6a032c06515b500d601a8ada82cb151c56d41638abe2b6a0b0c49b15b5056e2388ada82b3059456d415784322b6a019c03315b5055616a8ada82a3165456d414f930e) (ReplayFast.packedGroup 6 0xe405b800d15ae00b456c8cbb006a013c00783dd013a2ff4328810f005e35e46808d3908da00a41ba8d87000e3944036809f01060ffc2248477190a00ea01ccbfd015900be0028e01024a03cc454400f800a00d4016800d15ae003c240807300cd003e00280191ea9001e0118009000a013c02e83b117fa003456b8513000e00b456c8cbb0f8a00bc5fe8d011a7211b40168ad9001a2b5c6bc83dd00a202b46428f7d026a361c01e800f016d00be0178005009e399c5fe800d15ae144c6808d39094211b40168e5115b21f146bc805706ea361c25b8115016e207c0898b1b1c9e033c09180b309a900be02a8051050a124c66286690b4202740178a15007218cc353807309c20c0c321840101e202ec05f807e80af2ff4007403d809e399c01a8d39005a394456c800d15ae35e45fe8d01103e044c3178b73014a0e5c01d803d08ed0146011800719762ff402a809d005e19440878632809f00b456c800d09ca2b5a017c009000a001c02e809d19762ff43e28437136e271c4e585130d4e14d47c285df134e26b421384571efe00bc662402995ae148c0148c08807b0014291816719760e74079806511d900d6016800d003200145d9809309022b5c0398067000900ae002802b015611a2016c01901ee0012006c0050032338a003c009003200140038ad7001a05cc04a8ce9023a1322003c005006a0014004800700ba22ac016403595b200d401e8ae3079a0414580403d800a00642d1403581620012013c005007a0022012c0050032019c13489d0800700140128ad70a46059c001802715b2034c04d80350f02017c1cc804f030a062428487690032015c2f4404f800a002400c809d0732059c3208a1501f6276406f880d1026015c028804e80d7065c32e8cee80c300fc69c81271efa361c0118005001218d47338b1b00ba1db42858055198a30bc307405f803200140128ad7004e2b64174813706e625fc2ec4003800a009456b802715b20ba401f80351f0a01a41cc832d0662224c32e8009000a0d8413b809d0732059c0268d250632033c280800314d20f6c05183f908990146002801900a100d60048005003202740138ad9004a2b5c0b38a15006a017c0048a150c822b64291819b0a261acc04e81670006094c362825900c2002400c800515b20e642898137142a01a44f1801101f20e1c2808b4d00f205fa030c64f13b2124c40c858b01c5017e31c80df00a3195c77b4035942a19046574027804a2b5c013800e805b00640028bb3112a2c02014c12f0009009e0148303004a2b5c0b3809d004e285c21c8b83089a00b44bf8308805b00642ec8004804f00640028027013a009456b8029060602e40b3802d15ae00640048005013a01742ec897f0b16195c15f80ee805b113401680e90bb2277c4bf8308805b001400c802515ae0c0c0b3869f011e026c05780c30a4604642ec8009013a009456b816712fe16742878475161a1792013c009000a009456b802900ba02bc0618027154e04b2014c02515ae148c0b38baa804f002400280c51eea0a22012c009000a05cc0b380251f0a33a453585230f0a199c33481cf004e148c0b3810f1755009e56c806901a602f2012c009000a316c52e402380323a4200bc005012200a2004c005001200646714013800a0ba40638480801b0014009801702fa05aa005cbb30009002656a800915ae148c0b3800b000a006407b800880172b640058051001900260028ad715aa002400c852302ce019c011800515aa2b5c00c805f073a015c0b3814f10b6177450b844d02720c22011c025004605e40af800102b20464571860f09ea2b62012c00515aa2b5c00c805f073a015c004842500ce00d429187bf00462adc016802517da04340308303099e009c2d985c70f250186002839d00f2169c050813280bf00d456a8ad70a46059c269831700461f7202bc97f02de01441c54035800a002411b8ad715aa006429181670f7e0e7401b80670046162c2898035000a2b5c56a800900ce008c2c584250f7e08dc00c852301e60a1c10480510002176455b897f005a2aa47bc8af6806b134c3ee8303015e000456c8069003d008e0028ad70b222b543df80190a46008c2b083030b021762012c0050b6a17243c94023800a144c2d885610b7617ba008c0050b4e3b2c04d8790801f148c0b38bab0ca200d2006c00500322eca005c11b1755002656b858b15aa1f0429181c8800f0014006800f0022017c1444005800e001456b84dd142a015c00481391c1900260028ad701ba001c26e8a1500ae001456b827d0a2625e440b87c5013a29a41ed89d90c7a00240a1800b10c6137c19f8151008a0072005c009028610dc212800b1f0a103a005c00515ae002450a8007102e3734037814309ba027413e8a6913b218f40308ad900d6002c0ab857e8017001456b87c5142a002428986ab0b160364003881709ba027413e8a6913b218f46e6814300ae0f6c07284250046018409f8ad501c218cc0c6806b00020c34417891306b61b340058ab3004a00bc48a406f906a0112005cad9072a1de4005834f02ed01ae289800712f2001456b87c50039002621c8101084a103a002c141027e0024002405f80d6039201dc05f15b500b60388ada804f086c56d400995aa05cc005809d000e109411581090a9e01f411c8bef1b82036c5ce8143004e))) (q (q (ReplayFast.packedGroup 5 0x6400980050046001c0078017002a002c56c80030d3e353c18e8ce3009635e46c384890e3a3b84728805d0022005c0058ad900060204092801b02aa376a00dc017000e0064002839d0006002c56c8cbb013a049400e8037084a08dc28980150102285408386370c7a2f6c03d897f07150046700801b00120064002801701d6002c56c85df006e1094289809d1976000c0408a1519c601740aa801102f6008400080af156623cc00f8111136a04ec3594021800a144c50a800302160f5c34086890d1a0f743598d3b0c8611ac065401b99de029c769801b00c602da00fc005001200dc11b839d17c2221c010401d802e001418188a907ba13ac0338480802b1f1400b4011802e12bc0a5859c8017006400b80050016197467187c50259002e0068019000a003c011800b002e001c1ce82e9190a1eac23287c50a2618d40348ce31af2399c0018cef00ce08dc013858b006e065c00a8075003e049c0008a4b04d22b7c0a4809d023e02dc02c80550a160484729808710bd000e00b800500222b6400185130f8a007411b8029050e00b400b8019000a039c03383990056010c26783d1198a00942ec80d115bd00b652e802c802b004c0048005001e1eac23281971efa361c34e8d79002a316c1aa81d08053162c00b401d800e005c01487c50a26000c008808d12b200c44bc866509ba0114070801d019a00bc47f403180521864016402f8032001456c82e90bb20d0c523402d800a00640078017000e004456c82e9006232143d584650152394c19a813d1af202dc0304029800a002400b87c50006316c0964003801a00640038005002e003c32e8cef08ce11940088ad9004e1e146bc8b891ca60ba4642803100d6000c0038017000a004456c82e9013a144c3c08b890732023c04d89791ea2205c26e8b4f00f22c3c7bc8b808007018405b83e70005004600c800519c6006400b8005006e10942ef839d1976023c04d8a15013a03cc04980530a261f140168005002e1f1428980f300a6177c11b808d011e0a1c014865d002100b60168009000a005c3e2851300a60174046808f0cba01dc008402d80ce12042ec897f169e00b47c280c108ae269a016c017000e010407e880d0a5e0aa2008c0ed00220442014c009000a3dd40808f690c96054c07f401795ae001400c8ce280271b54004400f9a720036003803e80173854003c019000e003400b80130015003600c8005001a024c072806709022eca006c019000a00342d18ad8801b006400285a3000a0ec45fe85df001a32ec56b852d0066056a006c005000e0e746f74007800a00b456c8007025e0122003c02d15b200346bc8d390052) (ReplayFast.packedGroup 3 0x5c002805312f2170c25c40018012001400c8017001a002c56c80111976338c02e8003010202740098237084a00dc2ef8001000a005c0098037084a08dc04e800b15b2000c0408a15001e26ec4db87af0c0e0224057810f156e14443e281068003269c4d680d708ae02cc02d8a03156600043e2804712b2042c2ce86cd01ea0f5c42c84e08027001400c801719c619743e2812c80230024002800f00ba0a0c55980190aee0012007c017000a28540058ad9073a000c0408cbb013a00540078f850cce19a432e80c101662adc08780d71622204c09287f711e6109401b89a70262051402689b508760574042400f8012)) (q (ReplayFast.packedGroup 1 0x139400040038032000c17d8ad8800700040038665000a2b641cc8009000a005c001865d00cd0026571826915bd000e00b87c500020014029809501b2) (ReplayFast.packedGroup 0 0x3002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000800000008000a000000004040800088024000020200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000800000008000a000000004040800088024000020200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000800000008000a000000004040800088024000020200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 74, 77, 87, 91, 107, 114, 122, 157, 159, 175, 207, 229, 231, 234] 0x4a00000800000008000a000000004040800088024000020200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j16.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
